"""Shared relation forms; every occurrence retains its actual variable binding."""
from dataclasses import dataclass

from cardinality import CountRange
from profiles import BlockProfile, DefectProfile, ThroatProfile, canonical_blocks, coordinates, interchangeable_positions


class WidthLimit(Exception):
    def __init__(self, width, limit):
        super().__init__(f"Table arity {width} exceeds configured limit {limit}")
        self.width, self.limit = width, limit


class QueryLimit(Exception):
    def __init__(self, states, limit):
        super().__init__(f"Count-profile query exceeds {limit} distinct evaluation states")
        self.states, self.limit = states, limit


@dataclass(frozen=True)
class Form:
    kind: str
    arity: int
    payload: bytes | int | CountRange | BlockProfile | DefectProfile | ThroatProfile


@dataclass(frozen=True)
class Factor:
    form: int
    owners: tuple[int, ...]


class Forms:
    def __init__(self, max_arity, symbolic_xor, symbolic_counts=True, symbolic_blocks=True,
                 max_query_states=1000000):
        self.max_arity, self.symbolic_xor = max_arity, symbolic_xor
        self.symbolic_counts = symbolic_counts
        self.symbolic_blocks = symbolic_blocks and symbolic_counts
        self.forms, self.ids, self.tables = [], {}, {}
        if max_query_states is not None and (type(max_query_states) is not int or max_query_states<1):
            raise ValueError("Query-state budget must be positive or None")
        self.max_query_states=max_query_states
        self.query_states=self.peak_query_states=0
        self.absorbed_cofactors = 0
        self.returned_counts = {}
        self.retained_query_hits = 0
        self.false = self._intern(Form("table", 0, b"\x00"))
        self.true = self._intern(Form("table", 0, b"\x01"))

    def check_width(self, arity):
        if self.max_arity is not None and arity > self.max_arity:
            raise WidthLimit(arity, self.max_arity)

    def _intern(self, form):
        if form not in self.ids:
            self.ids[form] = len(self.forms)
            self.forms.append(form)
        return self.ids[form]

    def parity(self, owners, rhs):
        owners = tuple(owners)
        if not owners:
            return Factor(self.true if rhs == 0 else self.false, ())
        if self.symbolic_xor:
            return Factor(self._intern(Form("xor", len(owners), rhs)), owners)
        self.check_width(len(owners))
        return self.table(owners, bytes(int(i.bit_count() % 2 == rhs) for i in range(1 << len(owners))))

    def interval(self, owners, lower, upper, parity=None):
        owners = tuple(sorted(owners))
        n = len(owners)
        lower, upper = max(0, lower), min(n, upper)
        if parity not in (None, 0, 1):
            raise ValueError("Parity must be 0, 1, or absent")
        if parity is not None:
            lower += (parity - lower) % 2
            upper -= (upper - parity) % 2
        if lower > upper:
            return Factor(self.false, ())
        if lower == 0 and upper == n and parity is None:
            return Factor(self.true, ())
        if self.symbolic_xor and parity is not None and lower == parity and upper == n - (n-parity) % 2:
            return self.parity(owners, parity)
        return Factor(self._intern(Form("range", n, CountRange(lower, upper, parity))), owners)

    def count(self, owners, profile):
        owners, profile = tuple(sorted(owners)), bytes(profile)
        if len(profile) != len(owners) + 1 or any(v not in (0, 1) for v in profile):
            raise ValueError("A count profile must contain arity+1 binary entries")
        allowed = [i for i, value in enumerate(profile) if value]
        if not allowed:
            return Factor(self.false, ())
        if len(allowed) == len(profile):
            return Factor(self.true, ())
        if self.symbolic_xor:
            rhs = allowed[0] % 2
            if all(value == int(i % 2 == rhs) for i, value in enumerate(profile)):
                return self.parity(owners, rhs)
        if allowed[-1] - allowed[0] + 1 == len(allowed):
            return self.interval(owners, allowed[0], allowed[-1])
        if all(b-a == 2 for a, b in zip(allowed, allowed[1:])):
            return self.interval(owners, allowed[0], allowed[-1], allowed[0] % 2)
        return Factor(self._intern(Form("count", len(owners), profile)), owners)

    def profile(self, index):
        form = self.forms[index]
        if form.kind == "count":
            return form.payload
        if form.kind == "range":
            return bytes(form.payload.accepts(i) for i in range(form.arity + 1))
        if form.kind == "xor":
            return bytes(i % 2 == form.payload for i in range(form.arity + 1))
        if form.arity == 0:
            return form.payload
        raise ValueError("The relation is not represented by a count profile")

    def blocks(self, blocks, values):
        blocks, profile = canonical_blocks(blocks, values)
        owners = tuple(v for block in blocks for v in block)
        if not blocks:
            return Factor(self.true if profile.values[0] else self.false, ())
        if self.symbolic_counts:
            summed = [None] * (len(owners)+1)
            for counts, value in zip(coordinates(profile.sizes), profile.values, strict=True):
                weight = sum(counts)
                if summed[weight] is not None and summed[weight] != value:
                    break
                summed[weight] = value
            else:
                return self.count(owners, bytes(summed))
        return Factor(self._intern(Form("blocks", len(owners), profile)), owners)

    def defective(self, family):
        missing = tuple(set(map(abs, clause)) for clause in family.missing)
        groups = {}
        for v in family.owners:
            signature = tuple(i for i, clause in enumerate(missing) if v in clause)
            groups.setdefault(signature, []).append(v)
        ordered = sorted(groups.items())
        blocks = tuple(tuple(owners) for _, owners in ordered)
        exceptions = tuple(tuple(j for j, (signature, _) in enumerate(ordered) if i in signature)
                           for i in range(len(missing)))
        profile = DefectProfile(tuple(map(len, blocks)), family.width, family.positive, exceptions)
        owners = tuple(v for block in blocks for v in block)
        return Factor(self._intern(Form("defect", len(owners), profile)), owners)

    def throat(self, blocks, readers, *, choice=False):
        owners=tuple(v for block in blocks for v in block)
        readers=tuple(dict.fromkeys(readers))
        branches=(0,1)
        if not choice:
            increasing=decreasing=True
            for reader in readers:
                if not any(reader.offsets):
                    continue
                child=self.forms[reader.form]
                if child.kind not in ('range','count','xor') or len(reader.axes)!=1:
                    increasing=decreasing=False
                    break
                if child.kind=='range' and child.payload.parity is None:
                    up=child.payload.upper>=child.arity
                    down=child.payload.lower<=0
                else:
                    values=self.profile(reader.form)
                    up=all(a<=b for a,b in zip(values,values[1:]))
                    down=all(a>=b for a,b in zip(values,values[1:]))
                increasing &= up
                decreasing &= down
            # If every conjunct weakens in the same branch, the stronger
            # cofactor is absorbed by the weaker one. Witness choice keeps
            # both cofactors and still prefers the original false branch.
            if increasing or decreasing:
                branches=(1,) if increasing else (0,)
                self.absorbed_cofactors+=1
        profile=ThroatProfile(tuple(map(len,blocks)),readers,choice,branches)
        form=Form("throat",len(owners),profile)
        if not owners:
            return Factor(self.true if self.accepts_counts(form,()) else self.false,())
        return Factor(self._intern(form),owners)

    def partition(self, factor):
        form = self.forms[factor.form]
        if form.kind in ("range", "count", "xor"):
            return (factor.owners,)
        if form.kind in ("blocks", "defect", "throat"):
            result, offset = [], 0
            for size in form.payload.sizes:
                result.append(factor.owners[offset:offset+size])
                offset += size
            return tuple(result)
        # An arbitrary Boolean table provides no permutation guarantee.
        return tuple((v,) for v in factor.owners)

    @staticmethod
    def _leaf_counts(form, counts):
        if form.kind == "xor":
            return counts[0] % 2 == form.payload
        if form.kind == "range":
            return form.payload.accepts(counts[0])
        if form.kind == "count":
            return bool(form.payload[counts[0]])
        if form.kind in ("blocks", "defect"):
            return form.payload.accepts(counts)
        index = sum(bit << i for i, bit in enumerate(counts))
        return bool(form.payload[index])

    def accepts_counts(self, form, counts):
        if form.kind!="throat":
            return self._leaf_counts(form,counts)
        # Explicit frames avoid Python recursion limits for deeply nested
        # intersections. A state is a form and its actual count vector.
        memo=self.returned_counts
        requested=(form,tuple(counts))
        if requested in memo:
            self.retained_query_hits+=1
            return memo[requested]
        stack=[[form,tuple(counts),form.payload.branches[0],0]]
        started=set()
        while stack:
            current,values,bit,index=stack[-1]
            key=(current,values)
            if key in memo:
                stack.pop()
                continue
            if key not in started:
                started.add(key)
                if self.max_query_states is not None and len(started)>self.max_query_states:
                    self.query_states+=len(started)
                    self.peak_query_states=max(self.peak_query_states,len(started))
                    raise QueryLimit(len(started),self.max_query_states)
            if current.kind!="throat":
                memo[key]=self._leaf_counts(current,values)
                continue
            profile=current.payload
            if index==len(profile.readers):
                memo[key]=not profile.choice if bit==0 else True
                continue
            reader=profile.readers[index]
            child=self.forms[reader.form]
            selected=tuple(sum(values[i] for i in axes)+bit*offset
                           for axes,offset in zip(reader.axes,reader.offsets,strict=True))
            child_key=(child,selected)
            if child_key not in memo:
                first=child.payload.branches[0] if child.kind=='throat' else 0
                stack.append([child,selected,first,0])
            elif memo[child_key]:
                if child_key not in started:
                    self.retained_query_hits+=1
                stack[-1][3]+=1
            elif bit==0:
                if 1 in profile.branches:
                    stack[-1][2:]=[1,0]
                else:
                    memo[key]=False
            else:
                memo[key]=False
        self.query_states+=len(started)
        self.peak_query_states=max(self.peak_query_states,len(started))
        return memo[(form,tuple(counts))]

    def universal_cofactor(self, factor, variable, value):
        form = self.forms[factor.form]
        position = factor.owners.index(variable)
        if form.kind == "xor":
            return form.arity == 1 and value == form.payload
        if form.kind in ("range", "count"):
            return all(self.profile(factor.form)[int(value):form.arity+int(value)])
        if form.kind == "blocks":
            offset = 0
            for axis, size in enumerate(form.payload.sizes):
                if offset <= position < offset+size:
                    break
                offset += size
            return all(accepted for counts, accepted in zip(coordinates(form.payload.sizes), form.payload.values)
                       if int(value) <= counts[axis] < size+int(value))
        if form.kind in ("defect", "throat"):
            # Optional shortcut: avoid enumerating the rule's count domain here.
            return False
        return all(bit for i, bit in enumerate(form.payload) if bool((i >> position) & 1) == value)

    def table(self, owners, values):
        owners, values = tuple(owners), bytes(values)
        self.check_width(len(owners))
        if len(values) != 1 << len(owners) or any(v not in (0, 1) for v in values):
            raise ValueError("A Boolean table must contain exactly 2^arity binary entries")
        key = (len(owners), values)
        if key in self.tables:
            kept, index = self.tables[key]
            return Factor(index, tuple(owners[i] for i in kept))
        kept = list(range(len(owners)))
        if not any(values) or all(values):
            kept, values = [], bytes([int(all(values))])
        else:
            for position in range(len(kept) - 1, -1, -1):
                half = len(values) // 2
                low, high = bytearray(half), bytearray(half)
                mask = (1 << position) - 1
                for i in range(half):
                    original = (i & mask) | ((i & ~mask) << 1)
                    low[i], high[i] = values[original], values[original | (1 << position)]
                if low == high:
                    values = bytes(low)
                    kept.pop(position)
        arity = len(kept)
        rhs = None
        if self.symbolic_xor and arity and sum(values) == len(values) // 2:
            candidate = 0 if values[0] else 1
            if all(value == int(i.bit_count() % 2 == candidate) for i, value in enumerate(values)):
                rhs = candidate
        if rhs is not None:
            index = self._intern(Form("xor", arity, rhs))
        elif self.symbolic_counts and arity:
            profile = [None] * (arity + 1)
            for i, value in enumerate(values):
                weight = i.bit_count()
                if profile[weight] is not None and profile[weight] != value:
                    break
                profile[weight] = value
            else:
                index = self.count(tuple(range(arity)), bytes(profile)).form
                self.tables[key] = tuple(kept), index
                return Factor(index, tuple(owners[i] for i in kept))
            if self.symbolic_blocks and arity <= 6:
                blocks = interchangeable_positions(arity, values)
                if any(len(block) > 1 for block in blocks):
                    compact = bytes(values[sum(1 << i for block, count in zip(blocks, counts, strict=True)
                                              for i in block[:count])]
                                    for counts in coordinates(tuple(map(len, blocks))))
                    factor = self.blocks(blocks, compact)
                    retained = tuple(kept[i] for i in factor.owners)
                    self.tables[key] = retained, factor.form
                    return Factor(factor.form, tuple(owners[i] for i in retained))
            index = self._intern(Form("table", arity, values))
        else:
            index = self._intern(Form("table", arity, values))
        self.tables[key] = tuple(kept), index
        return Factor(index, tuple(owners[i] for i in kept))

    def evaluate(self, factor, assignment):
        form = self.forms[factor.form]
        if form.kind in ("blocks", "defect", "throat"):
            counts = tuple(sum(bool(assignment[v]) for v in block) for block in self.partition(factor))
            return self.accepts_counts(form,counts)
        if form.kind in ("xor", "range", "count"):
            count = sum(bool(assignment[v]) for v in factor.owners)
            if form.kind == "xor":
                return count % 2 == form.payload
            if form.kind == "range":
                return form.payload.accepts(count)
            return bool(form.payload[count])
        index = sum(int(bool(assignment[v])) << i for i, v in enumerate(factor.owners))
        return bool(form.payload[index])
