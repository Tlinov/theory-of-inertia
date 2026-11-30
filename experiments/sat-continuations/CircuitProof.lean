import Std

namespace SymbolicCircuit

inductive Expr where
  | constant : Bool → Expr
  | atom : Nat → Expr
  | neg : Expr → Expr
  | conj : Expr → Expr → Expr

def eval : Expr → (Nat → Bool) → Bool
  | .constant b, _ => b
  | .atom v, env => env v
  | .neg a, env => !(eval a env)
  | .conj a b, env => eval a env && eval b env

def overwrite (env : Nat → Bool) (v : Nat) (b : Bool) : Nat → Bool :=
  fun x => if x = v then b else env x

def restrict (e : Expr) (v : Nat) (b : Bool) : Expr :=
  match e with
  | .constant c => .constant c
  | .atom x => if x = v then .constant b else .atom x
  | .neg a => .neg (restrict a v b)
  | .conj a c => .conj (restrict a v b) (restrict c v b)

theorem restriction_semantics (e : Expr) (env : Nat → Bool) (v : Nat) (b : Bool) :
    eval (restrict e v b) env = eval e (overwrite env v b) := by
  induction e with
  | constant c => rfl
  | atom x => by_cases h : x = v <;> simp [restrict, eval, overwrite, h]
  | neg a ih => simp [restrict, eval, ih]
  | conj a c iha ihc => simp [restrict, eval, iha, ihc]

def disj (a b : Expr) : Expr := .neg (.conj (.neg a) (.neg b))
def project (e : Expr) (v : Nat) : Expr := disj (restrict e v false) (restrict e v true)
def choice (e : Expr) (v : Nat) : Expr := .conj (restrict e v true) (.neg (restrict e v false))

theorem projection_semantics (e : Expr) (env : Nat → Bool) (v : Nat) :
    eval (project e v) env = true ↔ ∃ b : Bool, eval e (overwrite env v b) = true := by
  simp [project, disj, eval, restriction_semantics, Bool.exists_bool]

theorem reconstruction_semantics (e : Expr) (env : Nat → Bool) (v : Nat)
    (accepted : eval (project e v) env = true) :
    eval e (overwrite env v (eval (choice e v) env)) = true := by
  have h := (projection_semantics e env v).mp accepted
  rw [Bool.exists_bool] at h
  simp only [choice, eval, restriction_semantics]
  cases h0 : eval e (overwrite env v false) <;>
    cases h1 : eval e (overwrite env v true) <;> simp_all

/- Local identities used when constructing shared AND/NOT nodes. -/
theorem common_factor (a b c : Bool) :
    ((c && a) || (c && b)) = (c && (a || b)) := by
  cases a <;> cases b <;> cases c <;> decide

theorem context_absorption (p q : Bool) : (p && (p || q)) = p := by
  cases p <;> cases q <;> decide

theorem context_restriction (p q : Bool) : (p && (!p || q)) = (p && q) := by
  cases p <;> cases q <;> decide

def restrictWith (e : Expr) (bindings : Nat → Option Bool) : Expr :=
  match e with
  | .constant c => .constant c
  | .atom x => match bindings x with
    | none => .atom x
    | some b => .constant b
  | .neg a => .neg (restrictWith a bindings)
  | .conj a b => .conj (restrictWith a bindings) (restrictWith b bindings)

def applyBindings (env : Nat → Bool) (bindings : Nat → Option Bool) : Nat → Bool :=
  fun x => (bindings x).getD (env x)

theorem simultaneous_restriction_semantics (e : Expr) (env : Nat → Bool)
    (bindings : Nat → Option Bool) :
    eval (restrictWith e bindings) env = eval e (applyBindings env bindings) := by
  induction e with
  | constant c => rfl
  | atom x => cases h : bindings x <;> simp [restrictWith, eval, applyBindings, h]
  | neg a ih => simp [restrictWith, eval, ih]
  | conj a b iha ihb => simp [restrictWith, eval, iha, ihb]

/- The guard remains in the conjunction. Only other operands are restricted. -/
theorem guarded_simultaneous_restriction (guard : Bool) (e : Expr) (env : Nat → Bool)
    (bindings : Nat → Option Bool)
    (guard_matches : guard = true → ∀ v b, bindings v = some b → env v = b) :
    (guard && eval e env) = (guard && eval (restrictWith e bindings) env) := by
  rw [simultaneous_restriction_semantics]
  cases guard with
  | false => simp
  | true =>
    have unchanged : applyBindings env bindings = env := by
      funext v
      cases h : bindings v with
      | none => simp [applyBindings, h]
      | some b => simp [applyBindings, h, guard_matches rfl v b h]
    rw [unchanged]

theorem distribute_four (a b c d : Bool) :
    ((a && b) || (c && d)) = ((a || c) && (a || d) && (b || c) && (b || d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem or_all (x : Bool) (ys : List Bool) :
    ys.all (fun y => x || y) = (x || ys.all id) := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    simp only [List.all_cons]
    rw [ih]
    cases x <;> cases y <;> cases ys.all id <;> rfl

theorem distribute_lists (xs ys : List Bool) :
    ((xs.all id) || (ys.all id)) = xs.all (fun x => ys.all (fun y => x || y)) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.all_cons]
    rw [or_all, ← ih]
    cases x <;> cases xs.all id <;> cases ys.all id <;> rfl

def relation (a b c : Bool) : Bool :=
  (a || b || !c) && (a || !b || c) && (!a || b || !c)

theorem two_asymmetric_triples (a b d e : Bool) :
    (∃ c : Bool, (relation a b c && relation c d e) = true) ↔
      (((a || !b) && (d == e)) || (b && (d || !e))) = true := by
  cases a <;> cases b <;> cases d <;> cases e <;>
    simp [relation]

/- The five nonidentity coordinate permutations each change a concrete input. -/
theorem distinct_coordinate_roles :
    (∃ a b c, relation a b c ≠ relation b a c) ∧
    (∃ a b c, relation a b c ≠ relation c b a) ∧
    (∃ a b c, relation a b c ≠ relation a c b) ∧
    (∃ a b c, relation a b c ≠ relation b c a) ∧
    (∃ a b c, relation a b c ≠ relation c a b) := by decide

def substitute (e : Expr) (v : Nat) (target : Expr) : Expr :=
  match e with
  | .constant c => .constant c
  | .atom x => if x = v then target else .atom x
  | .neg a => .neg (substitute a v target)
  | .conj a c => .conj (substitute a v target) (substitute c v target)

theorem substitution_semantics (e : Expr) (env : Nat → Bool) (v : Nat) (target : Expr) :
    eval (substitute e v target) env = eval e (overwrite env v (eval target env)) := by
  induction e with
  | constant c => rfl
  | atom x => by_cases h : x = v <;> simp [substitute, eval, overwrite, h]
  | neg a ih => simp [substitute, eval, ih]
  | conj a c iha ihc => simp [substitute, eval, iha, ihc]

theorem xor_pivot_projection (e : Expr) (env : Nat → Bool) (v : Nat) (target : Expr) :
    (∃ b : Bool, (b == eval target env) = true ∧ eval e (overwrite env v b) = true) ↔
      eval (substitute e v target) env = true := by
  rw [substitution_semantics, Bool.exists_bool]
  cases h : eval target env <;> simp

def maj3 (a b c : Bool) : Bool :=
  (a && b) || (a && c) || (b && c)

def xor3 (a b c : Bool) : Bool :=
  xor (xor a b) c

theorem carry_throat_dual (x y c z : Bool) (h : z = xor3 x y c) :
    maj3 x y c = maj3 x c (!z) ∧ maj3 x y c = maj3 y c (!z) := by
  subst h
  cases x <;> cases y <;> cases c <;> decide

theorem carry_throat_decoupling (x y c z cout : Bool)
    (hz : z = xor3 x y c) (hc : cout = maj3 x y c) :
    ((c != z) = true → cout = c ∧ (x != y) = true) ∧
    ((c == z) = true → cout = x ∧ x = y) ∧
    ((z == cout) = true → x = cout ∧ y = cout ∧ c = cout) := by
  subst hz hc
  cases x <;> cases y <;> cases c <;> decide

#print axioms restriction_semantics
#print axioms projection_semantics
#print axioms reconstruction_semantics
#print axioms common_factor
#print axioms context_absorption
#print axioms context_restriction
#print axioms simultaneous_restriction_semantics
#print axioms guarded_simultaneous_restriction
#print axioms distribute_four
#print axioms distribute_lists
#print axioms two_asymmetric_triples
#print axioms distinct_coordinate_roles
#print axioms substitution_semantics
#print axioms xor_pivot_projection
#print axioms carry_throat_dual
#print axioms carry_throat_decoupling
end SymbolicCircuit
