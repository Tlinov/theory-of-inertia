import Distinguishability.MutualReturn
import Distinguishability.Coupling

namespace Distinguishability

/- Coordinates are ordered 11,00,10,01. Conservation is a constraint on
   differences of inventories. Quotienting a common diagonal is a different
   construction; both have three free integer coordinates, proved below. -/
structure ContactFour where
  aa : Int
  bb : Int
  ab : Int
  ba : Int
  deriving DecidableEq, Repr

structure ContactThree where
  first : Int
  second : Int
  third : Int
  deriving DecidableEq, Repr

def contactTotal (x : ContactFour) : Int := x.aa + x.bb + x.ab + x.ba

def contactAdd (x y : ContactFour) : ContactFour :=
  ⟨x.aa+y.aa, x.bb+y.bb, x.ab+y.ab, x.ba+y.ba⟩

def conservedContactLift (x : ContactThree) : ContactFour :=
  ⟨x.first, x.second, x.third, -x.first-x.second-x.third⟩

def conservedContactRead (x : ContactFour) : ContactThree := ⟨x.aa,x.bb,x.ab⟩

theorem conserved_contact_lift_total (x : ContactThree) :
    contactTotal (conservedContactLift x) = 0 := by
  simp [contactTotal, conservedContactLift]; omega

theorem conserved_contact_read_lift (x : ContactThree) :
    conservedContactRead (conservedContactLift x) = x := by cases x; rfl

theorem conserved_contact_lift_read (x : ContactFour) (h : contactTotal x = 0) :
    conservedContactLift (conservedContactRead x) = x := by
  cases x with
  | mk a b c d =>
    simp [contactTotal] at h
    have last : -a-b-c = d := by omega
    simp [conservedContactLift, conservedContactRead, last]

/- An explicit integer-linear bijection with Z^3 certifies free rank three;
   no dimension field is supplied to this certificate. -/
theorem conserved_contact_unique_coordinates (x : ContactFour) (h : contactTotal x = 0) :
    ∃ c : ContactThree, conservedContactLift c = x ∧
      ∀ d : ContactThree, conservedContactLift d = x → d = c := by
  refine ⟨conservedContactRead x, conserved_contact_lift_read x h, ?_⟩
  intro d hd
  have read := congrArg conservedContactRead hd
  simpa [conserved_contact_read_lift] using read

theorem conserved_contact_additive (x y : ContactThree) :
    conservedContactLift ⟨x.first+y.first,x.second+y.second,x.third+y.third⟩ =
      contactAdd (conservedContactLift x) (conservedContactLift y) := by
  simp [conservedContactLift, contactAdd]
  congr 1 <;> omega

def contactQuotientRead (x : ContactFour) : ContactThree :=
  ⟨x.aa-x.ba,x.bb-x.ba,x.ab-x.ba⟩

def contactDiagonal (x y : ContactFour) : Prop :=
  ∃ c : Int, x.aa=y.aa+c ∧ x.bb=y.bb+c ∧ x.ab=y.ab+c ∧ x.ba=y.ba+c

theorem contact_quotient_exact (x y : ContactFour) :
    contactQuotientRead x = contactQuotientRead y ↔ contactDiagonal x y := by
  cases x with
  | mk a b c d =>
    cases y with
    | mk e f g h =>
      simp [contactQuotientRead, contactDiagonal, ContactThree.mk.injEq]
      constructor
      · intro eqs
        exact ⟨d-h,by omega,by omega,by omega,by omega⟩
      · intro ⟨shift,eqs⟩
        exact ⟨by omega,by omega,by omega⟩

theorem contact_quotient_surjective (x : ContactThree) :
    contactQuotientRead ⟨x.first,x.second,x.third,0⟩ = x := by
  cases x; simp [contactQuotientRead]

theorem contact_quotient_read_additive (x y : ContactFour) :
    contactQuotientRead (contactAdd x y) =
      ⟨(contactQuotientRead x).first+(contactQuotientRead y).first,
       (contactQuotientRead x).second+(contactQuotientRead y).second,
       (contactQuotientRead x).third+(contactQuotientRead y).third⟩ := by
  simp [contactQuotientRead,contactAdd]
  omega

def ContactQuotient := Quot contactDiagonal

def contactQuotientCoordinates : ContactQuotient → ContactThree :=
  Quot.lift contactQuotientRead (fun x y h => (contact_quotient_exact x y).mpr h)

def contactQuotientSection (x : ContactThree) : ContactQuotient :=
  Quot.mk contactDiagonal ⟨x.first,x.second,x.third,0⟩

theorem contact_quotient_coordinates_section (x : ContactThree) :
    contactQuotientCoordinates (contactQuotientSection x) = x :=
  contact_quotient_surjective x

theorem contact_quotient_section_coordinates (x : ContactQuotient) :
    contactQuotientSection (contactQuotientCoordinates x) = x := by
  refine Quot.inductionOn x (fun a => ?_)
  apply Quot.sound
  apply (contact_quotient_exact _ _).mp
  exact contact_quotient_surjective (contactQuotientRead a)

def contactQuotientAdd (x y : ContactQuotient) : ContactQuotient :=
  contactQuotientSection
    ⟨(contactQuotientCoordinates x).first+(contactQuotientCoordinates y).first,
     (contactQuotientCoordinates x).second+(contactQuotientCoordinates y).second,
     (contactQuotientCoordinates x).third+(contactQuotientCoordinates y).third⟩

theorem contact_quotient_add_representatives (x y : ContactFour) :
    contactQuotientAdd (Quot.mk contactDiagonal x) (Quot.mk contactDiagonal y) =
      Quot.mk contactDiagonal (contactAdd x y) := by
  change contactQuotientSection
    ⟨(contactQuotientRead x).first+(contactQuotientRead y).first,
     (contactQuotientRead x).second+(contactQuotientRead y).second,
     (contactQuotientRead x).third+(contactQuotientRead y).third⟩ = _
  rw [← contact_quotient_read_additive]
  exact contact_quotient_section_coordinates (Quot.mk contactDiagonal (contactAdd x y))

def contactDot (x y : ContactFour) : Int := x.aa*y.aa+x.bb*y.bb+x.ab*y.ab+x.ba*y.ba
def contactW1 : ContactFour := ⟨1,-1,0,0⟩
def contactW2 : ContactFour := ⟨0,0,1,-1⟩
def contactW3 : ContactFour := ⟨1,1,-1,-1⟩

theorem contact_channels_orthogonal :
    contactDot contactW1 contactW2 = 0 ∧ contactDot contactW1 contactW3 = 0 ∧
    contactDot contactW2 contactW3 = 0 ∧ contactDot contactW1 contactW1 = 2 ∧
    contactDot contactW2 contactW2 = 2 ∧ contactDot contactW3 contactW3 = 4 := by decide

theorem contact_channel_reconstruction (x : ContactFour) (h : contactTotal x = 0) :
    4*x.aa = 2*contactDot x contactW1 + contactDot x contactW3 ∧
    4*x.bb = -2*contactDot x contactW1 + contactDot x contactW3 ∧
    4*x.ab = 2*contactDot x contactW2 - contactDot x contactW3 ∧
    4*x.ba = -2*contactDot x contactW2 - contactDot x contactW3 := by
  simp [contactTotal] at h
  simp [contactDot, contactW1, contactW2, contactW3]
  omega

/- Orthogonal channels are a rational basis, not a primitive integer basis:
   the conserved transfer (1,0,-1,0) is outside their integer span. -/
theorem contact_orthogonal_channels_not_integer_basis (a b c : Int) :
    (⟨a+c,-a+c,b-c,-b-c⟩ : ContactFour) ≠ ⟨1,0,-1,0⟩ := by
  intro same
  have first := congrArg ContactFour.aa same
  have second := congrArg ContactFour.bb same
  simp at first second
  omega

def binaryEdgeInventory : Bool → Bool → ContactFour
  | true,true => ⟨1,0,0,0⟩
  | false,false => ⟨0,1,0,0⟩
  | true,false => ⟨0,0,1,0⟩
  | false,true => ⟨0,0,0,1⟩

def binaryPathInventory : Bool → List Bool → ContactFour
  | _,[] => ⟨0,0,0,0⟩
  | start,next::rest => contactAdd (binaryEdgeInventory start next) (binaryPathInventory next rest)

def binaryPathEnd : Bool → List Bool → Bool
  | start,[] => start
  | _,next::rest => binaryPathEnd next rest

def binaryCharge (side : Bool) : Int := if side then 1 else 0

theorem binary_contact_inventory_unit (a b : Bool) :
    contactTotal (binaryEdgeInventory a b) = 1 := by
  cases a <;> cases b <;> decide

def contactDifference (x y : ContactFour) : ContactFour :=
  ⟨x.aa-y.aa,x.bb-y.bb,x.ab-y.ab,x.ba-y.ba⟩

/- Swapping two contact participations between owners gives opposite local
   inventory changes. The full collection of contacts is conserved. -/
theorem contact_exchange_difference_conserved (a b c d : Bool) :
    contactTotal (contactDifference (binaryEdgeInventory a b) (binaryEdgeInventory c d)) = 0 := by
  have first := binary_contact_inventory_unit a b
  have second := binary_contact_inventory_unit c d
  simp [contactTotal,contactDifference] at *
  omega

theorem contact_exchange_partner_balance (x y : ContactFour) :
    contactAdd (contactDifference x y) (contactDifference y x) = ⟨0,0,0,0⟩ := by
  simp [contactAdd,contactDifference]
  omega

theorem binary_edge_balance (a b : Bool) :
    (binaryEdgeInventory a b).ab - (binaryEdgeInventory a b).ba = binaryCharge a - binaryCharge b := by
  cases a <;> cases b <;> decide

theorem binary_path_balance (start : Bool) (path : List Bool) :
    (binaryPathInventory start path).ab - (binaryPathInventory start path).ba =
      binaryCharge start - binaryCharge (binaryPathEnd start path) := by
  induction path generalizing start with
  | nil => simp [binaryPathInventory,binaryPathEnd]
  | cons next rest ih =>
    have h := ih next
    have edge := binary_edge_balance start next
    simp only [binaryPathInventory,contactAdd,binaryPathEnd]
    omega

theorem closed_binary_path_balances_crossings (start : Bool) (path : List Bool)
    (closed : binaryPathEnd start path = start) :
    (binaryPathInventory start path).ab = (binaryPathInventory start path).ba := by
  have h := binary_path_balance start path
  rw [closed] at h
  omega

theorem closed_contact_difference_two_coordinates (x : ContactFour)
    (total : contactTotal x = 0) (closed : x.ab = x.ba) :
    x = ⟨x.aa,-x.aa-2*x.ab,x.ab,x.ab⟩ := by
  cases x with
  | mk a b c d =>
    simp [contactTotal] at total
    simp at closed
    have hb : b = -a-2*c := by omega
    simp [hb,closed]

theorem closed_contact_fixed_population_one_coordinate (x : ContactFour)
    (total : contactTotal x = 0) (closed : x.ab = x.ba) (population : x.aa+x.ab=0) :
    x = ⟨-x.ab,-x.ab,x.ab,x.ab⟩ := by
  cases x with
  | mk a b c d =>
    simp [contactTotal] at total
    simp at closed population
    have ha : a = -c := by omega
    have hb : b = -c := by omega
    simp [ha,hb,closed]

/- The undirected shell of a successor cycle has only two possible members
   before wraparound. Its min-distance is a symmetric readout, not a claim
   that the inverse successor has one-step latency in the original executor. -/
theorem cycle_shell_two_addresses (size radius address : Nat)
    (inside : address < size) (positive : 0 < radius) (beforeWrap : 2 * radius < size) :
    min address (size - address) = radius ↔
      address = radius ∨ address = size - radius := by
  omega

theorem cycle_shell_addresses_distinct (size radius : Nat)
    (beforeWrap : 2 * radius < size) : radius ≠ size - radius := by
  omega

/- The same successor-return law supports arbitrary natural period size;
   it therefore cannot alone force the shell of every growing form to widen. -/
theorem joined_cycle_shell (left right radius address : Nat)
    (inside : address < left + right + 2) (positive : 0 < radius)
    (beforeWrap : 2 * radius < left + right + 2) :
    min address (left + right + 2 - address) = radius ↔
      address = radius ∨ address = left + right + 2 - radius :=
  cycle_shell_two_addresses (left + right + 2) radius address inside positive beforeWrap

/- The local update is written on the complete per-period state. The arbitrary
   local function may perform exact rational scattering or integer contacts. -/
def localReturnStep (neighbors : A → List A) (update : A → V → List V → V)
    (state : A → V) : A → V :=
  fun i => update i (state i) ((neighbors i).map state)

def returnDependencies (neighbors : A → List A) (i j : A) : Prop :=
  i = j ∨ j ∈ neighbors i

theorem local_return_dependencies (neighbors : A → List A)
    (update : A → V → List V → V) :
    DependsOn (localReturnStep neighbors update) (returnDependencies neighbors) := by
  intro x y i same
  unfold localReturnStep
  have own := same i (Or.inl rfl)
  have adjacent : (neighbors i).map x = (neighbors i).map y := by
    apply List.map_congr_left
    intro j member
    exact same j (Or.inr member)
  rw [own, adjacent]

theorem local_return_wavefront (neighbors : A → List A)
    (update : A → V → List V → V) (changed : A → Prop)
    (x y : A → V) (same : ∀ i, ¬ changed i → x i = y i) :
    ∀ k i, ¬ Cone (returnDependencies neighbors) changed k i →
      advance (localReturnStep neighbors update) k x i =
      advance (localReturnStep neighbors update) k y i :=
  causal_cone (localReturnStep neighbors update) (returnDependencies neighbors)
    (local_return_dependencies neighbors update) changed x y same

/- For any cut, an internal exchange cancels. Only transfers whose owners
   lie on opposite sides contribute to the boundary flux. -/
def cutContribution (sourceInside targetInside : Bool) (flow : Int) : Int :=
  (if sourceInside then flow else 0) - (if targetInside then flow else 0)

def boundaryContribution (sourceInside targetInside : Bool) (flow : Int) : Int :=
  if sourceInside && !targetInside then flow
  else if targetInside && !sourceInside then -flow else 0

theorem cut_flux_cancels_internal (sourceInside targetInside : Bool) (flow : Int) :
    cutContribution sourceInside targetInside flow =
      boundaryContribution sourceInside targetInside flow := by
  cases sourceInside <;> cases targetInside <;>
    simp [cutContribution, boundaryContribution]

theorem discrete_cut_flux (transfers : List (Bool × Bool × Int)) :
    (transfers.map fun (a,b,f) => cutContribution a b f).sum =
      (transfers.map fun (a,b,f) => boundaryContribution a b f).sum := by
  congr 1
  apply List.map_congr_left
  intro transfer _
  exact cut_flux_cancels_internal transfer.1 transfer.2.1 transfer.2.2

end Distinguishability
