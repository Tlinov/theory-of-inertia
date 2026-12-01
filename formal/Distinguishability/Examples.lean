import Distinguishability.Finite
import Distinguishability.Coupling
import Distinguishability.Hierarchy

namespace Distinguishability.Examples

def hidden : FiniteSystem 4 1 where
  next := #v[#v[1], #v[2], #v[3], #v[0]]
  observations := #v[1, 1, 1, 0]

def duplicate : FiniteSystem 6 2 where
  next := #v[#v[1, 2], #v[2, 0], #v[0, 1], #v[4, 5], #v[5, 3], #v[3, 4]]
  observations := #v[0, 1, 1, 0, 1, 1]

def duplicateCertificate : CertifiedPartition duplicate :=
  ⟨#v[0, 1, 2, 0, 1, 2], by decide⟩

theorem duplicate_all_futures : FutureEq duplicate.system 0 3 :=
  certificate_sound duplicateCertificate (by decide)

theorem hidden_equal_now : hidden.system.observe 0 = hidden.system.observe 2 := by decide

theorem hidden_different_future : ¬ FutureEq hidden.system 0 2 := by
  intro h
  have falseEq := h [0]
  change (1 : Nat) = 0 at falseEq
  omega

def blankMemory : Participation 3 Nat := ⟨Action.identity 3, #v[0, 0, 1]⟩
def retainedMemory : Participation 3 Nat := memoryStep blankMemory (.encounter 0 1)

theorem memory_equal_now : memoryRead blankMemory = memoryRead retainedMemory := by decide

theorem memory_distinguished_by_contact :
    memoryRead (run memoryStep blankMemory [.encounter 1 2, .pass]) ≠
      memoryRead (run memoryStep retainedMemory [.encounter 1 2, .pass]) := by decide

theorem retained_relation_is_causal :
    ¬ FutureEq (memorySystem 3 Nat) blankMemory retainedMemory := by
  intro h
  exact memory_distinguished_by_contact (h [.encounter 1 2, .pass])

theorem homogeneous_state_returns_early :
    let p : Participation 2 Nat := ⟨ring 1, #v[7, 7]⟩
    (memoryStep p .pass).continuation = p.continuation ∧
    (memoryStep p .pass).occupants = p.occupants := by
  exact ⟨rfl, by decide⟩

end Distinguishability.Examples
