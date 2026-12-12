import Contact

/-! An action program records the named positions and the anonymous
transition relation. Each instruction admits arbitrary occupancy on D
and at most H anonymous tokens per state on L. -/

noncomputable section
open scoped Classical
open Finset
namespace Cutoff.Network

structure Program (S Y A : Type) where
  allowed : Y → Set S → Set S → A → Prop
  move : A → S → S → Prop
  named : A → Y → Y → Prop
  goal : Y → Set S → Prop

namespace Program

variable {S Y A : Type} (P : Program S Y A)

def Down : Prop := ∀ p U V, U ⊆ V → P.goal p V → P.goal p U

inductive Play (T : Type) [Fintype T] (H : ℕ) : Y → (T → S) → Prop
  | stop {p x} (last : P.goal p (Set.range x)) : Play T H p x
  | step {p x D L a p' x'} (permit : P.allowed p D L a)
      (disj : Disjoint D L) (sites : ∀ t, x t ∈ D ∪ L)
      (cap : ∀ i ∈ L, pop x i ≤ H)
      (main : P.named a p p') (move : ∀ t, P.move a (x t) (x' t))
      (rest : Play T H p' x') : Play T H p x

/-- The initial test contains m labelled copies of every free state. -/
def test (C : Set S) (m : ℕ) (t : C × Fin m) : S := t.1.val

end Program
end Cutoff.Network
end
