import Arena
import Mathlib.Data.Finset.Max

noncomputable section
open scoped Classical
open Finset
namespace Cutoff.Game

variable {X A : Type} {G : Game X A} {target W : X → Prop} {v : X → ℝ}

/-- Along a path starting at a minimum in a closed arena, strict increase
is incompatible with the one-step supersolution inequality. -/
theorem Path.minimum {x : X} (walk : G.Path W target x)
    (low : ∀ y, W y → v x ≤ v y)
    (top : ∀ y, target y → 1 ≤ v y)
    (dp : ∀ y a, G.safe y → (∀ z, G.edge y a z → v y ≤ v z) →
      ∀ z, G.edge y a z → v z ≤ v y) : 1 ≤ v x := by
  induction walk with
  | stop goal => exact top _ goal
  | @step x a y safe closed step _ ih =>
    have le := dp x a safe (fun z h => low _ (closed z h)) y step
    exact (ih (fun w hw => le.trans (low w hw))).trans le

/-- One-step Bellman domination suffices; no limiting argument at value
one and no all-population assumption is needed. -/
theorem value_one [Fintype X] (v : X → ℝ) (G : Game X A) (target : X → Prop)
    (cap : ∀ x, v x ≤ 1) (top : ∀ x, target x → v x = 1)
    (dp : ∀ x a, G.safe x → (∀ y, G.edge x a y → v x ≤ v y) →
      ∀ y, G.edge x a y → v y ≤ v x)
    {x : X} (win : G.Hits target x) : v x = 1 := by
  obtain ⟨W,h,reach⟩ := win
  let U := univ.filter W
  have aux (y) : y ∈ U ↔ W y := by simp [U]
  obtain ⟨m,hm,low⟩ := exists_min_image U v ⟨x,(aux x).mpr h⟩
  have good := (reach m ((aux m).mp hm)).minimum (v:=v)
    (fun y hy => low y ((aux y).mpr hy)) (fun y hy => (top y hy).ge) dp
  exact le_antisymm (cap x) (good.trans (low _ ((aux x).mpr h)))

/-- The support-only premise in value_one follows by comparing finite sums.
The positive weights need not be normalised. -/
theorem bellman [Fintype X] (v : X → ℝ) (G : Game X A)
    (p : X → A → X → ℝ)
    (positive : ∀ x a y, G.edge x a y → 0 < p x a y)
    (step : ∀ x a, G.safe x →
      ∑ y ∈ univ.filter (G.edge x a), p x a y * v y ≤
      ∑ y ∈ univ.filter (G.edge x a), p x a y * v x)
    (x : X) (a : A) (safe : G.safe x) (low : ∀ y, G.edge x a y → v x ≤ v y) :
    ∀ y, G.edge x a y → v y ≤ v x := by
  intro y hy
  by_contra! h
  apply (step x a safe).not_gt
  exact sum_lt_sum (fun z hz => mul_le_mul_of_nonneg_left
    (low z (mem_filter.mp hz).2) (positive _ _ _ (mem_filter.mp hz).2).le)
    ⟨y,mem_filter.mpr ⟨mem_univ _,hy⟩,mul_lt_mul_of_pos_left h (positive _ _ _ hy)⟩

end Cutoff.Game
end
#print axioms Cutoff.Game.Path.minimum
#print axioms Cutoff.Game.value_one
#print axioms Cutoff.Game.bellman
