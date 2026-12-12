import Subroll

/-! Finite-horizon Bellman domination under full observation. Supersolutions
may use only a projection of the recorded state; the controller may use
the entire prefix, including hidden coordinates. -/
noncomputable section
open scoped Classical
open Finset
namespace Cutoff.Dist

variable {Ω X Z : Type} [Fintype Ω] (D : Dist Ω)

lemma nonnegative (p : Ω → Prop) : 0 ≤ D.prob p :=
  sum_nonneg fun _ _ => mul_nonneg (D.nonneg _) (oneIf_nonneg _)

lemma prob_zero {p : Ω → Prop} (h : ∀ x, 0 < D.w x → ¬p x) : D.prob p = 0 := by
  apply sum_eq_zero
  intro x _
  by_cases w : 0 < D.w x
  · simp [oneIf,h x w]
  · rw [le_antisymm (not_lt.mp w) (D.nonneg x),zero_mul]

lemma complement (p : Ω → Prop) :
    1 - D.prob (fun x => ¬p x) = D.prob p := by
  apply sub_eq_iff_eq_add.mpr
  unfold prob
  rw [← D.add]
  have h (x) : oneIf (p x) + oneIf (¬p x) = 1 := by by_cases t : p x <;> simp [oneIf,t]
  simpa only [h] using (D.const 1).symm

lemma under_one (p : Ω → Prop) : D.prob p ≤ 1 := D.bound fun _ => oneIf_le _

lemma present : ∃ x,0 < D.w x := by
  by_contra! h
  have z : ∑ x,D.w x = 0 := sum_eq_zero fun x _ => le_antisymm (h x) (D.nonneg x)
  exact one_ne_zero (D.total.symm.trans z)

variable [Fintype X]

theorem combine (p win : Ω → Prop) (z : Ω → X) (s : Finset X) (v : X → ℝ)
    (r : ℝ) (pos : s.Nonempty) (coverage : ∀ y,0 < D.w y → p y → z y ∈ s)
    (uniform : ∀ k ∈ s,D.prob p = D.prob (fun y => p y ∧ z y=k) * s.card)
    (localBound : ∀ y,0 < D.w y → p y →
       D.prob (fun x => (p x ∧ z x=z y) ∧ win x) ≤
       D.prob (fun x => p x ∧ z x=z y) * v (z y))
    (average : ∑ k ∈ s,v k ≤ (s.card:ℝ)*r) :
    D.prob (fun x => p x ∧ win x) ≤ D.prob p * r := by
  let fibre (k : X) (x : Ω) := p x ∧ z x=k
  have split : D.prob (fun x => p x ∧ win x) =
      ∑ k ∈ s, D.prob (fun x => fibre k x ∧ win x) := by
    rw [←D.by_cells z (fun x => p x ∧ win x)]
    have eq (x : Ω) (k : X) : (z x=k ∧ p x ∧ win x) ↔ (fibre k x ∧ win x) :=
      ⟨fun a => ⟨⟨a.2.1,a.1⟩,a.2.2⟩,fun a => ⟨a.1.2,a.1.1,a.2⟩⟩
    simp only [eq]
    symm
    apply sum_subset (subset_univ _)
    intro k _ miss
    apply D.prob_zero
    exact fun x w t => miss (t.1.2 ▸ coverage x w t.1.1)
  have alg (k) (_ : k ∈ s) :
      D.prob (fun x => fibre k x ∧ win x) ≤ D.prob (fibre k)*v k := by
    by_cases a : ∃ x,0 < D.w x ∧ fibre k x
    · obtain ⟨x,w,b,e⟩ := a
      rw [←e]
      exact localBound x w b
    push Not at a
    have zero := D.prob_zero (p:=fibre k) a
    rw [zero,zero_mul]
    exact (D.prob_mono (fun _ q => q.1)).trans zero.le
  have nz : 0 < (s.card:ℝ) := by exact_mod_cast card_pos.mpr pos
  apply le_of_mul_le_mul_right _ nz
  rw [split]
  refine (mul_le_mul_of_nonneg_right (sum_le_sum alg) nz.le).trans ?_
  calc
    _ = D.prob p * ∑ k ∈ s,v k := by
      rw [sum_mul,mul_sum]
      apply sum_congr rfl
      intro k hk
      rw [uniform k hk,mul_right_comm]
    _ ≤ D.prob p * ((s.card:ℝ)*r) := mul_le_mul_of_nonneg_left average (D.nonnegative _)
    _ = _ := by ring

def ahead (H : ℕ) (state : ℕ → Ω → X) (g h : X → Prop) (i : ℕ) (x : Ω) :=
  ∃ j, i ≤ j ∧ j ≤ H ∧ g (state j x) ∧ ∀ k,i ≤ k → k < j → h (state k x)

theorem dominate (H : ℕ) (state : ℕ → Ω → X) (cell : ℕ → Ω → Z)
    (g h : X → Prop) (v : X → ℝ)
    (same : ∀ i x y,cell i x=cell i y → state i x = state i y)
    (refineCell : ∀ i x y,cell (i+1) x = cell (i+1) y ↔
       cell i x=cell i y ∧ state (i+1) x=state (i+1) y)
    (pos : ∀ t,0 ≤ v t) (goal : ∀ t,g t → v t = 1)
    (roll : ∀ i < H, ∀ x,0 < D.w x → h (state i x) →
       ∃ s : Finset X, s.Nonempty ∧
        (∀ y,0 < D.w y → cell i y=cell i x → state (i+1) y ∈ s) ∧
        (∀ k ∈ s,D.prob (fun y => cell i y=cell i x) =
          D.prob (fun y => cell i y=cell i x ∧ state (i+1) y=k) * s.card) ∧
        ∑ k ∈ s,v k ≤ (s.card:ℝ) * v (state i x))
    (i : ℕ) (le : i ≤ H) (x : Ω) (w : 0 < D.w x) :
    D.prob (fun y => cell i y=cell i x ∧ ahead H state g h i y) ≤
    D.prob (fun y => cell i y=cell i x) * v (state i x) := by
  induction le using Nat.decreasingInduction generalizing x with
  | self =>
    by_cases hit : g (state H x)
    · rw [goal _ hit,mul_one]
      exact D.prob_mono fun _ t => t.1
    have z : D.prob (fun y => cell H y=cell H x ∧ ahead H state g h H y) = 0 := by
      apply D.prob_zero
      rintro y _ ⟨eq,j,l,r,f,_⟩
      rw [le_antisymm r l,same _ _ _ eq] at f
      exact hit f
    rw [z]
    exact mul_nonneg (D.nonnegative _) (pos _)
  | of_succ i lt ih =>
    by_cases hit : g (state i x)
    · rw [goal _ hit,mul_one]
      exact D.prob_mono fun _ t => t.1
    have next (y) (e : cell i y=cell i x) (s : ahead H state g h i y) :
        h (state i x) ∧ ahead H state g h (i+1) y := by
      obtain ⟨j,l,r,p,b⟩ := s
      have a : i<j := lt_of_le_of_ne l (by
        intro f
        rw [←f,same _ _ _ e] at p;exact hit p)
      refine ⟨by rw [←same _ _ _ e];exact b i le_rfl a,j,a,r,p,?_⟩
      exact fun k hk => b k (Nat.le_of_succ_le hk)
    by_cases safe : h (state i x)
    · obtain ⟨s,n,k,u,b⟩ := roll i lt x w safe
      refine (D.prob_mono (q:=fun y => cell i y=cell i x ∧ ahead H state g h (i+1) y)
        (fun y a => ⟨a.1,(next y a.1 a.2).2⟩)).trans
        (D.combine _ _ (state (i+1)) s v _ n k u ?_ b)
      intro y wy e
      have eq (t) : (cell i t=cell i x ∧ state (i+1) t=state (i+1) y) ↔
          cell (i+1) t=cell (i+1) y := by rw [refineCell,e]
      simpa only [eq] using ih y wy
    have z : D.prob (fun y => cell i y=cell i x ∧ ahead H state g h i y) = 0 :=
      D.prob_zero fun y _ t => safe (next y t.1 t.2).1
    rw [z]
    exact mul_nonneg (D.nonnegative _) (pos _)

end Cutoff.Dist
end
#print axioms Cutoff.Dist.combine
#print axioms Cutoff.Dist.dominate
