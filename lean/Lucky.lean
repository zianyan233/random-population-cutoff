import Visibility
import Mathlib.Data.Fintype.Option

noncomputable section
open scoped Classical
open Finset
namespace Cutoff

namespace Dist

variable {Ω C : Type} [Fintype Ω] [Fintype C]
variable (D : Dist Ω)

lemma find_cheap (bad : Ω → Prop) (h : D.prob bad < 1) :
    ∃ x, 0 < D.w x ∧ ¬bad x := by
  by_contra! no
  have p : D.prob bad = 1 := by
    refine Eq.trans ?_ D.total
    apply sum_congr rfl
    intro x _
    by_cases b : 0 < D.w x
    · simp [oneIf,no x b]
    · rw [le_antisymm (not_lt.mp b) (D.nonneg x),zero_mul]
  exact h.ne p

/-- Label a history by its first expensive prefix cell. -/
def cut (H : ℕ) (c : ℕ → Ω → C) (fail : Ω → Prop) (r : ℝ)
    (x : Ω) : Option (Fin (H+1) × C) :=
  if h : ∃ i, i ≤ H ∧ D.expensive (c i) fail r (c i x) then
    some (⟨Nat.find h, Nat.lt_succ_of_le (Nat.find_spec h).1⟩, c (Nat.find h) x)
  else none

omit [Fintype C] in
lemma at_cut {H : ℕ} {c : ℕ → Ω → C} {fail : Ω → Prop} {r : ℝ}
    (nested : ∀ (i j : ℕ) (x y : Ω), i ≤ j → c j x = c j y → c i x = c i y)
    (x : Ω) (h : ∃ i, i ≤ H ∧ D.expensive (c i) fail r (c i x)) :
    D.expensive (D.cut H c fail r) fail r (D.cut H c fail r x) := by
  let i := Nat.find h
  have spec : i ≤ H ∧ D.expensive (c i) fail r (c i x) := Nat.find_spec h
  have same (y : Ω) : D.cut H c fail r y = D.cut H c fail r x ↔ c i y = c i x := by
    unfold cut
    rw [dif_pos h]
    constructor
    · intro he
      split at he
      · rename_i hy
        obtain ⟨a,b⟩ := Prod.mk.inj (Option.some.inj he)
        have q : Nat.find hy = Nat.find h := congrArg Fin.val a
        rw [q] at b
        exact b
      · contradiction
    · intro e
      have hy : ∃ k, k ≤ H ∧ D.expensive (c k) fail r (c k y) :=
        ⟨i,spec.1, e.symm ▸ spec.2⟩
      have l : Nat.find hy ≤ i := Nat.find_min' hy ⟨spec.1,e.symm ▸ spec.2⟩
      have a : i ≤ Nat.find hy := by
        have s := Nat.find_spec hy
        rw [nested _ _ _ _ l e] at s
        exact Nat.find_min' h s
      rw [dif_pos hy]
      have eq : Nat.find hy = Nat.find h := le_antisymm l a
      exact congrArg some (Prod.ext (Fin.ext eq)
        (show c (Nat.find hy) y = c (Nat.find h) x by rw [eq];exact e))
  simpa only [expensive,same] using spec.2

/-- A successful positive history with uniformly low conditional failure.
The time index need not correspond to a Markov filtration. -/
theorem lucky (H : ℕ) (c : ℕ → Ω → C) (fail : Ω → Prop) (M : ℝ)
    (nested : ∀ (i j : ℕ) (x y : Ω), i ≤ j → c j x = c j y → c i x = c i y)
    (big : 4 < M) (rare : D.prob fail ≤ 2/M) :
    ∃ x, 0 < D.w x ∧ ¬fail x ∧ ∀ i ≤ H, ¬D.expensive (c i) fail (M/4) (c i x) := by
  let bad (x : Ω) := fail x ∨ ∃ i, i ≤ H ∧ D.expensive (c i) fail (M/4) (c i x)
  let u := D.cut H c fail (M/4)
  have bp : 0 ≤ M/4 := by linarith
  have h : D.prob bad < 1 := by
    apply lt_of_le_of_lt (D.prob_union (q:=fail) (r:=fun x => D.expensive u fail (M/4) (u x))
      (fun x hx => Or.imp_right (D.at_cut nested x) hx))
    apply lt_of_le_of_lt (add_le_add rare ((D.tail u fail bp).trans
      (mul_le_mul_of_nonneg_right rare bp)))
    have mp : 0 < M := by linarith
    field_simp
    linarith
  obtain ⟨x,a,b⟩ := D.find_cheap bad h
  exact ⟨x,a,fun f => b (Or.inl f),fun i hi e => b (Or.inr ⟨i,hi,e⟩)⟩


lemma prob_pos {x : Ω} {p : Ω → Prop} (w : 0 < D.w x) (h : p x) : 0 < D.prob p := by
  unfold prob avg
  exact sum_pos' (fun _ _ => mul_nonneg (D.nonneg _) (oneIf_nonneg _))
    ⟨x,mem_univ _,by simp [oneIf,h,w]⟩

lemma gain {p q : Ω → Prop} (h : D.prob q < D.prob p) :
    ∃ x, 0 < D.w x ∧ p x ∧ ¬q x := by
  by_contra! no
  apply h.not_ge
  unfold prob avg
  apply sum_le_sum
  intro x _
  by_cases b : 0 < D.w x
  · exact mul_le_mul_of_nonneg_left (oneIf_mono (no x b)) b.le
  · rw [le_antisymm (not_lt.mp b) (D.nonneg x),zero_mul,zero_mul]

/-- Select a positive successor of a low-risk prefix among any sufficiently
numerous event of next cells, retaining low conditional failure. -/
theorem force (p : Ω → Prop) (c : Ω → C) (hit : C → Prop) (fail : Ω → Prop)
    {A B R : ℝ} (ap : 0 < A) (bp : 0 < B) (rp : A < R)
    (pos : 0 < D.prob p)
    (small : D.prob (fun x => p x ∧ fail x) * (B*R/4) ≤ D.prob p)
    (inside : ∀ x, hit (c x) → p x)
    (coverage : 4 * D.prob p ≤ A * D.prob (fun x => hit (c x))) :
    ∃ x, 0 < D.w x ∧ hit (c x) ∧ ¬D.expensive c fail B (c x) := by
  let bad (x) := p x ∧ fail x
  have cov : 0 < D.prob (fun x => hit (c x)) := by
    apply pos_of_mul_pos_right (a:=A) _ ap.le
    linarith
  have h : D.prob (fun x => D.expensive c bad B (c x)) < D.prob (fun x => hit (c x)) := by
    apply (D.tail c bad bp.le).trans_lt
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ R by linarith)
    unfold bad
    linarith only [small,coverage,mul_lt_mul_of_pos_right rp cov]
  obtain ⟨x,w,g,hx⟩ := D.gain h
  have same (y : Ω) : c y = c x ∧ bad y ↔ c y = c x ∧ fail y := by
    exact ⟨fun v => ⟨v.1,v.2.2⟩,fun v => ⟨v.1,inside y (v.1.symm ▸ g),v.2⟩⟩
  exact ⟨x,w,g,by simpa only [expensive,same] using hx⟩

end Dist
end Cutoff
end
#print axioms Cutoff.Dist.lucky
#print axioms Cutoff.Dist.force
