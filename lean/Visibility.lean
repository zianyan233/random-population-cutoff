import Average

noncomputable section
open scoped Classical
open Finset
namespace Cutoff

variable {Ω C T S P J : Type} [Fintype Ω] [Fintype C] [Fintype T] [Fintype J]

lemma oneIf_mono {A B : Prop} (h : A → B) : oneIf A ≤ oneIf B := by
  by_cases a : A
  · simp [oneIf,a,h a]
  · simpa only [oneIf,a,if_false] using oneIf_nonneg B

lemma oneIf_le (p : Prop) : oneIf p ≤ 1 := by unfold oneIf;split <;>simp

lemma oneIf_inter (p q : Prop) : oneIf p * oneIf q = oneIf (p ∧ q) := by
  by_cases a : p <;> by_cases b : q <;> simp [oneIf,a,b]

namespace Dist
variable (D : Dist Ω)

def prob (p : Ω → Prop) := D.avg fun x => oneIf (p x)

lemma prob_mono {p q : Ω → Prop} (h : ∀ x, p x → q x) : D.prob p ≤ D.prob q :=
  D.mono fun x => oneIf_mono (h x)

lemma prob_union {p q r : Ω → Prop} (h : ∀ x, p x → q x ∨ r x) :
    D.prob p ≤ D.prob q + D.prob r := by
  unfold prob; rw [←D.add];apply D.mono;intro x;exact oneIf_union (h x)

lemma by_cells (c : Ω → C) (p : Ω → Prop) :
    ∑ y, D.prob (fun x => c x=y ∧ p x) = D.prob p := by
  unfold prob
  rw [←D.through univ (fun y x => oneIf (c x=y ∧ p x))]
  simp only [←oneIf_inter,←sum_mul]
  have h (x) : (∑ y,oneIf (c x=y)) = 1 := by
    rw [sum_eq_single (c x)]
    · simp [oneIf]
    · intro i _ h; simp [oneIf,Ne.symm h]
    · simp
  simp only [h,one_mul]

/-- A cell is expensive if the conditional failure probability exceeds
1/B. Zero-probability cells do not satisfy this strict inequality. -/
def expensive (c : Ω → C) (fail : Ω → Prop) (B : ℝ) (y : C) :=
  D.prob (fun x => c x = y) < D.prob (fun x => c x=y ∧ fail x) * B

theorem tail (c : Ω → C) (fail : Ω → Prop) {B : ℝ} (bp : 0 ≤ B) :
    D.prob (fun x => D.expensive c fail B (c x)) ≤ D.prob fail * B := by
  rw [←D.by_cells c (fun x => D.expensive c fail B (c x)),←D.by_cells c fail,sum_mul]
  apply sum_le_sum;intro y _
  by_cases h : D.expensive c fail B y
  · exact (D.prob_mono (fun _ w => w.1)).trans (le_of_lt h)
  · have eq : D.prob (fun x => c x=y ∧ D.expensive c fail B (c x)) = 0 := by
      have e (x) : ¬(c x=y ∧ D.expensive c fail B (c x)) := fun ⟨s,t⟩ => h (s ▸ t)
      simpa only [prob,oneIf,e,if_false] using D.const 0
    rw [eq]
    apply mul_nonneg _ bp
    unfold prob avg
    exact sum_nonneg fun x _ => mul_nonneg (D.nonneg _) (oneIf_nonneg _)

omit [Fintype T] in
lemma bundle [Nonempty J] (owner : T → J) (bad : Ω → Finset T) {r : ℝ}
    (h : D.avg (fun x => ((bad x).card:ℝ)) ≤ (Fintype.card J : ℝ) * r) :
    ∃ j : J, D.prob (fun x => j ∈ (bad x).image owner) ≤ r := by
  let f (j : J) (x : Ω) := oneIf (j ∈ (bad x).image owner)
  have k : (∑ j,D.avg (f j)) ≤ ∑ _ : J, r := by
    rw [←D.through univ f, sum_const,card_univ,nsmul_eq_mul]
    apply le_trans _ h
    apply D.mono;intro x;unfold f;rw [←count_one]
    exact_mod_cast Finset.card_image_le
  obtain ⟨j,_,hj⟩ := exists_le_of_sum_le univ_nonempty k
  exact ⟨j,hj⟩
end Dist

variable [Fintype S] [Fintype P] [Nonempty J] {H : ℕ}

/-- A disjoint bundle of visible tokens has very small failure probability.
The label c is any finite stopped information, e.g. the first-heavy prefix. -/
theorem isolate (D : Dist (History H T S P)) (L : Law T S P) (law : D.w = L.weight)
    (B R K : ℕ) (Q : Finset T) (τ : History H T S P → ℕ)
    (owner : T → J) (c : History H T S P → C) (fail : History H T S P → Prop)
    (bpos : 1 ≤ B) (kpos : 1 ≤ K) (rpos : 1 ≤ R)
    (popSize : Fintype.card J * K = B * R)
    (scale : 2*(2*Q.card+1)*Fintype.card S*K^2 + 8*K ≤ R)
    (rare : D.prob fail ≤ 2/((B:ℝ)*R)) :
    ∃ j : J, D.prob (fun x => fail x ∨ D.expensive c fail B (c x) ∨
      j ∈ (defects B H (obs x) Q (τ x)).image owner) ≤ 1/(K:ℝ) := by
  have bp : (1:ℝ) ≤ B := by exact_mod_cast bpos
  have kp : (1:ℝ) ≤ K := by exact_mod_cast kpos
  have rp : (1:ℝ) ≤ R := by exact_mod_cast rpos
  have ep : (Fintype.card J : ℝ)*K = B*(R:ℝ) := by exact_mod_cast popSize
  have scale' : 2*(2*(Q.card:ℝ)+1)*Fintype.card S*K^2 + 8*K ≤ R := by exact_mod_cast scale
  have lower : 8*(K:ℝ) ≤ R := le_trans (le_add_of_nonneg_left (by positivity)) scale'
  let bad (x : History H T S P) := defects B H (obs x) Q (τ x)
  have cover : D.avg (fun x => ((bad x).card:ℝ)) ≤ (Fintype.card J:ℝ) * (1/(2*K)) := by
    apply (defect_bound D L law B Q τ).trans
    rw [←mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ (show (0:ℝ)<K by linarith)
    rw [ep]
    linarith only [mul_le_mul_of_nonneg_left scale' (show (0:ℝ) ≤ B by positivity),
      show (0:ℝ) ≤ B*(K:ℝ) by positivity]
  obtain ⟨j,hj⟩ := D.bundle owner bad cover
  have unk := D.tail c fail (B:=B) (by positivity)
  refine ⟨j,?_⟩
  let risk (x) := D.expensive c fail B (c x)
  let spill (x) := j ∈ (bad x).image owner
  apply (D.prob_union (q:=fail) (r:=fun x => risk x ∨ spill x) (fun _ h => h)).trans
  apply (add_le_add rare ((D.prob_union (q:=risk) (r:=spill) (fun _ h => h)).trans
    (add_le_add (unk.trans (mul_le_mul_of_nonneg_right rare (by positivity))) hj))).trans
  field_simp
  nlinarith only [lower,mul_le_mul_of_nonneg_left lower (show (0:ℝ) ≤ B by positivity),
    mul_le_mul_of_nonneg_right bp (show (0:ℝ) ≤ K by positivity)]

end Cutoff
end
#print axioms Cutoff.Dist.tail
#print axioms Cutoff.Dist.bundle
#print axioms Cutoff.isolate
