import Exchange
import Mathlib.Algebra.BigOperators.Ring.Finset

noncomputable section
open scoped Classical
open Finset
namespace Cutoff

variable {Ω T S P : Type} {H : ℕ} [Fintype Ω] [Fintype T]

def oneIf (p : Prop) : ℝ := if p then 1 else 0

lemma oneIf_nonneg (p : Prop) : 0 ≤ oneIf p := by unfold oneIf;split <;> simp

lemma oneIf_union {p q r : Prop} (h : p → q ∨ r) :
    oneIf p ≤ oneIf q + oneIf r := by
  by_cases hp : p
  · rcases h hp with e|e
    · simp [oneIf,hp,e]; split <;> norm_num
    · simp [oneIf,hp,e]; split <;> norm_num
  · simpa [oneIf,hp] using add_nonneg (oneIf_nonneg q) (oneIf_nonneg r)

lemma count_one (a : Finset T) : (a.card:ℝ) = ∑ j, oneIf (j∈a) := by
  have f : univ.filter (fun j => j∈a) = a := by ext; simp
  have z := sum_boole (R:=ℝ) (fun j => j∈a) univ
  rw [f] at z
  rw [z.symm]; apply sum_congr rfl; intro j _
  by_cases h : j ∈ a <;> simp [oneIf,h]

structure Dist (Ω : Type) [Fintype Ω] where
  w : Ω → ℝ
  nonneg : ∀ x, 0 ≤ w x
  total : ∑ x, w x = 1

def Dist.avg (D : Dist Ω) (f : Ω → ℝ) := ∑ x, D.w x * f x

namespace Dist
variable (D : Dist Ω)

lemma const (a : ℝ) : D.avg (fun _ => a) = a := by
  simp only [avg, ←sum_mul, D.total, one_mul]

lemma add (f g : Ω → ℝ) :
    D.avg (fun x => f x + g x) = D.avg f + D.avg g := by simp only [avg,mul_add,sum_add_distrib]

lemma scale (f : Ω → ℝ) (a : ℝ) :
    D.avg (fun x => f x * a) = D.avg f * a := by simp only [avg,sum_mul,mul_assoc]

lemma mono {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) : D.avg f ≤ D.avg g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (D.nonneg x)

lemma bound {f : Ω → ℝ} {k : ℝ} (h : ∀ x, f x ≤ k) : D.avg f ≤ k :=
  (D.mono (g:=fun _ => k) h).trans (D.const _).le

lemma through {ι : Type} (s : Finset ι) (f : ι → Ω → ℝ) :
    D.avg (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s,D.avg (f i) := by
  unfold avg; simp_rw [mul_sum];rw [sum_comm]

lemma equiv (e : Ω ≃ Ω) (w : ∀ x, D.w (e x) = D.w x) (f : Ω → ℝ) :
    D.avg (fun x => f (e x))=D.avg f := by
  unfold avg
  have h := e.sum_comp (fun x => D.w x * f x)
  simpa only [w] using h
end Dist

variable [Fintype S] [Fintype P]

theorem contacts (D : Dist (History H T S P)) (L : Law T S P) (law : D.w = L.weight)
    (B : ℕ) (t : T) :
    D.avg (fun x => (#(met B H (obs x) t):ℝ)) ≤ 2*Fintype.card S*B := by
  let touched (u : T) (x : History H T S P) := oneIf (u ∈ met B H (obs x) t)
  let cost (u : T) (x : History H T S P) := oneIf (u ∈ charged B H (obs x) t)
  have h (u : T) : D.avg (touched u) ≤ D.avg (cost u) + D.avg (cost u) := by
    let e : History H T S P ≃ History H T S P := relabel t u
    have w (x) : D.w (e x) = D.w x := by rw [law];exact L.invariant x t u
    calc
      _ ≤ D.avg (fun x => cost u x + cost u (e x)) := by
        apply D.mono; intro x
        dsimp [cost,touched,e,relabel]
        rw [shift_obs]
        exact oneIf_union (charge _ _ _)
      _ = _ := by rw [D.add,D.equiv e w]
  have upper : ∑ u, D.avg (cost u) ≤ (Fintype.card S : ℝ) * B := by
    rw [← D.through univ cost]
    apply D.bound
    intro x
    unfold cost
    rw [← count_one]
    exact_mod_cast small B (obs x (stop B H (obs x) t-1))
  simp_rw [count_one]
  change D.avg (fun x => ∑ u, touched u x) ≤ _
  rw [D.through univ touched]
  have H' := sum_le_sum (s:=univ) (fun u _ => h u)
  rw [sum_add_distrib] at H'
  linarith only [H',upper]

def defects (B H : ℕ) (p : Trace T S) (Q : Finset T) (τ : ℕ) : Finset T :=
  light B (p τ) ∪ Q.biUnion (met B H p)

theorem defect_bound (D : Dist (History H T S P)) (L : Law T S P) (law : D.w = L.weight)
    (B : ℕ) (Q : Finset T) (τ : History H T S P → ℕ) :
    D.avg (fun x => (#(defects B H (obs x) Q (τ x)):ℝ)) ≤
      (2*(Q.card:ℝ)+1)*Fintype.card S*B := by
  let f (t : T) (x : History H T S P) : ℝ := #(met B H (obs x) t)
  calc
    _ ≤ D.avg (fun x => (Fintype.card S : ℝ) * B + ∑ t ∈ Q,f t x) := by
      apply D.mono;intro x
      have r := (card_union_le (light B (obs x (τ x))) (Q.biUnion (met B H (obs x)))).trans
        (Nat.add_le_add (small B _) card_biUnion_le)
      unfold f
      exact_mod_cast r
    _ = _ := D.add _ _
    _ ≤ (Fintype.card S:ℝ) * B + ∑ _t ∈ Q,2*(Fintype.card S:ℝ)*B := by
      rw [D.const,D.through Q f]
      exact add_le_add le_rfl (sum_le_sum fun t _ => contacts D L law B t)
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring

end Cutoff
end
#print axioms Cutoff.contacts
#print axioms Cutoff.defect_bound
