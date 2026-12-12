import Routes
import Mathlib.Data.Fintype.BigOperators

/-!
Scale a uniform bundle of token walks, round it with a single sink,
then apply a stated premise expressing the external regular-language
fair-flow alternative. No estimate on a single origin is substituted for
the simultaneous transfer requirement.
-/
noncomputable section
open scoped Classical
open Finset
namespace Cutoff.Network

variable {V E C : Type} [Fintype C]

def copies (src : C → V) (v : V) : ℕ := ∑ c, if src c=v then 1 else 0

lemma starts (src : C → V) (m : ℕ) (v : V) :
    (∑ t : C × Fin m, if src t.1 = v then (1:ℤ) else 0) =
       (m:ℤ) * copies src v := by
  rw [Fintype.sum_prod_type]
  unfold copies
  push_cast
  rw [mul_sum]
  apply sum_congr rfl
  intro c _
  by_cases e : src c = v <;> simp [e]

namespace Net
variable (G : Net V E) (src : C → V) (z : V)

/-- Edge capacities scaled by H. A unit edge permits at most H paths.
A capacity-zero edge is never traversed. -/
def Bundle (m H : ℕ) : Prop :=
  ∃ h : C × Fin m → E → ℤ, (∀ t, G.Walk (src t.1) z (h t)) ∧
    ∀ e, (∑ t, h t e) ≤ (H:ℤ) * G.cap e

variable [Fintype V] [Fintype E]

theorem compress {m H q : ℕ} (sep : ∀ c, src c ≠ z)
    (pos : 0 < m) (fit : H*q ≤ m) (t : G.Bundle src z m H) :
    G.Bundle src z q 1 := by
  obtain ⟨walk,w,cap⟩ := t
  let F := fun e => (q:ℤ)*(∑ i, walk i e)
  have lim (e) : 0 ≤ F e ∧ F e ≤ (m:ℤ)*G.cap e := by
    have nonneg : 0 ≤ ∑ i, walk i e := sum_nonneg (fun i _ => G.nonneg (w i) e)
    refine ⟨mul_nonneg (by positivity) nonneg,?_⟩
    calc
      _ ≤ (q:ℤ)*((H:ℤ)*G.cap e) := mul_le_mul_of_nonneg_left (cap e) (by positivity)
      _ = ((H:ℤ)*q)*G.cap e := by ring
      _ ≤ (m:ℤ)*G.cap e := mul_le_mul_of_nonneg_right (by exact_mod_cast fit) (by positivity)
  let demand := fun v => q * copies src v
  have quotas (v) (ne : v ≠ z) : G.bal F v = (m:ℤ)*(demand v:ℤ) := by
    calc
      _ = (q:ℤ) * ∑ i, G.bal (walk i) v := by
        unfold bal F
        simp_rw [mul_assoc,Finset.sum_mul]
        rw [←mul_sum,sum_comm]
      _ = (q:ℤ) * ∑ i : C × Fin m, if src i.1 = v then (1:ℤ) else 0 := by
        congr 1
        exact sum_congr rfl (fun i _ => by rw [G.balance_walk (w i),step,if_neg (Ne.symm ne),sub_zero])
      _ = (m:ℤ)*(demand v:ℤ) := by rw [starts];unfold demand;push_cast;ring
  obtain ⟨g,l,b⟩ := G.integral z demand (by exact_mod_cast pos) lim quotas
  have supply (v) (hz : v ≠ z) :
      G.bal g v = ∑ t : C × Fin q, if src t.1 = v then (1:ℤ) else 0 := by
    rw [b _ hz,starts];simp [demand]
  obtain ⟨routes,p,h⟩ := G.routes (fun t : C × Fin q => src t.1) z
    (fun t => sep t.1) univ g (fun e => (l e).1) supply
  exact ⟨routes,fun i => p _ (mem_univ i),fun e => by
    simpa using (h e).trans (l e).2⟩

end Net
end Cutoff.Network
end
#print axioms Cutoff.Network.Net.compress
