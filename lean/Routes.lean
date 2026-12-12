import Integral

/-!
A single walk is identified by its edge-use vector and a constructive
path predicate. Every integral single-sink flow satisfying the exact
source counts supplies one such walk per token, leaving at most cycles.
-/

noncomputable section
open scoped Classical
open Finset
namespace Cutoff.Network.Net

variable {V E T : Type} (G : Net V E)

/-- The edge-use vector of a finite directed walk. -/
inductive Walk : V → V → (E → ℤ) → Prop
  | start (x : V) : Walk x x (fun _ => 0)
  | more {x : V} {h : E → ℤ} (e : E) : Walk x (G.tail e) h →
      Walk x (G.head e) (change h e 1)

lemma nonneg {x y : V} {f : E → ℤ} (h : G.Walk x y f) (e : E) : 0 ≤ f e := by
  induction h with
  | start => exact le_rfl
  | more a _ ih => unfold change; split <;> omega

variable [Fintype E]

lemma balance_walk {x y : V} {f : E → ℤ} (h : G.Walk x y f) (v : V) :
    G.bal f v = step x y v := by
  induction h with
  | start => simp [bal,step]
  | more a _ ih => rw [bal_change,ih,one_mul,compose]

def Access (f : E → ℤ) (x : V) (S : Finset V) : Prop :=
  x ∈ S ∧ ∀ y ∈ S, ∃ g, G.Walk x y g ∧
    (∀ e, g e ≤ f e) ∧ ∀ e, G.head e ∉ S → g e = 0

variable [Fintype V]

theorem walk_one {x z : V} {f : E → ℤ} (nn : ∀ e, 0 ≤ f e)
    (gain : 0 < G.bal f x) (other : ∀ v, v ≠ z → 0 ≤ G.bal f v) :
    ∃ g, G.Walk x z g ∧ ∀ e, g e ≤ f e := by
  let A := univ.filter (G.Access f x)
  have a : A.Nonempty := by
    refine ⟨{x},mem_filter.mpr ⟨mem_univ _, by simp, ?_⟩⟩
    intro y h
    obtain rfl : y=x := mem_singleton.mp h
    exact ⟨_,Walk.start _,nn,fun _ _ => rfl⟩
  obtain ⟨S,hs,best⟩ := exists_max_image A Finset.card a
  have k := (mem_filter.mp hs).2
  by_cases zz : z ∈ S
  · obtain ⟨g,p,q,_⟩ := k.2 z zz
    exact ⟨g,p,q⟩
  exfalso
  have total : 0 < ∑ v ∈ S, G.bal f v :=
    sum_pos' (fun v h => other v (fun p => zz (p ▸ h))) ⟨x,k.1,gain⟩
  rw [G.cut] at total
  obtain ⟨e,te,he,pos⟩ : ∃ e, G.tail e ∈ S ∧ G.head e ∉ S ∧ 0 < f e := by
    by_contra! bad
    apply (not_le.mpr total)
    apply sum_nonpos
    intro e _
    by_cases t : G.tail e ∈ S <;> by_cases h : G.head e ∈ S
    · simp [t,h]
    · simpa [t,h] using bad e t h
    · simpa [t,h] using nn e
    · simp [t,h]
  have next : G.Access f x (insert (G.head e) S) := by
    refine ⟨mem_insert_of_mem k.1,?_⟩
    intro y hy
    rcases mem_insert.mp hy with rfl|h
    · obtain ⟨g,p,l,o⟩ := k.2 _ te
      refine ⟨_,Walk.more e p,?_,?_⟩
      · intro j
        by_cases u : e=j
        · subst j; simp only [change,o _ he];omega
        · simpa [change,u] using l j
      · intro j h
        have u : e ≠ j := by rintro rfl; simp at h
        simp [change,u,o j (fun t => h (mem_insert_of_mem t))]
    · obtain ⟨g,p,l,o⟩ := k.2 _ h
      exact ⟨g,p,l,fun j u => o j (fun t => u (mem_insert_of_mem t))⟩
  have b := best (insert (G.head e) S) (mem_filter.mpr ⟨mem_univ _,next⟩)
  rw [card_insert_of_notMem he] at b;omega

theorem routes (src : T → V) (z : V) (sep : ∀ t, src t ≠ z)
    (U : Finset T) (f : E → ℤ) (nn : ∀ e, 0 ≤ f e)
    (supply : ∀ v, v ≠ z → G.bal f v = ∑ t ∈ U, if src t = v then (1:ℤ) else 0) :
    ∃ h : T → E → ℤ, (∀ t ∈ U, G.Walk (src t) z (h t)) ∧
      ∀ e, ∑ t ∈ U, h t e ≤ f e := by
  induction U using Finset.induction_on generalizing f with
  | empty =>
    exact ⟨fun _ _ => 0,by simp,fun e => by simpa using nn e⟩
  | @insert t U fresh ih =>
    have pos : 0 < G.bal f (src t) := by
      rw [supply _ (sep t),sum_insert fresh,if_pos rfl]
      exact add_pos_of_pos_of_nonneg (by decide) (sum_nonneg (by intro i _;split <;> simp))
    have nonnegFlow (v) (q : v≠z) : 0 ≤ G.bal f v := by
      rw [supply _ q]
      exact sum_nonneg (by intro i _; split <;> simp)
    obtain ⟨g,p,l⟩ := G.walk_one nn pos nonnegFlow
    let r := fun e => f e - g e
    have sr (v : V) (q : v≠z) : G.bal r v = ∑ i ∈ U, if src i = v then (1:ℤ) else 0 := by
      have w : G.bal r v = G.bal f v - G.bal g v := by
        simp [r,bal,sub_mul,sum_sub_distrib]
      rw [w,supply _ q,sum_insert fresh,G.balance_walk p,step,if_neg (Ne.symm q)];omega
    obtain ⟨a,b,c⟩ := ih r (fun e => sub_nonneg.mpr (l e)) sr
    refine ⟨fun i => if i=t then g else a i,?_,?_⟩
    · intro i h
      rcases mem_insert.mp h with v|v
      · subst i;simpa using p
      · simpa [ne_of_mem_of_not_mem v fresh] using b i v
    · intro e
      rw [sum_insert fresh]
      change (if t=t then g else a t) e + (∑ i ∈ U, (if i=t then g else a i) e) ≤ f e
      rw [if_pos rfl]
      have s : (∑ i ∈ U, (if i=t then g else a i) e) = ∑ i ∈ U, a i e :=
        sum_congr rfl (fun i v => by rw [if_neg (ne_of_mem_of_not_mem v fresh)])
      rw [s]
      have y := c e; unfold r at y; omega

end Cutoff.Network.Net
end
#print axioms Cutoff.Network.Net.walk_one
#print axioms Cutoff.Network.Net.routes
