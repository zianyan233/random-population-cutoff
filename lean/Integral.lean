import Resources
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
Integral single-sink routing from an integer-scaled fractional flow.
The proof permits loops and parallel arcs. A vertex is reachable if a
unit can be sent there while preserving capacities. We keep the edges
crossing the current reached set untouched until adding a new vertex.
-/

noncomputable section
open scoped Classical
open Finset
namespace Cutoff
namespace Network

variable {V E : Type} [Fintype E]

def step (x y v : V) : ℤ := (if x = v then 1 else 0) - (if y = v then 1 else 0)

lemma step_sum (x y : V) (S : Finset V) :
    ∑ v ∈ S, step x y v = (if x ∈ S then 1 else 0) - (if y ∈ S then 1 else 0) := by
  simp [step, sum_sub_distrib]

lemma compose (x y z v : V) : step x y v + step y z v = step x z v := by
  unfold step; omega

structure Net (V E : Type) where
  tail : E → V
  head : E → V
  cap : E → ℕ

namespace Net

variable (G : Net V E)

def Legal (f : E → ℤ) : Prop := ∀ e, 0 ≤ f e ∧ f e ≤ G.cap e

def bal (f : E → ℤ) (v : V) : ℤ := ∑ e, f e * step (G.tail e) (G.head e) v

theorem cut (f : E → ℤ) (S : Finset V) :
    ∑ v ∈ S, G.bal f v = ∑ e, f e *
      ((if G.tail e ∈ S then 1 else 0) - (if G.head e ∈ S then 1 else 0)) := by
  unfold bal
  rw [sum_comm]
  apply sum_congr rfl;intro e _
  rw [←mul_sum,step_sum]

def change (f : E → ℤ) (a : E) (q : ℤ) : E → ℤ :=
  fun e => f e + if a = e then q else 0

lemma bal_change (f : E → ℤ) (a : E) (q : ℤ) (v : V) :
    G.bal (change f a q) v = G.bal f v + q * step (G.tail a) (G.head a) v := by
  simp [bal,change,add_mul,sum_add_distrib,ite_mul]

def Reached (f : E → ℤ) (x : V) (S : Finset V) : Prop :=
  x ∈ S ∧ ∀ y ∈ S, ∃ g : E → ℤ, G.Legal g ∧
    (∀ v, G.bal g v = G.bal f v + step x y v) ∧
    ∀ e, (G.tail e ∉ S ∨ G.head e ∉ S) → g e = f e

lemma start (f : E → ℤ) (hf : G.Legal f) (x : V) : G.Reached f x {x} := by
  constructor
  · simp
  intro y hy
  obtain rfl : y=x := mem_singleton.mp hy
  exact ⟨f,hf,fun v => by simp [step],fun _ _ => rfl⟩

lemma extend {f : E → ℤ} {x y z : V} {S : Finset V} (a : E) (q : ℤ)
    (k : G.Reached f x S) (hy : y ∈ S) (hz : z ∉ S)
    (arc : (G.tail a = y ∧ G.head a = z ∧ q=1) ∨
           (G.tail a = z ∧ G.head a = y ∧ q = -1))
    (margin : 0 ≤ f a + q ∧ f a + q ≤ G.cap a) :
    G.Reached f x (insert z S) := by
  refine ⟨mem_insert_of_mem k.1,?_⟩
  intro u hu
  rcases mem_insert.mp hu with rfl|h
  · obtain ⟨g,l,b,o⟩ := k.2 y hy
    have eq : g a = f a := o a (by
      rcases arc with ⟨_,p,_⟩|⟨p,_,_⟩
      · exact Or.inr (p ▸ hz)
      · exact Or.inl (p ▸ hz))
    refine ⟨change g a q, ?_, ?_, ?_⟩
    · intro e
      by_cases d : a=e
      · subst e; simpa [change,eq] using margin
      · simpa [change,d] using l e
    · intro v
      rw [bal_change,b,add_assoc]
      congr 1
      rcases arc with ⟨i,j,rfl⟩|⟨i,j,rfl⟩
      · rw [one_mul,i,j,compose]
      · rw [i,j];unfold step;ring
    · intro e he
      have sep : a ≠ e := by
        rintro rfl
        rcases arc with ⟨i,j,_⟩|⟨i,j,_⟩ <;> simp [i,j,hy] at he
      simp only [change,if_neg sep,add_zero]
      apply o
      rcases he with u|u
      · exact Or.inl (fun t => u (mem_insert_of_mem t))
      · exact Or.inr (fun t => u (mem_insert_of_mem t))
  · obtain ⟨g,l,b,o⟩ := k.2 u h
    refine ⟨g,l,b,fun e a => o e ?_⟩
    rcases a with t|t
    · exact Or.inl (fun h => t (mem_insert_of_mem h))
    · exact Or.inr (fun h => t (mem_insert_of_mem h))


variable [Fintype V]

/-- If the current integral flow has positive deficit at x and no
negative deficit away from z, increase it by one unit from x to z. -/
theorem augment {d : ℤ} {F f : E → ℤ} {x z : V}
    (frac : ∀ e, 0 ≤ F e ∧ F e ≤ d*(G.cap e:ℤ))
    (hf : G.Legal f) (pos : d * G.bal f x < G.bal F x)
    (good : ∀ v, v≠z → d * G.bal f v ≤ G.bal F v) :
    ∃ g, G.Legal g ∧ ∀ v, G.bal g v = G.bal f v + step x z v := by
  let A := univ.filter (G.Reached f x)
  have a : A.Nonempty := ⟨{x},mem_filter.mpr ⟨mem_univ _,G.start f hf x⟩⟩
  obtain ⟨S,hs,best⟩ := exists_max_image A Finset.card a
  have k := (mem_filter.mp hs).2
  by_cases zz : z ∈ S
  · obtain ⟨g,p,q,_⟩ := k.2 z zz
    exact ⟨g,p,q⟩
  exfalso
  have bigger {t} (u : t ∉ S) (v : G.Reached f x (insert t S)) : False := by
    have b := best (insert t S) (mem_filter.mpr ⟨mem_univ _,v⟩)
    rw [card_insert_of_notMem u] at b;omega
  have crossing : d * ∑ v ∈ S, G.bal f v < ∑ v ∈ S, G.bal F v := by
    rw [mul_sum]
    exact sum_lt_sum (fun v hv => good v (fun e => zz (e ▸ hv))) ⟨x,k.1,pos⟩
  apply (not_le.mpr crossing)
  rw [G.cut,G.cut,mul_sum]
  apply sum_le_sum
  intro e _
  obtain ⟨lo,hi⟩ := frac e
  obtain ⟨u,w⟩ := hf e
  by_cases aa : G.tail e ∈ S <;> by_cases bb : G.head e ∈ S
  · simp [aa,bb]
  · have eq : f e = G.cap e := by
      by_contra bad
      exact bigger bb (G.extend e 1 k aa bb (Or.inl ⟨rfl,rfl,rfl⟩) (by omega))
    simpa [aa,bb,eq] using hi
  · have eq : f e = 0 := by
      by_contra bad
      exact bigger aa (G.extend e (-1) k bb aa (Or.inr ⟨rfl,rfl,rfl⟩) (by omega))
    simpa [aa,bb,eq] using lo
  · simp [aa,bb]

/-- A common-denominator fractional certificate on a finite network
with one sink and integral source quotas yields an integral routing. -/
theorem integral {d : ℤ} {F : E → ℤ} (z : V) (q : V → ℕ)
    (dpos : 0<d) (frac : ∀ e, 0 ≤ F e ∧ F e ≤ d * (G.cap e:ℤ))
    (demand : ∀ v, v≠z → G.bal F v = d * (q v:ℤ)) :
    ∃ g, G.Legal g ∧ ∀ v, v≠z → G.bal g v = (q v:ℤ) := by
  let S := univ.erase z
  have sm (v : V) : v ∈ S ↔ v ≠ z := by simp [S]
  let goal := ∃ g, G.Legal g ∧ ∀ v, v≠z → G.bal g v = (q v:ℤ)
  have iter (n : ℕ) (f : E → ℤ) (leg : G.Legal f)
      (cap : ∀ v, v≠z → G.bal f v ≤ (q v:ℤ))
      (gap : ∑ v ∈ S, (q v:ℤ) - ∑ v ∈ S, G.bal f v ≤ (n:ℤ)) : goal := by
    induction n using Nat.strong_induction_on generalizing f with
    | h n ih =>
      by_cases done : ∀ v, v ≠ z → G.bal f v = (q v:ℤ)
      · exact ⟨f,leg,done⟩
      push Not at done
      obtain ⟨x,hx,e⟩ := done
      have p := lt_of_le_of_ne (cap x hx) e
      have lt : ∑ v ∈ S, G.bal f v < ∑ v ∈ S, (q v:ℤ) :=
        sum_lt_sum (fun v h => cap v ((sm v).mp h)) ⟨x,(sm x).mpr hx,p⟩
      obtain ⟨g,l,b⟩ := G.augment (f:=f) (x:=x) (z:=z) frac leg
        (by rw [demand _ hx]; exact mul_lt_mul_of_pos_left p dpos)
        (by intro v h; rw [demand v h]; exact mul_le_mul_of_nonneg_left (cap v h) dpos.le)
      have total : ∑ v ∈ S, G.bal g v = (∑ v ∈ S, G.bal f v) + 1 := by
        simp_rw [b]
        rw [sum_add_distrib,step_sum,if_pos ((sm x).mpr hx),if_neg (by simp [S]),sub_zero]
      refine ih (n-1) (by omega) g l ?_ (by omega)
      intro v h
      rw [b,step,if_neg (Ne.symm h),sub_zero]
      by_cases same : x=v
      · subst v;rw [if_pos rfl];omega
      · rw [if_neg same,add_zero];exact cap v h
  exact iter (∑ v ∈ S, q v) (fun _ => 0) (fun _ => by simp)
    (fun _ _ => by simp [bal]) (by simp [bal])

end Net
end Network
end Cutoff
end
#print axioms Cutoff.Network.Net.augment
#print axioms Cutoff.Network.Net.integral
