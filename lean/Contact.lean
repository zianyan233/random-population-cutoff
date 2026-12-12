import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

noncomputable section
open scoped Classical
open Finset
namespace Cutoff

variable {T S : Type} [Fintype T]

/-- Anonymous occupancies, and those tokens on B-light states. -/
def pop (x : T → S) (a : S) : ℕ := #(univ.filter fun u => x u = a)

def light (B : ℕ) (x : T → S) : Finset T :=
  univ.filter fun u => pop x (x u) < B

lemma mem_light {B : ℕ} {x : T → S} {t : T} : t ∈ light B x ↔ pop x (x t) < B := by
  simp [light]

lemma small [Fintype S] (B : ℕ) (x : T → S) :
    #(light B x) ≤ Fintype.card S * B := by
  let part (a : S) := if pop x a < B then univ.filter (fun u => x u=a) else ∅
  have sub : light B x ⊆ univ.biUnion part := by
    intro u h
    refine mem_biUnion.mpr ⟨x u, mem_univ _, ?_⟩
    rw [show part (x u) = _ from if_pos (mem_light.mp h)]
    exact mem_filter.mpr ⟨mem_univ _,rfl⟩
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _ : S, B := by
      apply sum_le_sum
      intro a _
      dsimp [part]
      split
      · exact Nat.le_of_lt (by assumption : pop x a < B)
      · simp
    _ = _ := by simp

lemma pop_equiv (x : T → S) (e : T ≃ T) (a : S) : pop (x ∘ e) a = pop x a := by
  apply Finset.card_bij (fun i _ => e i)
  · intro i hi; exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
  · intro i _ j _ h; exact e.injective h
  · intro j hj
    refine ⟨e.symm j,?_,e.apply_symm_apply _⟩
    simpa using hj

abbrev Trace (T S : Type) := ℕ → T → S

/-- Exchange identities from their first common site onwards. -/
def Seen (p : Trace T S) (t u : T) (i : ℕ) := ∃ j ≤ i, p j t = p j u

def perm (p : Trace T S) (t u : T) (i : ℕ) : T ≃ T :=
  if Seen p t u i then Equiv.swap t u else Equiv.refl _

def switchAt (p : Trace T S) (t u : T) : Trace T S := fun i => p i ∘ perm p t u i

omit [Fintype T] in
lemma switched (p : Trace T S) (t u : T) (i : ℕ) (h : Seen p t u i) :
    switchAt p t u i t = p i u ∧ switchAt p t u i u = p i t := by
  simp [switchAt,perm,h]

omit [Fintype T] in
lemma unswitched (p : Trace T S) (t u : T) (i : ℕ) (h : ¬Seen p t u i) :
    switchAt p t u i = p i := by simp [switchAt,perm,h]

omit [Fintype T] in
lemma meet_iff (p : Trace T S) (t u : T) (i : ℕ) :
    switchAt p t u i t = switchAt p t u i u ↔ p i t = p i u := by
  by_cases k : Seen p t u i
  · rw [(switched _ _ _ _ k).1,(switched _ _ _ _ k).2,eq_comm]
  · rw [unswitched _ _ _ _ k]

lemma switch_pop (p : Trace T S) (t u : T) (i : ℕ) :
    pop (switchAt p t u i) = pop (p i) := funext (pop_equiv _ _)

omit [Fintype T] in
lemma swap_twice (p : Trace T S) (t u : T) :
    switchAt (switchAt p t u) t u = p := by
  funext i x
  have ee : Seen (switchAt p t u) t u i ↔ Seen p t u i := by simp [Seen,meet_iff]
  have ep : perm (switchAt p t u) t u i = perm p t u i := by simp only [perm,ee]
  change p i (perm p t u i (perm (switchAt p t u) t u i x)) = _
  rw [ep]; unfold perm; split <;> simp

def stop (B H : ℕ) (p : Trace T S) (t : T) : ℕ :=
  Nat.find (p := fun i => i=H ∨ t ∉ light B (p i)) ⟨H,Or.inl rfl⟩

lemma stop_le (B H : ℕ) (p : Trace T S) (t : T) : stop B H p t ≤ H :=
  Nat.find_min' _ (Or.inl rfl)

lemma early {B H : ℕ} {p : Trace T S} {t : T} {i : ℕ} (hi : i < stop B H p t) :
    t ∈ light B (p i) := by
  by_contra h
  exact Nat.find_min _ hi (Or.inr h)

lemma hit {B H : ℕ} {p : Trace T S} {t : T} (h : stop B H p t < H) :
    t ∉ light B (p (stop B H p t)) := by
  exact (Nat.find_spec (p:=fun i => i=H ∨ t ∉ light B (p i)) ⟨H,Or.inl rfl⟩).resolve_left h.ne

/-- Contacts include t itself if its pre-stopping interval is nonempty. -/
def met (B H : ℕ) (p : Trace T S) (t : T) : Finset T :=
  univ.filter fun u => ∃ i < stop B H p t, p i t = p i u

def charged (B H : ℕ) (p : Trace T S) (t : T) : Finset T :=
  light B (p (stop B H p t - 1))

/-- Either the contacted label is light just before t's stop, or it is
light just before the stop on the transposed trajectory. -/
theorem charge {B H : ℕ} (p : Trace T S) (t u : T) (h : u ∈ met B H p t) :
    u ∈ charged B H p t ∨ u ∈ charged B H (switchAt p t u) t := by
  rw [met,mem_filter] at h
  by_cases a : u ∈ charged B H p t
  · exact Or.inl a
  right
  let q := switchAt p t u
  have e := h.2
  let i := Nat.find e
  have hi : i < stop B H p t ∧ p i t = p i u := Nat.find_spec e
  have swap (j) (hj : i ≤ j) : q j t = p j u ∧ q j u = p j t :=
    switched p t u j ⟨i,hj,hi.2⟩
  have hx := stop_le B H p t
  have hf : stop B H q t < stop B H p t := by
    by_contra! k
    have low := early (p:=q) (B:=B) (H:=H) (t:=t) (i:=stop B H p t - 1) (by omega)
    rw [mem_light,show pop (q _) = _ from switch_pop p t u _,(swap _ (by omega)).1] at low
    exact a (mem_light.mpr low)
  have lower : i < stop B H q t := by
    by_contra! k
    have high := hit (hf.trans_le hx)
    have low := early hf
    have same : q (stop B H q t) t = p (stop B H q t) t := by
      by_cases se : Seen p t u (stop B H q t)
      · obtain ⟨j,hj,v⟩ := se
        have ji : i ≤ j := Nat.find_min' e ⟨by omega,v⟩
        have id : stop B H q t = i := by omega
        rw [id,(swap _ le_rfl).1,hi.2]
      · rw [show q (stop B H q t) = _ from unswitched p t u _ se]
    rw [mem_light,show pop (q _) = _ from switch_pop p t u _,same] at high
    exact high (mem_light.mp low)
  change u ∈ light B (q (stop B H q t-1))
  rw [mem_light,show pop (q _) = _ from switch_pop p t u _,(swap _ (by omega)).2]
  exact mem_light.mp (early (p:=p) (B:=B) (H:=H) (t:=t) (i:=stop B H q t - 1) (by omega))

end Cutoff
end
#print axioms Cutoff.small
#print axioms Cutoff.swap_twice
#print axioms Cutoff.charge
