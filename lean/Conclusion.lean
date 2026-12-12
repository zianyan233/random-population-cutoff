import ThinLabels
import Pure
import Maximum

noncomputable section
open scoped Classical
open Finset
namespace Cutoff

namespace Levels
open Recovery Packing Network

variable {P T S A : Type} [Fintype S] {r : Rule A S} (M : Values r)
variable {s d i B : ℕ}

/-- depth d and i remaining groups after the current level, d+i=s. -/
def Level (s d i : ℕ) : Prop :=
  ∀ {P T : Type} [Fintype P] [Fintype T] (g h : Aim (P → S) S),
    Stage s d g h → ∀ (p : P → S) (C : Set S),
      qualified (M.val g h) (Size.bound s (i+1)) p C 0 →
      ∀ x : T → S, (∀ t, x t ∈ C) → (game r h).Hits (atState g) (p,x)

section
variable [Fintype P] [Fintype T]
variable {g h : Aim (P → S) S} {p : P → S} {C : Set S} {x : T → S}

/-- With no spare site, a qualified pattern with a positive number of
exceptional tokens must be terminal. -/
theorem saturated (st : Stage s s g h) (bp : 1 < B)
    (extra : 0 < (extras C x).card)
    (hw : qualified (M.val g h) B p C (hist (extras C x) x)) :
    g p (sites univ x) := by
  let Q := extras C x
  let y := located Q C Unit B x
  have w : pop y = trial B C (hist Q x) := by
    simpa using total Q C Unit B x (fun _ h => (mem_filter.mp h).2)
  have hx : sites univ x ⊆ sites univ y := by
    rintro _ ⟨t,_,rfl⟩
    by_cases a : x t ∈ C
    · exact ⟨.inr ((),⟨x t,a⟩,⟨0,by omega⟩),mem_univ _,rfl⟩
    · exact ⟨.inl ⟨t,mem_filter.mpr ⟨mem_univ _,a⟩⟩,mem_univ _,rfl⟩
  have hv : 0 < M.val g h p (pop y) := by
    have b : (1:ℝ)<B := by exact_mod_cast bp
    rw [w]
    exact lt_of_lt_of_le (sub_pos.mpr ((div_lt_iff₀ (show (0:ℝ)<B by linarith)).mpr (by simpa))) hw
  rcases M.viable g h p y hv with goal|safe
  · exact st.gd _ _ _ hx goal
  have room := st.room p _ safe
  obtain ⟨t,_⟩ := Finset.card_pos.mp extra
  have pos : 0 < num (sites univ y) := card_pos.mpr
    ⟨x t,Set.mem_toFinset.mpr (hx ⟨t,mem_univ _,rfl⟩)⟩
  omega

omit [Fintype S] in
lemma no_extras (inc : ∀ t, x t ∈ C) : extras C x = ∅ := by
  ext t; simp [extras,inc]

omit [Fintype P] [Fintype S] in
lemma pure_witness (b : Good (P → S) S) (h : b p C 0) (inc : ∀ t,x t ∈ C) :
    witness b 0 p x := by
  refine ⟨C,by rw [no_extras inc];simp,?_⟩
  rw [no_extras inc,show hist ∅ x = 0 by ext;simp [hist]]
  exact h

end

variable [Fintype A]

theorem level_step (external : RegularBound) (o : S) (sp : 1 ≤ s)
    (ns : Fintype.card S ≤ s) (na : Fintype.card A ≤ 2^(s^2))
    (sum : d + i = s)
    (childIH : ∀ j, i=j+1 → Level M s (d+1) j) :
    Level M s d i := by
  intro P T fp ft g h stage p C test x inc
  have ps : Fintype.card P ≤ s^2 := by
    rw [sq]; exact stage.names.trans (Nat.mul_le_mul_left s (by omega))
  have ny : Fintype.card (P → S) ≤ s^(s^2) := by
    rw [Fintype.card_fun]
    exact (Nat.pow_le_pow_left ns _).trans (Nat.pow_le_pow_right sp ps)
  obtain ⟨B,res,up,toB⟩ := select (i:=i) ny ns _ (M.mono g h stage.gd stage.sd)
  have bp : 1 < B := by
    have a := (Size.reserve s).trans res
    nlinarith only [a,Nat.zero_le s,Nat.zero_le (s^2)]
  have kp := Size.bound_pos s i
  let b := qualified (M.val g h) B
  apply Game.close (game r h) (atState g) (ok s b)
  · rintro ⟨p',y⟩ ⟨_,D,e,hb⟩
    change (extras D y).card = 0 at e
    have empty := card_eq_zero.mp e
    have iy (t) : y t ∈ D := by
      by_contra n
      have m : t ∈ extras D y := mem_filter.mpr ⟨mem_univ _,n⟩
      rw [empty] at m
      contradiction
    have alone : b p' D 0 := by
      change b p' D (hist (extras D y) y) at hb
      rw [empty,show hist ∅ y = 0 by ext;simp [hist]] at hb
      exact hb
    exact launch external M sp (by omega : 1 ≤ B) kp ns ps na stage.gd stage.sd D
      (up _ _ _ (fun _ => Nat.zero_le _) alone) iy
  · rintro q ⟨p',y⟩ pos ⟨le,D,e,hb⟩
    let Q := extras D y
    change Q.card=q at e
    subst q
    by_cases done : i=0
    · have ds : d=s := by omega
      subst d
      have last := saturated M (C:=D) (x:=y) (p:=p') stage bp pos hb
      refine ⟨fun z => z=(p',y),rfl,?_⟩
      rintro z rfl
      exact .stop (Or.inl last)
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero done
    have bound : ∀ u, hist Q y u ≤ s := fun _ => (card_filter_le _ _).trans le
    have out (t) (m : t ∈ Q) : y t ∉ D := (mem_filter.mp m).2
    have ic (t : Rest Q) : kept Q y t ∈ D := by
      by_contra z
      exact t.property (mem_filter.mpr ⟨mem_univ _,z⟩)
    have hi := upgrade Q M stage.gd stage.sd o ns (by omega : 1 ≤ B) kp p' y D le out
      (up p' D _ bound hb)
    rw [hj] at hi
    have next := childIH j hj _ _ (promote stage b o Q pos le) (mark Q p' y) D hi _ ic
    exact descend Q le r o g h b p' y next
  · exact Or.inr ⟨0,Nat.zero_le s,pure_witness b (toB _ _ _ (fun _ => Nat.zero_le _) test) inc⟩


theorem all_levels (external : RegularBound) (o : S) (sp : 1 ≤ s)
    (ns : Fintype.card S ≤ s) (na : Fintype.card A ≤ 2^(s^2))
    (sum : d+i=s) : Level M s d i := by
  induction i generalizing d with
  | zero =>
    exact level_step M external o sp ns na sum (fun _ eq => by omega)
  | succ i ih =>
    apply level_step M external o sp ns na sum
    intro j eq
    have e : j=i := by omega
    subst j
    intro P T _ _
    exact ih (d:=d+1) (by omega) (P:=P) (T:=T)

def together (F : Set S) : Aim (Empty → S) S := fun _ U => U ⊆ F
def always : Aim (Empty → S) S := fun _ _ => True
def nobody : Empty → S := Empty.elim

def Wins (r : Rule A S) (o : S) (F : Set S) (n : ℕ) :=
  (game r always).Hits (atState (together F)) (nobody,fun _ : Fin n => o)

def start (o : S) (n : ℕ) : S → ℕ := trial n {o} 0

omit [Fintype S] [Fintype A] in
lemma initially (o : S) (n : ℕ) : pop (fun _ : Fin n => o) = start o n := by
  funext a
  by_cases e : a=o
  · subst a; simp [pop,start,trial]
  · simp [pop,start,trial,e,Ne.symm e]

/-- Quantitative gap version: near-certainty at just one finite test
gives almost-sure reachability at every population size. -/
theorem threshold (external : RegularBound) (o : S) (F : Set S) (sp : 1 ≤ s)
    (ns : Fintype.card S ≤ s) (na : Fintype.card A ≤ 2^(s^2))
    (finiteTest : 1 - 1/(Size.cutoff s:ℝ) ≤
        M.val (together F) always nobody (start o (Size.cutoff s))) :
    ∀ n, Wins r o F n := by
  have st : Stage s 0 (together F) always := by
    refine ⟨fun _ _ _ a b => a.trans b,fun _ _ _ _ _ => trivial,by simp,?_⟩
    intro p U _
    exact (card_le_univ _).trans ns
  intro n
  exact all_levels M external o sp ns na (Nat.zero_add s) _ _ st nobody {o} finiteTest
    (fun _ : Fin n => o) (fun _ => rfl)

def ordinary (F : Set S) (n : ℕ) (z : State Empty (Fin n) S) :=
  M.val (together F) always z.1 (pop z.2)

/-- Pointwise Bellman inequalities, only for a single-population objective.
With the uniform support law every legal labelled successor has equal mass. -/
def Bellman (F : Set S) : Prop :=
  ∀ (n : ℕ),
    (∀ x, ordinary M F n x ≤ 1) ∧
    (∀ x, atState (together F) x → ordinary M F n x = 1) ∧
    ∀ x a, (∑ y ∈ univ.filter ((game r always).edge x a), ordinary M F n y) ≤
      ∑ _y ∈ univ.filter ((game r always).edge x a), ordinary M F n x

omit [Fintype A] in
lemma value_one {o : S} {F : Set S} (dp : Bellman M F) (n : ℕ)
    (win : Wins r o F n) : M.val (together F) always nobody (start o n) = 1 := by
  rw [←initially o n]
  obtain ⟨cap,top,step⟩ := dp n
  apply Game.value_one (ordinary M F n) (game r always) (atState (together F)) cap top _ win
  apply Game.bellman _ _ (fun _ _ _ => 1) (fun _ _ _ _ => one_pos)
  intro x a _
  simpa using step x a

/-- The first losing size, if finite, is at most doubly exponential. -/
theorem cutoff (external : RegularBound) (o : S) (F : Set S) (sp : 1 ≤ s)
    (ns : Fintype.card S ≤ s) (na : Fintype.card A ≤ 2^(s^2))
    (dp : Bellman M F)
    (loss : ∃ n, ¬Wins r o F n) :
    ∃ n ≤ 2^2^(Size.quartic s), ¬Wins r o F n := by
  obtain ⟨n,h⟩ := loss
  refine ⟨Size.cutoff s,Size.cutoff_le s,?_⟩
  intro win
  apply h
  apply threshold M external o F sp ns na _ n
  rw [value_one M dp _ win]
  exact sub_le_self _ (by positivity)

end Levels
end Cutoff
end
#print axioms Cutoff.Levels.saturated
#print axioms Cutoff.Levels.level_step
#print axioms Cutoff.Levels.all_levels
#print axioms Cutoff.Levels.threshold
#print axioms Cutoff.Levels.value_one
#print axioms Cutoff.Levels.cutoff
