import FiniteLaw
import Automaton

noncomputable section
open scoped Classical
open Finset
namespace Cutoff

namespace Levels
open Recovery Packing Network
variable {P T S A : Type} {H s B R : ℕ} {r : Rule A S}
variable {g h : Aim (P → S) S} {v : Value (P → S) S}
  {p : P → S} {x : T → S}

def program (r : Rule A S) (g h : Aim (P → S) S) (b : Good (P → S) S) :
    Program S (P → S) A where
  allowed p D L a := Accepts h b p D L (r a)
  move := r
  named a := legal (r a)
  goal := g

variable [Fintype T]

lemma range_sites (x : T → S) : sites univ x = Set.range x := by
  ext; simp [sites]

variable [Fintype S] [Fintype P]

theorem Plan.one (plan : Plan g h r v p x H)
    (mono : ∀ p, Antitone (v p)) (sp : 1 ≤ s) (bp : 1 ≤ B) (rp : Size.budget s < R)
    (ns : Fintype.card S ≤ s) (ps : Fintype.card P ≤ s^2)
    (u : Hist H P T S) (w : 0 < plan.F.w u) (i : ℕ) (lt : i < H)
    (before : ∀ j ≤ i, ¬g (named u j) (sites univ (obs u j)))
    (low : ¬plan.F.expensive (pref i) (trouble g h) ((B:ℝ)*R/4) (pref i u))
    (safe : h (named u i) (sites univ (obs u i)))
    (D L : Set S) (split : D ∪ L = sites univ (obs u i))
    (heavy : ∀ a ∈ D, s^2*B ≤ pop (obs u i) a)
    (light : ∀ a ∈ L, a ∉ D ∧ a ∈ sites univ (obs u i)) :
    Accepts h (qualified v B) (named u i) D L (r (plan.act i u)) := by
  rw [←split] at safe
  have eq (z : Hist H P T S) := again i (i+1) z (Nat.le_succ _)
  have en (z : Hist H P T S) : named (pref (i+1) z) (i+1) = named z (i+1) :=
    congrArg Prod.fst (pick z _ _ le_rfl)
  have eo (z : Hist H P T S) : obs (pref (i+1) z) (i+1) = obs z (i+1) :=
    congrArg Prod.snd (pick z _ _ le_rfl)
  refine letter h v mono (named u i) (obs u i) D L _ bp sp rp ns ps
    safe heavy light plan.F (pref (i+1)) (fun z => pref i z = pref i u)
    (trouble g h) (fun z => named z (i+1)) (fun z => obs z (i+1)) ?_ ?_ ?_ ?_ ?_
  · simp only [eq]
    exact plan.F.prob_pos w rfl
  · obtain ⟨a,b⟩ := plan.path u w i lt
    exact Nat.mul_pos (card_pos.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,a⟩⟩)
      (card_pos.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,b⟩⟩)
  · simp only [eq,en,eo]
    exact plan.cylinder u w i lt
  · simp only [eq,en,eo]
    intro z wz shared
    apply plan.future z wz _ lt
    intro j hj
    have ez := (pref_eq i z u).mp shared j (by omega)
    have a : named z j = named u j := congrArg Prod.fst ez
    have b : obs z j = obs u j := congrArg Prod.snd ez
    rw [a,b]
    exact before j (by omega)
  · simp only [eq]
    exact not_lt.mp low

theorem Plan.play (plan : Plan g h r v p x H)
    (mono : ∀ p, Antitone (v p)) (sp : 1 ≤ s) (bp : 1 ≤ B) (rp : Size.budget s < R)
    (ns : Fintype.card S ≤ s) (ps : Fintype.card P ≤ s^2)
    (rare : plan.F.prob (trouble g h) ≤ 2/((B:ℝ)*R)) :
    (program r g h (qualified v B)).Play T (s^2*B) p x := by
  have res : 4 < R := by
    have w := Size.reserve s
    nlinarith only [w,rp,Nat.zero_le s,Nat.zero_le (s^2)]
  have big : (4:ℝ)<(B:ℝ)*R := by
    exact_mod_cast res.trans_le (Nat.le_mul_of_pos_left _ bp)
  obtain ⟨u,w,l,z⟩ := plan.F.lucky H pref (trouble g h) _ nested big rare
  have win : reaches g h u := not_not.mp l
  obtain ⟨k,hk,goal,ok⟩ := win
  have first : ∃ j, j ≤ k ∧ g (named u j) (sites univ (obs u j)) := ⟨k,le_rfl,goal⟩
  let m := Nat.find first
  have spec : m ≤ k ∧ g (named u m) (sites univ (obs u m)) := Nat.find_spec first
  obtain ⟨a,b⟩ := plan.start u w
  rw [←a,←b]
  let axis (i : ℕ) := (program r g h (qualified v B)).Play T (s^2*B) (named u i) (obs u i)
  apply Nat.decreasingInduction' (P:=axis) _ (Nat.zero_le m)
  · exact .stop (by rw [range_sites] at spec; exact spec.2)
  intro i lt _ ih
  let D := {a | a ∈ sites univ (obs u i) ∧ s^2*B ≤ pop (obs u i) a}
  let L := {a | a ∈ sites univ (obs u i) ∧ pop (obs u i) a < s^2*B}
  have split : D ∪ L = sites univ (obs u i) := by
    ext c; simp only [Set.mem_union,D,L,Set.mem_ofPred_eq,←and_or_left,le_or_gt,and_true]
  have step := plan.path u w i (lt.trans_le (spec.1.trans hk))
  refine .step (a:=plan.act i u) (D:=D) (L:=L) ?_ ?_ ?_ ?_ step.1 step.2 ih
  · apply plan.one mono sp bp rp ns ps u w i (lt.trans_le (spec.1.trans hk)) _
      (z i (lt.le.trans (spec.1.trans hk))) (ok i (lt.trans_le spec.1)) D L split
      (fun _ c => c.2) (fun _ e => ⟨fun f => e.2.not_ge f.2,e.1⟩)
    intro j le terminal
    exact Nat.find_min first (le.trans_lt lt) ⟨le.trans (lt.le.trans spec.1),terminal⟩
  · exact Set.disjoint_left.mpr fun _ hd hl => hl.2.not_ge hd.2
  · intro t;rw [split];exact ⟨t,mem_univ _,rfl⟩
  · exact fun _ hd => hd.2.le


omit [Fintype P] in
theorem guarded_path {b : Good (P → S) S}
    (ns : Fintype.card S ≤ s) (sd : Down h)
    (w : (program r g h b).Play T 1 p x) :
    (game r h).Path (Game.base (atState g) (ok s b)) (atState g) (p,x) := by
  induction w with
  | stop last =>
    exact .stop (by unfold atState;rw [range_sites];exact last)
  | @step p x D L a p' y permit _ scope cap mv step _ ih =>
    have valid : Accepts h b p D L (r a) := permit
    refine .step (a:=a) (y:=(p',y)) ?_ ?_ ⟨mv,step⟩ ih
    · exact sd _ _ _ (fun _ ⟨t,_,e⟩ => e ▸ scope t) valid.1
    · rintro ⟨q,z⟩ ⟨m₁,m₂⟩
      obtain ⟨k,le,v⟩ := all_moves ns valid scope (Program.one_per_site cap) m₁ m₂
      exact Or.inr ⟨k,le,v⟩

omit [Fintype P] [Fintype T] in
lemma test_count (C : Set S) (m : ℕ) : pop (Program.test C m) = trial m C 0 := by
  funext a
  unfold trial
  by_cases e : a ∈ C
  · rw [if_pos e]
    conv_rhs => rw [←Fintype.card_fin m,←card_univ]
    symm
    apply card_bij (fun i _ => (⟨a,e⟩,i))
    · exact fun _ _ => mem_filter.mpr ⟨mem_univ _,rfl⟩
    · exact fun _ _ _ _ eq => (Prod.mk.inj eq).2
    · rintro ⟨t,i⟩ h
      have eq : t.val=a := (mem_filter.mp h).2
      subst a
      exact ⟨i,mem_univ _,rfl⟩
  · rw [if_neg e]
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨t,i⟩ h
    have eq : t.val=a := (mem_filter.mp h).2
    exact e (eq ▸ t.property)

theorem launch [Fintype A] {K : ℕ} (external : RegularBound) (M : Values r)
    (sp : 1 ≤ s) (bp : 1 ≤ B) (kp : 1 ≤ K)
    (ns : Fintype.card S ≤ s) (ps : Fintype.card P ≤ s^2)
    (na : Fintype.card A ≤ 2^(s^2)) (gd : Down g) (sd : Down h)
    (C : Set S) (init : qualified (M.val g h) (B*Size.ratio s K) p C 0)
    (origin : ∀ t, x t ∈ C) :
    (game r h).Path (Game.base (atState g) (ok s (qualified (M.val g h) B)))
      (atState g) (p,x) := by
  let R := Size.ratio s K
  have rp : Size.budget s < R := by
    have h : 1 < Size.budget s := by
      have a := Size.reserve s; nlinarith only [a,Nat.zero_le s,Nat.zero_le (s^2)]
    apply lt_of_lt_of_le _ (Size.square (s:=s) kp)
    exact (show Size.budget s < (Size.budget s)^2 by nlinarith).trans_le
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos kp))
  have mp : 0 < B*R := Nat.mul_pos bp (Size.ratio_pos _ _ kp)
  obtain ⟨H,plan,rare⟩ := M.from_test (g:=g) (h:=h) (x:=Program.test C (B*R)) (p:=p) mp
    (by rw [test_count];exact init)
  rw [Nat.cast_mul] at rare
  have play := plan.play (M.mono g h gd sd) sp bp rp ns ps rare
  have ny : Fintype.card (P → S) ≤ s^(s^2) := by
    rw [Fintype.card_fun]
    exact (Nat.pow_le_pow_left ns _).trans (Nat.pow_le_pow_right sp ps)
  exact guarded_path ns sd ((program r g h (qualified (M.val g h) B)).expand external
    sp kp bp ns ny na gd C p play x origin)

end Levels
end Cutoff
end
#print axioms Cutoff.Levels.Plan.one
#print axioms Cutoff.Levels.Plan.play
#print axioms Cutoff.Levels.guarded_path
#print axioms Cutoff.Levels.launch
