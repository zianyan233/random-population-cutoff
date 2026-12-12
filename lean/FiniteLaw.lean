import Portal

noncomputable section
open scoped Classical
open Finset
namespace Cutoff

namespace Levels
open Recovery Packing
variable {P T S A : Type} {H : ℕ}

abbrev Hist (H : ℕ) (P T S : Type) := History H T S (P → S)

def pref (i : ℕ) (x : Hist H P T S) : Hist H P T S :=
  fun j => x (idx H (min i j.val))

lemma pick (x : Hist H P T S) (i j : ℕ) (h : j ≤ i) :
    pref i x (idx H j) = x (idx H j) := by
  simp [pref,idx,min_eq_right (show min H j ≤ i from (min_le_right _ _).trans h)]

lemma pref_eq (i : ℕ) (x y : Hist H P T S) :
    pref i x = pref i y ↔ ∀ j ≤ i, x (idx H j) = y (idx H j) := by
  constructor
  · intro e j h
    exact (pick x i j h).symm.trans ((congrFun e _).trans (pick y i j h))
  · intro e
    funext j
    exact e _ (min_le_left _ _)

lemma nested (i j : ℕ) (x y : Hist H P T S) (le : i ≤ j) (e : pref j x = pref j y) :
    pref i x = pref i y := (pref_eq _ _ _).mpr fun _ h => (pref_eq _ _ _).mp e _ (h.trans le)

lemma again (i j : ℕ) (x : Hist H P T S) (h : i ≤ j) :
    pref i (pref j x) = pref i x :=
  (pref_eq _ _ _).mpr (fun _ hk => pick _ _ _ (hk.trans h))

variable [Fintype T] (g h : Aim (P → S) S)

def trouble (x : Hist H P T S) := ¬reaches g h x

def stopped (B : ℕ) (Q : Finset T) (x : Hist H P T S) :=
  ((⟨halt g h B Q x,Nat.lt_succ_of_le (halt_le g h B Q x)⟩ : Fin (H+1)),
    pref (halt g h B Q x) x)

theorem at_stop (B : ℕ) (Q : Finset T) (x y : Hist H P T S) :
    stopped g h B Q y = stopped g h B Q x ↔
      pref (halt g h B Q x) y = pref (halt g h B Q x) x := by
  let k := halt g h B Q x
  let l := halt g h B Q y
  constructor
  · intro e
    have a : l=k := congrArg (fun a => a.1.val) e
    have b : pref l y = pref k x := congrArg Prod.snd e
    rw [a] at b
    exact b
  intro a
  have tx (i) (hi : i ≤ k) : named y i = named x i ∧ obs y i = obs x i :=
    ⟨congrArg Prod.fst ((pref_eq _ _ _).mp a i hi),congrArg Prod.snd ((pref_eq _ _ _).mp a i hi)⟩
  let pred (w : Hist H P T S) (i : ℕ) := i=H ∨ g (named w i) (sites univ (obs w i)) ∨
    ¬h (named w i) (sites univ (obs w i)) ∨ ∃ t ∈ Q, t ∉ light B (obs w i)
  have eq (i) (hi : i ≤ k) : pred y i ↔ pred x i := by
    unfold pred
    rw [(tx _ hi).1,(tx _ hi).2]
  have hy : pred y l := Nat.find_spec (p:=pred y) ⟨H,Or.inl rfl⟩
  have hx : pred x k := Nat.find_spec (p:=pred x) ⟨H,Or.inl rfl⟩
  have f : l ≤ k := Nat.find_min' _ ((eq k le_rfl).mpr hx)
  have u : k ≤ l := Nat.find_min' _ ((eq l f).mp hy)
  have same : halt g h B Q y = halt g h B Q x := le_antisymm f u
  apply Prod.ext
  · exact Fin.ext same
  · change pref (halt g h B Q y) y = pref (halt g h B Q x) x
    rw [same];exact a

variable [Fintype P] [Fintype S]

/-- Operational conditions on a finite-horizon parent experiment.
cylinder is the uniform successor formula at one concrete prefix;
future expresses that its remaining success cannot exceed the value. -/
structure Plan (r : Rule A S) (v : Value (P → S) S) (p : P → S) (x : T → S) (H : ℕ) where
  F : Dist (Hist H P T S)
  L : Law T S (P → S)
  law : F.w = L.weight
  act : ℕ → Hist H P T S → A
  adapted : ∀ i u z, pref i u = pref i z → act i u = act i z
  start : ∀ u, 0 < F.w u → named u 0 = p ∧ obs u 0 = x
  path : ∀ u, 0 < F.w u → ∀ i < H,
    legal (r (act i u)) (named u i) (named u (i+1)) ∧
    legal (r (act i u)) (obs u i) (obs u (i+1))
  cylinder : ∀ u, 0 < F.w u → ∀ i < H,
    let R := r (act i u)
    ∀ p' Y, legal R (named u i) p' → Y ⊆ rolls R (obs u i) →
      F.prob (fun t => pref i t = pref i u) * Y.card =
      F.prob (fun t => pref i t = pref i u ∧ named t (i+1)=p' ∧ obs t (i+1) ∈ Y) *
        ((rolls R (named u i)).card * ((rolls R (obs u i)).card:ℝ))
  future : ∀ u, 0 < F.w u → ∀ i ≤ H,
    (∀ j < i, ¬g (named u j) (sites univ (obs u j))) →
    F.prob (fun z => pref i z=pref i u) * (1-v (named u i) (pop (obs u i))) ≤
      F.prob (fun z => pref i z=pref i u ∧ trouble g h z)


variable {g h}

theorem Plan.at_halt {r : Rule A S} {v p x} (plan : Plan g h r v p x H)
    (B : ℕ) (Q : Finset T) (u) (w : 0 < plan.F.w u) :
    let c := stopped g h B Q
    let k := halt g h B Q u
    plan.F.prob (fun z => c z = c u) * (1-v (named u k) (pop (obs u k))) ≤
      plan.F.prob (fun z => c z = c u ∧ trouble g h z) := by
  simp only [at_stop]
  apply plan.future u w _ (halt_le _ _ _ _ _)
  intro j lt hit
  exact Nat.find_min _ lt (Or.inr (Or.inl hit))

variable {U : Type}

def view (e : U ↪ T) (p : P → S) (x : T → S) : P ⊕ U → S := Sum.elim p (x ∘ e)

def observed (e : U ↪ T) (V : Finset T) (g' h' : Aim (P ⊕ U → S) S)
    (u : Hist H P T S) :=
  ∃ i ≤ H, g' (view e (named u i) (obs u i)) (sites V (obs u i)) ∧
    ∀ j < i, h' (view e (named u j) (obs u j)) (sites V (obs u j))

/-- Interface to elementary finite MDP semantics. No assertion herein relates
small successes to larger ones. The final condition permits observing any
fixed subfamily and regarding another subfamily as individually named:
simulate the complement on a private random tape. -/
structure Values (r : Rule A S) where
  val : {P : Type} → [Fintype P] → Aim (P → S) S → Aim (P → S) S → Value (P → S) S
  mono : ∀ {P : Type} [Fintype P] (g h : Aim (P → S) S),
    Down g → Down h → ∀ p, Antitone (val g h p)
  viable : ∀ {P T : Type} [Fintype P] [Fintype T] (g h : Aim (P → S) S)
    (p : P → S) (x : T → S),
    0 < val g h p (pop x) → g p (sites univ x) ∨ h p (sites univ x)
  near : ∀ {P T : Type} [Fintype P] [Fintype T] (g h : Aim (P → S) S)
    (p : P → S) (x : T → S) (ε : ℝ), 0 < ε →
    ∃ H, ∃ plan : Plan g h r (val g h) p x H,
    plan.F.prob (trouble g h) ≤ 1 - val g h p (pop x) + ε
  observe : ∀ {P T U : Type} [Fintype P] [Fintype T] [Fintype U]
    (g h : Aim (P → S) S) (p : P → S) (x : T → S)
    (H : ℕ) (plan : Plan g h r (val g h) p x H)
    (e : U ↪ T) (V : Finset T), (∀ i, e i ∉ V) →
    ∀ g' h', 1 - plan.F.prob (fun u => ¬observed e V g' h' u) ≤
      val g' h' (view e p x) (hist V x)


theorem Values.from_test {r : Rule A S} (M : Values r)
    {p : P → S} {x : T → S} {m : ℕ} (mp : 1 ≤ m)
    (test : 1 - 1/(m:ℝ) ≤ M.val g h p (pop x)) :
    ∃ H, ∃ plan : Plan g h r (M.val g h) p x H,
      plan.F.prob (trouble g h) ≤ 2/(m:ℝ) := by
  have hm : (0:ℝ)<m := by exact_mod_cast mp
  obtain ⟨n,plan,b⟩ := M.near g h p x (1/(m:ℝ)) (by positivity)
  refine ⟨n,plan,b.trans ?_⟩
  rw [show (2:ℝ)/(m:ℝ)=1/(m:ℝ)+1/(m:ℝ) by ring]
  linarith

end Levels
end Cutoff
end
#print axioms Cutoff.Levels.at_stop
#print axioms Cutoff.Levels.Plan.at_halt
