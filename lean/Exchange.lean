import Contact

noncomputable section
open scoped Classical
open Finset
namespace Cutoff

variable {T S P : Type} {H : ℕ}

/-- H moves; keep named positions and anonymous positions separately. -/
abbrev History (H : ℕ) (T S P : Type) := Fin (H+1) → P × (T → S)
def idx (H i : ℕ) : Fin (H+1) := ⟨min H i, by omega⟩

def obs (x : History H T S P) : Trace T S := fun i => (x (idx H i)).2
def named (x : History H T S P) (i : ℕ) := (x (idx H i)).1

lemma obs_val (x : History H T S P) (i : Fin (H+1)) : obs x i.val = (x i).2 := by
  have hi : idx H i.val = i := Fin.ext (min_eq_right (by omega))
  rw [obs,hi]

def shift (t u : T) (x : History H T S P) : History H T S P :=
  fun i => ((x i).1, switchAt (obs x) t u i.val)

lemma shift_obs (t u : T) (x : History H T S P) :
    obs (shift t u x) = switchAt (obs x) t u := by
  funext i
  change switchAt (obs x) t u (min H i) = _
  have hi : obs x (min H i) = obs x i := by simp [obs,idx]
  have se : Seen (obs x) t u (min H i) ↔ Seen (obs x) t u i := by
    constructor
    · rintro ⟨j,hj,w⟩; exact ⟨j,by omega,w⟩
    · rintro ⟨j,hj,w⟩
      refine ⟨min H j,by omega,?_⟩
      simpa [obs,idx] using w
  simp only [switchAt,perm,se,hi]

lemma shift_invol (t u : T) (x : History H T S P) :
    shift t u (shift t u x) = x := by
  funext i
  apply Prod.ext
  · rfl
  · change switchAt (obs (shift t u x)) t u i.val = _
    rw [shift_obs,swap_twice,obs_val]

def relabel (t u : T) : History H T S P ≃ History H T S P :=
  ⟨shift t u, shift t u, shift_invol t u, shift_invol t u⟩

lemma before_meeting (p : Trace T S) (t u : T) (i : ℕ)
    (h : ∀ j < i, p j t ≠ p j u) : switchAt p t u i = p i := by
  by_cases hi : Seen p t u i
  · obtain ⟨j,hj,w⟩ := hi
    have e : j=i := by
      by_contra a;exact h j (by omega) w
    subst j
    funext v
    have z : Seen p t u i := ⟨i,le_rfl,w⟩
    by_cases k : v=t
    · rw [k,(switched _ _ _ _ z).1,w]
    by_cases l : v=u
    · rw [l,(switched _ _ _ _ z).2,w]
    simp only [switchAt,perm,z,if_true,Function.comp_apply,Equiv.swap_apply_of_ne_of_ne k l]
  · exact unswitched p t u i hi

/-- Both ends of the next transition use the same permutation. -/
lemma same_pair (p : Trace T S) (t u : T) (i : ℕ) :
    switchAt p t u (i+1) = p (i+1) ∘ perm p t u i := by
  by_cases se : Seen p t u i
  · have se' : Seen p t u (i+1) := by
      obtain ⟨j,hj,w⟩ := se; exact ⟨j,by omega,w⟩
    simp only [switchAt,perm,se,se',if_true]
  · rw [before_meeting p t u _ (fun j hj w => se ⟨j,by omega,w⟩)]
    simp [perm,se]

variable [Fintype T]

/-- The policy may use time, named positions and the anonymous histogram.
The named-step factor may include arbitrary interactions of named labels.
Every anonymous transition uses the same state-dependent kernel. -/
structure Law (T S P : Type) where
  prior : P → (T → S) → ℝ
  main : ℕ → P → (S → ℕ) → P → ℝ
  anon : ℕ → P → (S → ℕ) → S → S → ℝ

def Law.step (L : Law T S P) (x : History H T S P) (i : ℕ) : ℝ :=
  L.main i (named x i) (pop (obs x i)) (named x (i+1)) *
    ∏ v, L.anon i (named x i) (pop (obs x i)) (obs x i v) (obs x (i+1) v)

def Law.weight (L : Law T S P) (x : History H T S P) : ℝ :=
  L.prior (named x 0) (obs x 0) * ∏ i : Fin H, L.step x i.val

theorem Law.invariant (L : Law T S P) (x : History H T S P) (t u : T) :
    L.weight (shift t u x) = L.weight x := by
  have n : named (shift t u x) = named x := rfl
  unfold Law.weight
  rw [n,shift_obs,before_meeting _ _ _ 0 (by simp)]
  congr 1
  apply prod_congr rfl
  intro i _
  unfold Law.step
  rw [n,shift_obs,switch_pop,same_pair]
  congr 1
  exact Equiv.prod_comp (perm (obs x) t u i.val) (fun v =>
    L.anon i (named x i) (pop (obs x i)) (obs x i v) (obs x (i.val+1) v))

end Cutoff
end
#print axioms Cutoff.shift_invol
#print axioms Cutoff.same_pair
#print axioms Cutoff.Law.invariant
