module

public import NonLocalLib.Kernel.GraphGame
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Dirichlet solvability by monotone relaxation

Add a positive diagonal so that one relaxed step preserves order. Apply
the complete-lattice fixed point theorem in the label range. No strict
contraction, limiting iteration, or untied extremizer is needed.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.GraphGame.Rule
open Finset

variable {V : Type*} [Fintype V] [Nonempty V] (r : Rule V)

def factor (x : V) := 1 + r.a x * ∑ y, r.w x y + 2 * r.b x * hi (r.w x)

theorem factor_pos (x : V) : 0 < r.factor x := by
  have hs := sum_nonneg (s := univ) (fun y _ => r.nonneg x y)
  have hm := (r.nonneg x x).trans (le_hi (r.w x) x)
  unfold factor
  exact add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (r.pos x).le hs))
    (mul_nonneg (mul_nonneg (by norm_num) (r.coefficient x)) hm)

def relax (u : V → ℝ) (x : V) := u x + r.op u x / r.factor x

@[simp] theorem relax_const (c : ℝ) (x : V) : r.relax (fun _ => c) x = c := by
  simp [relax]

theorem relax_mono : Monotone r.relax := by
  intro u v h x
  let d := v x - u x
  have hd : 0 ≤ d := sub_nonneg.mpr (h x)
  have hi' (y : V) : r.inc u x y ≤ r.inc v x y + r.w x y * d := by
    rw [inc, inc, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (r.nonneg x y)
    dsimp [d]
    linarith only [h y]
  have hs := sum_le_sum (s := univ) (fun y _ => hi' y)
  rw [sum_add_distrib, ← sum_mul] at hs
  have he := extreme (f := r.inc u x) (g := r.inc v x) (c := hi (r.w x) * d)
    (fun y => (hi' y).trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (le_hi (r.w x) y) hd) _))
  have hle : r.op u x - r.op v x ≤ d * r.factor x := by
    unfold op factor
    linarith only [hd, mul_le_mul_of_nonneg_left hs (r.pos x).le,
      mul_le_mul_of_nonneg_left he (r.coefficient x)]
  have hdiv := (div_le_iff₀ (r.factor_pos x)).mpr hle
  rw [sub_div] at hdiv
  unfold relax
  dsimp [d] at hdiv
  linarith only [hdiv]

def Solves (O : Set V) (g u : V → ℝ) : Prop :=
  (∀ x ∈ O, u x = g x) ∧ ∀ x ∉ O, r.op u x = 0

theorem unique {O : Set V} (con : r.Reaches O) {g u v : V → ℝ}
    (hu : r.Solves O g u) (hv : r.Solves O g v) : u = v := by
  apply le_antisymm
  · exact r.compare con (fun x hx => le_of_eq ((hv.2 x hx).trans (hu.2 x hx).symm))
      (fun x hx => le_of_eq ((hu.1 x hx).trans (hv.1 x hx).symm))
  · exact r.compare con (fun x hx => le_of_eq ((hu.2 x hx).trans (hv.2 x hx).symm))
      (fun x hx => le_of_eq ((hv.1 x hx).trans (hu.1 x hx).symm))

theorem exists_in_range {O : Set V} {g : V → ℝ} {l h : ℝ} (hlh : l ≤ h)
    (hg : ∀ x ∈ O, g x ∈ Set.Icc l h) :
    ∃ u, r.Solves O g u ∧ ∀ x, u x ∈ Set.Icc l h := by
  classical
  let _ : Fact (l ≤ h) := ⟨hlh⟩
  let read := fun (u : V → Set.Icc l h) (x : V) => (u x).val
  have hr (u : V → Set.Icc l h) (x : V) : r.relax (read u) x ∈ Set.Icc l h := by
    have low : (fun _ => l) ≤ read u := fun y => (u y).property.1
    have up : read u ≤ (fun _ => h) := fun y => (u y).property.2
    exact ⟨by simpa using r.relax_mono low x, by simpa using r.relax_mono up x⟩
  let T : (V → Set.Icc l h) →o (V → Set.Icc l h) :=
    { toFun := fun u x => if hx : x ∈ O then ⟨g x, hg x hx⟩ else ⟨_, hr u x⟩
      monotone' := by
        intro u v huv x
        dsimp only
        by_cases h : x ∈ O
        · rw [dite_eq_left h, dite_eq_left h]
        · rw [dite_eq_right h, dite_eq_right h]
          exact r.relax_mono (show read u ≤ read v from fun y => huv y) x }
  let U := OrderHom.lfp (α := V → Set.Icc l h) T
  have fixed (x : V) :
      (if hx : x ∈ O then (⟨g x, hg x hx⟩ : Set.Icc l h) else ⟨_, hr U x⟩).val = read U x :=
    congrArg Subtype.val (congrFun T.map_lfp x)
  refine ⟨read U, ⟨?_, ?_⟩, fun x => (U x).property⟩
  · intro x hx
    have h := fixed x
    simpa only [dite_eq_left hx] using h.symm
  · intro x hx
    have h : r.relax (read U) x = read U x := by
      simpa only [dite_eq_right hx] using fixed x
    rw [relax, add_eq_left] at h
    exact (div_eq_zero_iff.mp h).resolve_right (r.factor_pos x).ne'

end NonLocalLib.Kernel.GraphGame.Rule
