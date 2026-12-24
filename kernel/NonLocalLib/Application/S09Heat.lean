module

public import NonLocalLib.Application.S08LocalLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# S09 · Semidiscrete heat equation with corrected Neumann rows

We use the difference in (3.6), as in the derivation of the model.
This proof treats the heat subproblem only. The time defect is derived
from the variation of the local time derivative over the step. The
spatial estimate uses independent row moments and a fourth-order jet.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.S09.Heat
open NonLocalLib.Kernel.Boundary NonLocalLib.Application.S08.Moments MeasureTheory Set

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [CompactSpace X]
  {x : X} {κ : X → Measure X} {Ω : Set X} {Z : X → Frame X}
  {q φ : X → ℝ} {δ B K D A τ α H : ℝ}

def envelope (δ B A α τ H : ℝ) := factor A B * δ^2 + (2*H/α)*τ

lemma envelope_pos (ha : 0 ≤ A) (hb : 0 ≤ B) (hd : 0 < α)
    (ht : 0 < τ) (hh : 0 ≤ H) : 0 ≤ envelope δ B A α τ H := by
  have hf := factor_nonneg ha hb
  unfold envelope
  positivity

/-- One time slab of the local heat equation at a fixed spatial point. -/
def Slab (τ H α f lap a b : ℝ) :=
  ∃ V W : ℝ → ℝ, V 0 = a ∧ V τ = b ∧ W τ - α*lap = f ∧
    (∀ r ∈ Icc 0 τ, HasDerivWithinAt V (W r) (Icc 0 τ) r) ∧
    ∀ r ∈ Icc 0 τ, |W r - W τ| ≤ H*τ

lemma time_defect {f lap a b : ℝ} (ht : 0 < τ) (h : Slab τ H α f lap a b) :
    |b - a - τ*(f + α*lap)| ≤ H*τ*τ := by
  obtain ⟨V,W,rfl,rfl,rfl,der,osc⟩ := h
  rw [sub_add_cancel]
  simpa only [sub_zero] using segment ht.le der osc

theorem one_step (h : Geometry κ Ω Z q φ δ B K D) (ha : 0 ≤ A)
    (ht : 0 < τ) (hd : 0 < α) (hh : 0 ≤ H)
    {u v u₀ v₀ f lap : X → ℝ} (hu : Admissible κ Ω u) (hv : Admissible κ Ω v)
    (ce : Continuous (u-v)) (boundary : ∀ x ∉ Ω, u x = v x)
    (update : ∀ x ∈ Ω, q x * (u x - u₀ x) + (τ*α) * jump κ u x = τ*q x*f x)
    (smooth : ∀ x ∈ Ω, LocalJet (κ x) (Z x) v x (lap x) δ A)
    (heat : ∀ x ∈ Ω, Slab τ H α (f x) (lap x) (v₀ x) (v x))
    (old : ∀ x ∈ Ω, |u₀ x - v₀ x| ≤ envelope δ B A α τ H * (D - φ x)) (x : X) :
    |u x - v x| ≤ envelope δ B A α τ H * (D - φ x) := by
  have he : 0 ≤ envelope δ B A α τ H := envelope_pos ha h.constant hd ht hh
  have hτ := mul_pos ht hd
  have hq : ∀ y ∈ Ω, 0 ≤ q y := fun y hy => le_trans (by norm_num) (h.rows y hy).bounds.1
  change |(u-v) x| ≤ _
  apply barrier_step (old := u₀-v₀) hτ hq h.continuous ce h.admissible (admissible_sub hu hv)
    (fun y => (h.bounded y).2) h.strict old _ _ x
  · intro y hy
    rw [Pi.sub_apply, boundary y hy, sub_self, abs_zero]
    exact mul_nonneg he (sub_nonneg.mpr (h.bounded y).2)
  intro y hy
  let R := v y - v₀ y - τ*(f y + α*lap y)
  let S := jump κ v y + q y * lap y
  have et : |R| ≤ H*τ*τ := time_defect ht (heat _ hy)
  have es : |S| ≤ factor A B * weight (Z y) δ := consistency (h.rows _ hy) ha (hv y hy) (smooth y hy)
  have eq : q y * ((u - v) y - (u₀ - v₀) y) + τ*α*jump κ (u-v) y =
      -(q y * R + τ*α*S) := by
    rw [difference_row hu hv hy, Pi.sub_apply, Pi.sub_apply]
    unfold R S
    linarith [update y hy]
  rw [eq, abs_neg]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul (τ*α), abs_of_nonneg (hq _ hy), abs_of_nonneg hτ.le]
  apply le_trans (add_le_add (mul_le_mul (h.rows y hy).bounds.2 et (abs_nonneg _) (by norm_num))
    (mul_le_mul_of_nonneg_left es hτ.le))
  apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h.control hy) he) hτ.le)
  have extra : 0 ≤ 2 * H * τ * τ * (Z y).F :=
    mul_nonneg (by positivity) (h.rows y hy).sign
  unfold envelope weight
  have e : τ*α*(2*H/α*τ) = 2*H*τ*τ := by field_simp
  have e' := congrArg (fun r => r * (1 + (Z y).F)) e
  linarith

-- claim: S09-result-1@2
/-- Theorem 1, (3.12), in the repaired class. Compare the corrected
backward Euler equation with the local heat flow on every time slab,
including the initial data and the compatible Dirichlet continuation.
The bound is uniform over the number of steps. -/
theorem heat_limit (h : Geometry κ Ω Z q φ δ B K D) (ha : 0 ≤ A)
    (ht : 0 < τ) (hd : 0 < α) (hh : 0 ≤ H)
    {U V f lap : ℕ → X → ℝ} {M : ℕ}
    (hu : ∀ i < M, Admissible κ Ω (U (i+1))) (hv : ∀ i < M, Admissible κ Ω (V (i+1)))
    (ce : ∀ i < M, Continuous (U (i+1)-V (i+1))) (init : ∀ x, U 0 x = V 0 x)
    (boundary : ∀ i < M, ∀ x ∉ Ω, U (i+1) x = V (i+1) x)
    (update : ∀ i < M, ∀ x ∈ Ω, q x * (U (i+1) x - U i x) +
      (τ*α) * jump κ (U (i+1)) x = τ*q x*f (i+1) x)
    (smooth : ∀ i < M, ∀ x ∈ Ω, LocalJet (κ x) (Z x) (V (i+1)) x (lap (i+1) x) δ A)
    (heat : ∀ i < M, ∀ x ∈ Ω,
      Slab τ H α (f (i+1) x) (lap (i+1) x) (V i x) (V (i+1) x)) (x : X) :
    |U M x - V M x| ≤ (factor A B * δ^2 + 2*H/α*τ) * D := by
  have he : 0 ≤ envelope δ B A α τ H := envelope_pos ha h.constant hd ht hh
  have e : ∀ m ≤ M, ∀ y, |U m y - V m y| ≤ envelope δ B A α τ H * (D - φ y) := by
    intro m hm
    induction m with
    | zero =>
      intro y
      rw [init, sub_self, abs_zero]
      exact mul_nonneg he (sub_nonneg.mpr (h.bounded _).2)
    | succ i ih =>
      have hi : i < M := hm
      exact one_step h ha ht hd hh (hu _ hi) (hv _ hi) (ce _ hi) (boundary _ hi)
        (update _ hi) (smooth _ hi) (heat _ hi) (fun y _ => ih hi.le y)
  exact (e M le_rfl x).trans (mul_le_mul_of_nonneg_left (sub_le_self _ (h.bounded x).1) he)

#print axioms heat_limit
end NonLocalLib.Application.S09.Heat
