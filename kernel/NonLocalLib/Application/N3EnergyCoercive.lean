module

public import NonLocalLib.Application.N3EnergySeparation
public import NonLocalLib.Application.N3EnergyCompact
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · The fixed-horizon estimate on every closed complement

Tao, Tian and Du (2017), p. 285, Proposition 2.2. We work
on the interval and use the scaled nonincreasing profile
from the Atlas. The constant may depend on the horizon and
on the choice of V. The estimate controls the full graph
norm even when the finite-energy subspace is not closed in L².
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N3.Energy
open MeasureTheory Set Filter Topology Function NonLocalLib.Kernel
open NonLocalLib.Kernel.BondScale NonLocalLib.Kernel.Neumann NonLocalLib.Kernel.Isotropic
open scoped Classical ContDiff RealInnerProductSpace

local notation "J" => Ioo (0 : ℝ) 1
local notation "μ" => volume.restrict J
local notation "X" => Lp ℝ 2 (volume : Measure ℝ)
local notation "Y" => Lp ℝ 2 μ


variable {k : ℝ → ℝ} {δ : ℝ}

/-- The intersection with the constant functions contains only 0. -/
def AvoidsConstants (V : Submodule ℝ Y) : Prop :=
  ∀ u ∈ V, (∃ a : ℝ, ∀ᵐ x ∂μ, u x = a) → u = 0

theorem fixed_estimate (p : Profile ℝ k) (mono : AntitoneOn k (Ioc 0 1))
    (hd : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Y, Member k δ u → ‖u‖ ^ 2 ≤ C * bilinear J k δ u u := by
  obtain ⟨C,hc,h⟩ := fixed_control p mono hd
  refine ⟨C,hc,fun u hu => ?_⟩
  rw [norm_identity, ← cut_form, ← integral_congr_ae
    (show (fun x => cut u x ^ 2) =ᵐ[μ] (fun x => u x ^ 2) from
      (cut_ae u).mono (fun _ hx => congrArg (fun y : ℝ => y^2) hx))]
  exact h (cut u) ((trial_cut p hd u).mpr hu)

theorem coercivity (p : Profile ℝ k) (mono : AntitoneOn k (Ioc 0 1))
    (hd : 0 < δ) (V : Submodule ℝ Y) (closed : IsClosed (V : Set Y))
    (sep : AvoidsConstants V) :
    ∃ C : ℝ, 0 < C ∧ ∀ u ∈ V, FiniteBonds k δ u →
      ‖u‖ ^ 2 + bilinear J k δ u u ≤ C * bilinear J k δ u u := by
  obtain ⟨C,hc,h⟩ := fixed_estimate p mono hd
  obtain ⟨A,ha,g⟩ := line_control V closed (constant_free V sep)
  refine ⟨A ^ 2 * C + 1, by positivity, fun u hu hi => ?_⟩
  have hm := h (centered u) (centered_member hi)
  rw [centered_form] at hm
  have he : ‖u‖ ≤ A * ‖centered u‖ := g u hu (average u)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) he 2
  rw [mul_pow] at hsq
  have hb := hsq.trans (mul_le_mul_of_nonneg_left hm (sq_nonneg _))
  rw [add_mul, one_mul, mul_assoc]
  exact add_le_add_left hb _

theorem energy_positive (p : Profile ℝ k) (mono : AntitoneOn k (Ioc 0 1))
    (hd : 0 < δ) (u : Y) (hu : Member k δ u) :
    0 ≤ bilinear J k δ u u ∧ (bilinear J k δ u u = 0 ↔ u = 0) := by
  obtain ⟨C,hc,h⟩ := fixed_estimate p mono hd
  have h₁ := h u hu
  have h₂ := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans h₁) hc
  refine ⟨h₂, fun z => ?_, fun z => ?_⟩
  · rw [z, mul_zero] at h₁
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg u])
  · rw [z, form_ae (Lp.coeFn_zero _ _ _) (Lp.coeFn_zero _ _ _)]
    simp [bilinear]

#print axioms coercivity
#print axioms energy_positive

end NonLocalLib.Application.N3.Energy
