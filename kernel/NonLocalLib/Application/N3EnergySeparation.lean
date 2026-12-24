module

public import NonLocalLib.Application.N3EnergyBonds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · Closed subspaces avoiding the constants

Tao, Tian and Du (2017), p. 285, Proposition 2.2. A closed
subspace of L² disjoint from the constant line has a positive
separation from the constant function 1. This transfers the
mean-zero estimate to every such subspace. Closedness is
only imposed on the ambient L² subspace V.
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


/-- Distance to a line controls the full norm on a closed
subspace disjoint from that line. -/
theorem line_control {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V : Submodule ℝ E) (hV : IsClosed (V : Set E)) {e : E} (he : e ∉ V) :
    ∃ A : ℝ, 0 < A ∧ ∀ u ∈ V, ∀ a : ℝ, ‖u‖ ≤ A * ‖u - a • e‖ := by
  obtain ⟨r,hr,ball⟩ := Metric.mem_nhds_iff.mp
    (hV.isOpen_compl.mem_nhds (show e ∈ (V : Set E)ᶜ from he))
  refine ⟨1 + ‖e‖ / r, by positivity, fun u hu a => ?_⟩
  have b : |a| * r ≤ ‖u - a • e‖ := by
    by_cases ha : a = 0
    · simp [ha]
    have hv : a⁻¹ • u ∈ V := V.smul_mem _ hu
    have hr' : r ≤ ‖a⁻¹ • u - e‖ := by
      rw [← dist_eq_norm]
      exact not_lt.mp (fun h => ball (Metric.mem_ball.mpr h) hv)
    have e' : a⁻¹ • u - e = a⁻¹ • (u-a • e) := by
      rw [smul_sub, inv_smul_smul₀ ha]
    rw [e', norm_smul, Real.norm_eq_abs, abs_inv] at hr'
    exact (le_inv_mul_iff₀ (abs_pos.mpr ha)).mp hr'
  have bound := mul_le_mul_of_nonneg_right ((le_div_iff₀ hr).mpr b) (norm_nonneg e)
  calc
    ‖u‖ ≤ ‖u - a • e‖ + ‖a • e‖ := norm_le_norm_sub_add _ _
    _ ≤ ‖u - a • e‖ + ‖u - a • e‖ / r * ‖e‖ := by
      rw [norm_smul, Real.norm_eq_abs]; exact add_le_add_right bound _
    _ = _ := by ring

def oneBar : Y := (show MemLp (fun _ : ℝ => (1:ℝ)) 2 μ from memLp_const _).toLp _

theorem oneBar_ae : ⇑oneBar =ᵐ[μ] (fun _ => (1:ℝ)) :=
  (show MemLp (fun _ : ℝ => (1:ℝ)) 2 μ from memLp_const _).coeFn_toLp

theorem oneBar_integral : (∫ x in J, oneBar x) = 1 := by
  rw [integral_congr_ae oneBar_ae]
  simp [Real.volume_real_Ioo]

theorem constant_free (V : Submodule ℝ Y)
    (h : ∀ u ∈ V, (∃ a : ℝ, ∀ᵐ x ∂μ, u x = a) → u = 0) : oneBar ∉ V := by
  intro he
  have h0 := h oneBar he ⟨1,oneBar_ae⟩
  have hz := oneBar_integral
  rw [h0, integral_eq_zero_of_ae (Lp.coeFn_zero _ _ _)] at hz
  exact zero_ne_one hz

def average (u : Y) := ∫ x in J, u x

def centered (u : Y) := u - average u • oneBar

theorem centered_ae (u : Y) : ⇑(centered u) =ᵐ[μ] fun x => u x - average u := by
  filter_upwards [Lp.coeFn_sub u (average u • oneBar),
    Lp.coeFn_smul (average u) oneBar, oneBar_ae] with x h₁ h₂ h₃
  rw [centered,h₁,Pi.sub_apply,h₂,Pi.smul_apply,h₃,smul_eq_mul,mul_one]

theorem centered_zero (u : Y) : (∫ x in J, centered u x) = 0 := by
  rw [integral_congr_ae (centered_ae u), integral_sub
    ((Lp.memLp u).integrable (by norm_num)) (integrable_const _)]
  simp [Real.volume_real_Ioo, average]

theorem centered_form (u : Y) (k : ℝ → ℝ) (δ : ℝ) :
    bilinear J k δ (centered u) (centered u) = bilinear J k δ u u := by
  rw [form_ae (centered_ae u) (centered_ae u)]
  simp only [bilinear, sub_sub_sub_cancel_right]

theorem centered_member {u : Y} {k : ℝ → ℝ} {δ : ℝ}
    (h : FiniteBonds k δ u) : Member k δ (centered u) := by
  refine ⟨(bonds_congr (centered_ae u)).mpr ?_,centered_zero u⟩
  unfold FiniteBonds integrand at *
  simpa only [sub_sub_sub_cancel_right] using h

#print axioms line_control
#print axioms centered_member

end NonLocalLib.Application.N3.Energy
