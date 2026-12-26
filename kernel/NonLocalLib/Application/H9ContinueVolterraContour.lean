module

public import NonLocalLib.Application.H9ContinueVolterraTranslate
import all NonLocalLib.Application.H9Generating
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H9 · From sectorial inversion to Bromwich inversion
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open Complex Finset
open scoped Real

open Set Filter Topology MeasureTheory
open NonLocalLib.Kernel.SectorIntegral

variable {k m n j : ℕ} {α β ρ τ δ R θ φ r t q a C : ℝ} {z d : ℂ} {cfl : Prop}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {F G : ℂ → E}

variable {M : Submodule ℂ (E × E)} {p T y s : ℝ}

theorem Decay.pair_integrable (h : Decay F θ p C) (ht : 0 ≤ t) (hd : 0 < δ) :
    IntegrableOn (paired t θ F) (Ioi δ) := by
  obtain ⟨R,g⟩ := (long_sector hd h.angle h.limit).exists
  have hi := (integrableOn_Ioi_rpow_of_lt (neg_lt_neg h.order) hd).const_mul (2*C)
  apply hi.mono' (((sector_paths g h.diff.continuousOn).paired t).aestronglyMeasurable
    measurableSet_Ioi)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
  have hr' : 0 < r := hd.trans hr
  have hf (φ : ℝ) (hφ : φ = θ ∨ φ = -θ) : ‖F (point r φ)‖ ≤ C * r^(-p) := by
    have ha : |φ| ≤ θ := by
      rcases hφ with rfl|rfl <;> simp [abs_of_pos (Real.pi_div_two_pos.trans g.angle)]
    simpa only [point_norm hr'.le] using h.bound _ ⟨r,φ,hr',ha,rfl⟩
  have he : Real.exp (-(-Real.cos θ*t)*r) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (mul_nonneg (neg_nonneg.mpr g.cos_nonpositive) ht)) hr'.le
  have hc := h.pos
  exact (paired_bound hf).trans ((mul_le_of_le_one_right (by positivity) he).trans_eq
    (mul_assoc (2:ℝ) _ _).symm)

theorem Decay.contour_limit (h : Decay F θ p C) (ht : 0 ≤ t) (hd : 0 < δ) :
    Tendsto (fun R => finiteContour t δ R θ F) atTop (𝓝 (fullContour t δ θ F)) := by
  have hi := intervalIntegral_tendsto_integral_Ioi δ (h.pair_integrable ht hd)
    (show Tendsto (fun r : ℝ => r) atTop atTop from tendsto_id)
  unfold fullContour
  refine ((hi.add_const (∫ φ in Icc (-θ) θ, circular t δ F φ)).const_smul normalization).congr' ?_
  filter_upwards [long_sector hd h.angle h.limit] with R g
  have hf : onPaths F δ R θ := by
    refine ⟨fun φ hφ => ?_,(sector_paths g h.diff.continuousOn).2⟩
    have hc : Continuous (fun r => point r φ) := by unfold point; fun_prop
    have ha : |φ| ≤ θ := by
      rcases hφ with rfl|rfl <;> simp [abs_of_pos (Real.pi_div_two_pos.trans g.angle)]
    exact h.diff.continuousOn.comp hc.continuousOn fun r hr => ⟨r,φ,hd.trans_le hr.1,ha,rfl⟩
  rw [finite_parts hf t g.ray (Real.pi_div_two_pos.trans g.angle).le,
    intervalIntegral.integral_of_le g.ray]

variable [CompleteSpace E]

theorem Decay.deform_finite (h : Decay F θ p C) (g : Sector τ δ R θ) (t : ℝ) :
    finiteContour t δ R θ F =
      normalization • (finiteVertical δ (R*Real.sin θ) (exponential t F) +
        crossbar δ (R*Real.cos θ) (R*Real.sin θ) (exponential t F) -
        crossbar δ (R*Real.cos (-θ)) (R*Real.sin (-θ)) (exponential t F)) := by
  have hp : patch δ R θ ⊆ sectorPoints θ := by
    simpa only [one_mul] using g.patch_sector (s := 1) (.inl rfl)
  have hn : patch δ R (-θ) ⊆ sectorPoints θ := by
    simpa only [neg_one_mul] using g.patch_sector (s := -1) (.inr rfl)
  change normalization • contour δ R θ (exponential t F) = _
  rw [contour,branch_vertical ((h.exp_diff t).mono hp),branch_vertical ((h.exp_diff t).mono hn)]
  congr 1
  have hi := h.vertical_integrable g.radius t
  have hv : finiteVertical δ (R*Real.sin θ) (exponential t F) =
    vertical δ (R*Real.sin θ) (exponential t F) -
      vertical δ (R*Real.sin (-θ)) (exponential t F) := by
    rw [finiteVertical,vertical,vertical,Real.sin_neg,mul_neg,sub_eq_add_neg,
      ← intervalIntegral.integral_symm,add_comm,
      intervalIntegral.integral_add_adjacent_intervals hi.intervalIntegrable hi.intervalIntegrable]
  rw [hv]
  abel

theorem Decay.full_eq_bromwich (h : Decay F θ p C) (ht : 0 ≤ t)
    (hd : 0 < δ) (ha : 0 < a) : fullContour t δ θ F = bromwich a t F := by
  rw [h.translate hd ha t]
  have hs := Real.sin_pos_of_pos_of_lt_pi (Real.pi_div_two_pos.trans h.angle) h.limit
  have hv := (h.vertical_limit hd t).comp (tendsto_id.atTop_mul_const hs)
  have he := (((hv.add (h.ray_horizontal ht hd (.inl rfl))).sub
    (h.ray_horizontal ht hd (.inr rfl))).const_smul normalization)
  simp only [Function.comp_def,id,one_mul,neg_one_mul,add_zero,sub_zero] at he
  refine tendsto_nhds_unique (h.contour_limit ht hd) (he.congr' ?_)
  filter_upwards [long_sector hd h.angle h.limit] with R g
  exact (h.deform_finite g t).symm

#print axioms Decay.full_eq_bromwich

end NonLocalLib.Application.H9Continue
