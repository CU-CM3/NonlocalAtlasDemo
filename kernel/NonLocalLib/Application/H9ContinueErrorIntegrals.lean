module

public import NonLocalLib.Application.H9ContinueErrorControl
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# H9 · Integrated error of a finite contour against a full contour

Both sides of the estimate are separate, oriented Bochner integrals.
We derive the integrability of the outer ray from its difference
with the compactly supported numerical contour.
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

variable [NormedSpace ℝ E]

def normalization : ℂ := 1 / (2*(Real.pi:ℂ)*I)

def finiteContour (t δ R θ : ℝ) (F : ℂ → E) :=
  normalization • contour δ R θ (fun z => exp ((t:ℂ)*z) • F z)

def fullContour (t δ θ : ℝ) (F : ℂ → E) :=
  normalization • ((∫ r in Ioi δ, paired t θ F r) +
    ∫ φ in Icc (-θ) θ, circular t δ F φ)

theorem finite_parts (h : onPaths F δ R θ) (t : ℝ) (hd : δ ≤ R) (hθ : 0 ≤ θ) :
    finiteContour t δ R θ F =
      normalization • ((∫ r in Ioc δ R, paired t θ F r) +
        ∫ φ in Icc (-θ) θ, circular t δ F φ) := by
  have hc := circular_cont t h.2
  have ha : IntervalIntegrable (circular t δ F) volume (-θ) 0 :=
    ContinuousOn.intervalIntegrable (hc.mono (by
      rw [uIcc_of_le (neg_nonpos.mpr hθ)]
      exact Icc_subset_Icc le_rfl hθ))
  have hb : IntervalIntegrable (circular t δ F) volume 0 θ :=
    ContinuousOn.intervalIntegrable (hc.mono (by
      rw [uIcc_of_le hθ]
      exact Icc_subset_Icc (neg_nonpos.mpr hθ) le_rfl))
  have hr (φ : ℝ) (hφ : φ = θ ∨ φ = -θ) :
      IntegrableOn (radial t φ F) (Ioc δ R) :=
    (radial_cont t (h.1 φ hφ)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have he : contour δ R θ (fun z => exp ((t:ℂ)*z) • F z) =
      ((∫ φ in (0:ℝ)..θ, circular t δ F φ) + ∫ r in δ..R, radial t θ F r) -
      ((∫ φ in (0:ℝ)..(-θ), circular t δ F φ) + ∫ r in δ..R, radial t (-θ) F r) := rfl
  rw [finiteContour,he,intervalIntegral.integral_symm (-θ) 0,
    intervalIntegral.integral_of_le hd,intervalIntegral.integral_of_le hd,
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ((neg_nonpos.mpr hθ).trans hθ),
    ← intervalIntegral.integral_add_adjacent_intervals ha hb]
  have hp : (∫ r in Ioc δ R, paired t θ F r) =
      (∫ r in Ioc δ R, radial t θ F r) - ∫ r in Ioc δ R, radial t (-θ) F r :=
    integral_sub (hr _ (.inl rfl)) (hr _ (.inr rfl))
  rw [hp]
  congr 1
  abel

theorem comparison.pair_difference (h : comparison F G k t τ R θ q C) (g : Sector τ t⁻¹ R θ) :
    finiteContour t t⁻¹ R θ F - fullContour t t⁻¹ θ G =
      normalization • (differencePart t R θ F G).value θ := by
  have hc := h.controlled g
  have hi := (hc.estimate (geometry_of_sector g)).1
  have hf := ((h.finite.paired t).integrableOn_Icc.mono_set Ioc_subset_Icc_self).integrable_indicator
    (μ := volume) measurableSet_Ioc
  have hf' := hf.integrableOn (s := Ioi (0:ℝ))
  have hg' : IntegrableOn ((Ioi t⁻¹).indicator (paired t θ G)) (Ioi (0:ℝ)) := by
    have e : (Ioi t⁻¹).indicator (paired t θ G) =
        fun r => (Ioc t⁻¹ R).indicator (paired t θ F) r - (differencePart t R θ F G).ray r := by
      funext r
      simp [differencePart]
    rw [e]
    exact hf'.sub hi
  have h₁ : Ioi (0:ℝ) ∩ Ioc t⁻¹ R = Ioc t⁻¹ R :=
    inter_eq_right.mpr (fun _ hr => g.radius.trans hr.1)
  have h₂ : Ioi (0:ℝ) ∩ Ioi t⁻¹ = Ioi t⁻¹ :=
    inter_eq_right.mpr (fun _ hr => g.radius.trans hr)
  have he : (∫ r in Ioi (0:ℝ), (differencePart t R θ F G).ray r) =
      (∫ r in Ioc t⁻¹ R, paired t θ F r) - ∫ r in Ioi t⁻¹, paired t θ G r := by
    simp only [differencePart]
    rw [integral_sub hf' hg',setIntegral_indicator measurableSet_Ioc,
      setIntegral_indicator measurableSet_Ioi,h₁,h₂]
  have ha : (∫ φ in Icc (-θ) θ, (differencePart t R θ F G).arc φ) =
      (∫ φ in Icc (-θ) θ, circular t t⁻¹ F φ) - ∫ φ in Icc (-θ) θ, circular t t⁻¹ G φ :=
    integral_sub (circular_cont t h.finite.2).integrableOn_Icc
      (circular_cont t h.full.2).integrableOn_Icc
  rw [finite_parts h.finite t g.ray (geometry_of_sector g).angle,fullContour,
    SectorPart.value,he,ha,← smul_sub]
  congr 1
  abel

def contourCost (θ q C : ℝ) :=
  ‖normalization‖ * (NonLocalLib.Kernel.SectorIntegral.factor (-Real.cos θ) θ q * (2*C))

theorem comparison.estimate (h : comparison F G k t τ R θ q C) (g : Sector τ t⁻¹ R θ) :
    ‖finiteContour t t⁻¹ R θ F - fullContour t t⁻¹ θ G‖ ≤
      contourCost θ q C * τ^k * t^(-q) := by
  rw [h.pair_difference g,norm_smul]
  refine (mul_le_mul_of_nonneg_left ((h.controlled g).bound (geometry_of_sector g))
    (norm_nonneg _)).trans_eq ?_
  unfold contourCost
  ring

#print axioms comparison.estimate

end NonLocalLib.Application.H9Continue
