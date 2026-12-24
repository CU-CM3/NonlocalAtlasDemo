module

public import NonLocalLib.Application.G7Moments
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G7Radial

open MeasureTheory Set Metric NonLocalLib.Application.G7Moments
open scoped ENNReal RealInnerProductSpace

variable {d : ℕ} {Φ : ℝ → ℝ} {B : ℝ}


structure Radial (Φ : ℝ → ℝ) (B : ℝ) : Prop where
  pos : 0 < B
  meas : Measurable Φ
  bound : ∀ r, 0 ≤ r → Φ r ∈ Icc 0 B
  cutoff : ∀ r, 2 ≤ r → Φ r = 0

def κ (d : ℕ) (Φ : ℝ → ℝ) : Measure (Vec d) :=
  (volume.restrict (ball 0 2)).withDensity (fun z => ENNReal.ofReal (Φ ‖z‖))

def mass (d : ℕ) (Φ : ℝ → ℝ) := ∫ z in ball (0:Vec d) 2, Φ ‖z‖

def moment (Φ : ℝ → ℝ) (o : Fin d) :=
  (1/2:ℝ) * ∫ z in ball (0:Vec d) 2, Φ ‖z‖ * (z o)^2

theorem finite (R : Radial Φ B) (d : ℕ) : IsFiniteMeasure (κ d Φ) := by
  constructor
  rw [κ,withDensity_apply _ MeasurableSet.univ]
  simp only [Measure.restrict_univ]
  apply lt_of_le_of_lt (lintegral_mono (g := fun _ => ENNReal.ofReal B)
    (fun z => ENNReal.ofReal_le_ofReal (R.bound _ (norm_nonneg z)).2))
  rw [lintegral_const,Measure.restrict_apply_univ]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top

theorem integral_kernel (R : Radial Φ B) (q : Vec d → ℝ) :
    (∫ z, q z ∂κ d Φ) = ∫ z in ball (0:Vec d) 2, Φ ‖z‖ * q z := by
  have hm : Measurable (fun z : Vec d => ENNReal.ofReal (Φ ‖z‖)) :=
    (R.meas.comp measurable_norm).ennreal_ofReal
  rw [κ,integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ (fun z => ENNReal.ofReal_lt_top)) q]
  apply integral_congr_ae
  filter_upwards with z
  rw [ENNReal.toReal_ofReal (R.bound _ (norm_nonneg z)).1,smul_eq_mul]

theorem support (Φ : ℝ → ℝ) (d : ℕ) : ∀ᵐ z ∂κ d Φ, z ∈ ball 0 2 :=
  by
    rw [ae_iff]
    apply withDensity_absolutelyContinuous
    exact ae_iff.mp (ae_restrict_mem measurableSet_ball)

theorem invariant (R : Radial Φ B) (e : Vec d ≃ₗᵢ[ℝ] Vec d) (q : Vec d → ℝ) :
    (∫ z, q (e z) ∂κ d Φ) = ∫ z, q z ∂κ d Φ := by
  rw [integral_kernel R,integral_kernel R,← integral_indicator measurableSet_ball,
    ← integral_indicator measurableSet_ball]
  let f := (ball (0:Vec d) 2).indicator (fun z => Φ ‖z‖ * q z)
  refine Eq.trans ?_ (e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding f)
  refine integral_congr_ae (ae_of_all _ (fun z => ?_))
  simp [f,indicator,mem_ball]

theorem odd (R : Radial Φ B) (i : Fin d) : (∫ z, z i ∂κ d Φ) = 0 := by
  have h := invariant R (LinearIsometryEquiv.neg ℝ (E := Vec d)) (fun z => z i)
  change (∫ z, -z i ∂κ d Φ) = _ at h
  rw [integral_neg] at h
  linarith

theorem mixed (R : Radial Φ B) {i j : Fin d} (h : i ≠ j) :
    (∫ z, z i*z j ∂κ d Φ) = 0 := by
  let u : Vec d := EuclideanSpace.single i 1
  let e := (Submodule.span ℝ ({u} : Set (Vec d))).reflection
  have hu : ‖u‖ = 1 := by simp [u,EuclideanSpace.single]
  have hi (z : Vec d) : e z i = z i := by
    unfold e
    rw [Submodule.reflection_singleton_apply,hu]
    simp [u,EuclideanSpace.inner_single_left,EuclideanSpace.single]
    ring
  have hj (z : Vec d) : e z j = -z j := by
    unfold e
    rw [Submodule.reflection_singleton_apply,hu]
    simp [u,EuclideanSpace.single,h.symm]
  have hv := invariant R e (fun z => z i * z j)
  simp only [hi,hj,mul_neg,integral_neg] at hv
  linarith

theorem diagonal (R : Radial Φ B) (o i : Fin d) :
    (∫ z, z i*z i ∂κ d Φ) = 2*moment Φ o := by
  let e := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i o)
  have hi (z : Vec d) : e z i = z o := by
    simp [e,LinearIsometryEquiv.piLpCongrLeft_apply,Equiv.piCongrLeft']
  rw [← invariant R e (fun z => z i*z i)]
  simp_rw [hi,← sq]
  rw [integral_kernel R,moment]
  ring

def profile (R : Radial Φ B) (o : Fin d) : Profile d where
  κ := κ d Φ
  finite := finite R d
  C := moment Φ o
  support := by
    filter_upwards [support Φ d] with z hz
    intro i
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le z i).trans (by simpa using (mem_ball.mp hz).le)
  odd := odd R
  second := by
    intro i j
    split
    · rename_i e; subst j; exact diagonal R o i
    rename_i e; exact mixed R e

theorem mass_eq (R : Radial Φ B) (o : Fin d) :
    (profile R o).mass = mass d Φ := by
  have h := integral_kernel R (fun _ : Vec d => (1:ℝ))
  simpa [Profile.mass,profile,mass] using h

#print axioms profile

end NonLocalLib.Application.G7Radial
