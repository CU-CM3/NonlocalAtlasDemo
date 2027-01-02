module

public import NonLocalLib.Application.P2BodyLinear
public import NonLocalLib.Kernel.IntegralRateCriterion
public import NonLocalLib.Kernel.TimePairResultant
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# P2 · From the instantaneous identity to an impulse and an exact rate

The spatial force integral is required at every instant, including
the one at which the derivative is tested. The extra hypotheses on
the cylinder are used only to pass from accelerations to velocities.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P2.Body

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel.EdgeKernel NonLocalLib.Kernel.Interaction Function

open NonLocalLib.Kernel.SliceIntegral

variable {μ : Measure Vec3} {T t δ : ℝ} {ρ : Vec3 → ℝ}
    {v a b : ℝ → Vec3 → Vec3} {f : ℝ → Vec3 → Vec3 → Vec3}

def times (T : ℝ) : Measure ℝ := volume.restrict (Ioc 0 T)

instance finiteTimes (T : ℝ) : IsFiniteMeasure (times T) := by
  unfold times
  infer_instance

def weighted (ρ : Vec3 → ℝ) (v : ℝ → Vec3 → Vec3) (s : ℝ) (x : Vec3) :=
  ρ x • v s x

def resultant (μ : Measure Vec3) (b : ℝ → Vec3 → Vec3) (s : ℝ) :=
  ∫ x, b s x ∂μ

structure ForceHistory (μ : Measure Vec3) (T δ : ℝ) (ρ : Vec3 → ℝ)
    (v a b : ℝ → Vec3 → Vec3) (f : ℝ → Vec3 → Vec3 → Vec3) : Prop where
  initial : Integrable (weighted ρ v 0) μ
  paths : ∀ᵐ x ∂μ, ∀ s ∈ Icc 0 T, HasDerivAt (fun r => v r x) (a s x) s
  equation : ∀ s ∈ Icc 0 T, Motion μ (fun x => ball x δ) (localize δ (f s)) ρ (a s) (b s)
  incident_int : ∀ s ∈ Icc 0 T, IntegrableOn (uncurry (f s)) (incident δ) (μ.prod μ)
  load_int : ∀ s ∈ Icc 0 T, Integrable (b s) μ
  acceleration : AEStronglyMeasurable (uncurry (weighted ρ a)) ((times T).prod μ)
  forces : Integrable (fun p : ℝ × Vec3 × Vec3 => localize δ (f p.1) p.2.1 p.2.2)
    ((times T).prod (μ.prod μ))
  loads : Integrable (uncurry b) ((times T).prod μ)

variable [IsFiniteMeasure μ] (h : ForceHistory μ T δ ρ v a b f)

include h

theorem acceleration_int : Integrable (uncurry (weighted ρ a)) ((times T).prod μ) := by
  have hi := pair_resultant (F := fun s => localize δ (f s)) h.forces
  refine integrable_slices_congr (hi.add h.loads) h.acceleration ?_
  filter_upwards [show ∀ᵐ s ∂times T, s ∈ Ioc 0 T from ae_restrict_mem measurableSet_Ioc]
    with s hs
  filter_upwards [(h.equation s (Ioc_subset_Icc_self hs)).ambient
    (symmetry _) (supported _ _)] with x hx
  exact hx.symm

theorem force_equality (ht : t ∈ Icc 0 T) :
    resultant μ (weighted ρ a) t = resultant μ b t :=
  linearMomentum (h.equation t ht) (symmetry δ) (supported δ _)
    (diff_integrable (local_integrable (h.incident_int t ht))) (h.load_int t ht)

theorem impulse (ht : t ∈ Icc 0 T) :
    Integrable (weighted ρ v t) μ ∧
    resultant μ (weighted ρ v) t = resultant μ (weighted ρ v) 0 +
      ∫ s in (0:ℝ)..t, resultant μ b s := by
  have hd : ∀ᵐ x ∂μ, ∀ s ∈ Icc 0 T, HasDerivAt (fun r => weighted ρ v r x)
      (weighted ρ a s x) s := by
    filter_upwards [h.paths] with x hx
    exact fun s hs => (hx s hs).const_smul (ρ x)
  obtain ⟨hi,he⟩ := primitive ht h.initial (acceleration_int h) hd
  refine ⟨hi,he.trans (congrArg (_ + ·) (intervalIntegral.integral_congr ?_))⟩
  intro s hs
  rw [uIcc_of_le ht.1] at hs
  exact force_equality (t := s) h (Icc_subset_Icc_right ht.2 hs)

theorem rate_test (ht : t ∈ Icc 0 T) :
    (HasDerivWithinAt (resultant μ (weighted ρ v)) (resultant μ b t) (Icc 0 T) t ↔
      Tendsto (Average (resultant μ b) t) (𝓝[Icc 0 T \ {t}] t) (𝓝 (resultant μ b t))) ∧
    (ContinuousWithinAt (resultant μ b) (Icc 0 T) t →
      HasDerivWithinAt (resultant μ (weighted ρ v)) (resultant μ b t) (Icc 0 T) t) ∧
    (t ∈ Ioo 0 T → ContinuousAt (resultant μ b) t →
      HasDerivAt (resultant μ (weighted ρ v)) (resultant μ b t) t) :=
  criterion ht ((intervalIntegrable_iff_integrableOn_Ioc_of_le (ht.1.trans ht.2)).mpr
    h.loads.integral_prod_left) (fun _ hr => (impulse h hr).2)

end NonLocalLib.Application.P2.Body
