module

public import NonLocalLib.Application.E6CylinderDerivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The time derivative of the physical trace
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace ContDiff Gradient

open E5Harmonic E6Continue.Column

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {Ω : Set E} {σ : ℝ}

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {u v : Space E → ℝ}
local notation "ν₀" => μ.restrict Ω

variable {hσ : σ ∈ Ioo (0:ℝ) 2} {K : Set (Space E)}

variable {Φ : ℝ × Space E → ℝ}

theorem differential_bound {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : X → ℝ} (h : ContDiff ℝ 1 F) (hk : HasCompactSupport F) :
    ∃ C, ∀ x, ‖fderiv ℝ F x‖ ≤ C :=
  (hk.fderiv ℝ).exists_bound_of_continuous (h.continuous_fderiv one_ne_zero)

def velocity (Φ : ℝ × Space E → ℝ) (t : ℝ) (x : E) :=
  deriv (fun s => Φ (s,base x)) t

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Test.chain (h : Test Ω Φ) (t : ℝ) (x : E) :
    HasDerivAt (fun s => Φ (s,base x)) (fderiv ℝ Φ (t,base x) (1,0)) t :=
  ((h.smooth.differentiable one_ne_zero (t,base x)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (base x))))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Test.bounded (h : Test Ω Φ) :
    ∃ C ≥ (0:ℝ), ∀ t x, ‖velocity Φ t x‖ ≤ C := by
  obtain ⟨C,hC⟩ := differential_bound h.smooth h.compact
  refine ⟨C,(norm_nonneg _).trans (hC 0),fun t x => ?_⟩
  rw [velocity,(h.chain t x).deriv]
  refine ((fderiv ℝ Φ (t,base x)).le_opNorm _).trans ?_
  simpa [Prod.norm_def] using hC (t,base x)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Test.velocity_cont (h : Test Ω Φ) (t : ℝ) : Continuous (velocity Φ t) := by
  have hc : Continuous (base (E := E)) :=
    (WithLp.prod_continuous_toLp 2 E ℝ).comp (continuous_id.prodMk continuous_const)
  have hd := h.smooth.continuous_fderiv one_ne_zero
  simp only [show velocity Φ t = (fun x => fderiv ℝ Φ (t,base x) (1,0))
    from funext fun x => (h.chain t x).deriv]
  exact (hd.comp (continuous_const.prodMk hc)).clm_apply continuous_const

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Test.no_past (h : Test Ω Φ) {t : ℝ} (ht : t ≤ 0) (x : E) :
    velocity Φ t x = 0 := by
  have hz : (t,base x) ∉ tsupport (fderiv ℝ Φ) :=
    fun hx => ht.not_gt (h.positive (t,base x) (tsupport_fderiv_subset ℝ hx))
  rw [velocity,(h.chain t x).deriv,image_eq_zero_of_notMem_tsupport hz]
  rfl

omit [μ.IsAddHaarMeasure] [FiniteDimensional ℝ E] in
theorem Test.differentiate [IsFiniteMeasure (μ.restrict Ω)] (h : Test Ω Φ)
    {p : ℝ → Base (μ.restrict Ω)}
    (hp : ∀ t, ⇑(p t) =ᵐ[ν₀] foot (slice Φ t)) :
    ∃ q : ℝ → Base (μ.restrict Ω), Continuous q ∧
      (∀ t, ⇑(q t) =ᵐ[ν₀] velocity Φ t) ∧ ∀ t, HasDerivAt p (q t) t := by
  obtain ⟨C,hC,hb⟩ := h.bounded
  have hi (t : ℝ) : MemLp (velocity Φ t) 2 ν₀ :=
    MemLp.of_bound (h.velocity_cont t).aestronglyMeasurable C (Eventually.of_forall (hb t))
  let q := fun t => (hi t).toLp _
  have hq (t : ℝ) : ⇑(q t) =ᵐ[ν₀] velocity Φ t := (hi t).coeFn_toLp
  refine ⟨q,continuity hq hb ?_,hq,derivative hp hq hC hb (fun t x => ?_)⟩
  · intro x
    exact (h.smooth.comp (contDiff_id.prodMk (contDiff_const (c := base x)))).continuous_deriv
      le_rfl
  · exact (h.chain t x).differentiableAt.hasDerivAt

end NonLocalLib.Application.E6Cylinder
