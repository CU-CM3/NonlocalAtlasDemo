module

public import NonLocalLib.Application.N10
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# N10 · A planar jump in polar coordinates, per unit interface area

For one orientation write r for radius and c for the nonnegative
normal component of a unit direction. Integrate out tangential
starting coordinates per unit area. The angular measure is the
pushforward to c, and the radial weight includes the polar Jacobian.
The crossing region has thickness r*c, including the degenerate
case c = 0. All assertions about finiteness use absolute integrability.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N10.Planar
open Set MeasureTheory Filter

def row (M r : ℝ) (p : ℝ × ℝ) :=
  M * (step (p.2+r*p.1)-step p.2)^2

def bond (k : ℝ → ℝ) (p : ℝ × ℝ × ℝ) := row (k p.1) p.1 p.2
def beam (σ : Measure ℝ) (ε δ : ℝ) : Measure (ℝ × ℝ × ℝ) :=
  (volume.restrict (Ioo ε δ)).prod (σ.prod volume)
def area (σ : Measure ℝ) := ∫ c, c ∂σ

structure Angles (σ : Measure ℝ) : Prop where
  support : ∀ᵐ c ∂σ, c ∈ Icc (0:ℝ) 1
  nd : 0 < area σ

variable {σ : Measure ℝ} [IsFiniteMeasure σ] {r M ε δ : ℝ}

lemma Angles.finite (s : Angles σ) : Integrable (fun c => c) σ := by
  refine (integrable_const (1:ℝ)).mono' measurable_id.aestronglyMeasurable ?_
  filter_upwards [s.support] with c hc
  rw [Real.norm_of_nonneg hc.1]
  exact hc.2

lemma slice (r M c : ℝ) (h : 0 ≤ r*c) :
    Integrable (fun x => row M r (c,x)) ∧ (∫ x, row M r (c,x)) = c * (r*M) := by
  rcases h.eq_or_lt with e|p
  · have zero : (fun x => row M r (c,x)) = fun _ => 0 := by
      funext x
      simp [row,← e]
    rw [zero, mul_left_comm c r M,← mul_assoc r c M,← e,zero_mul]
    simp
  have eq : (fun x => row M r (c,x)) = fun x => face (fun _ => M) (r*c,x) := rfl
  rw [eq]
  constructor
  · rw [crossing _ p,integrable_indicator_iff measurableSet_Ioc]
    exact integrableOn_const
  · rw [crossingIntegral _ p]
    ring

lemma absolute (M r c : ℝ) :
    (fun x => ‖row M r (c,x)‖) = fun x => row |M| r (c,x) := by
  funext x
  simp only [row,Real.norm_eq_abs,abs_mul,abs_pow,sq_abs]

lemma row_meas (M r : ℝ) : Measurable (row M r) :=
  measurable_const.mul (((step_measurable.comp
    (measurable_snd.add (measurable_const.mul measurable_fst))).sub
    (step_measurable.comp measurable_snd)).pow_const 2)

theorem angular (s : Angles σ) (hr : 0 < r) (M : ℝ) :
    Integrable (row M r) (σ.prod volume) ∧
    (∫ p, row M r p ∂σ.prod volume) = area σ * (r*M) := by
  have hi : Integrable (row M r) (σ.prod volume) := by
    apply (integrable_prod_iff (row_meas M r).aestronglyMeasurable).mpr
    constructor
    · filter_upwards [s.support] with c hc
      exact (slice r M c (mul_nonneg hr.le hc.1)).1
    · refine (s.finite.mul_const (r*|M|)).congr ?_
      filter_upwards [s.support] with c hc
      rw [absolute]
      exact (slice r |M| c (mul_nonneg hr.le hc.1)).2.symm
  refine ⟨hi,?_⟩
  rw [integral_prod _ hi,area,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards [s.support] with c hc
  exact (slice r M c (mul_nonneg hr.le hc.1)).2

variable {k : ℝ → ℝ}

lemma readable (hk : Measurable k) : Measurable (bond k) :=
  (hk.comp measurable_fst).mul (((step_measurable.comp
    ((measurable_snd.comp measurable_snd).add
      (measurable_fst.mul (measurable_fst.comp measurable_snd)))).sub
        (step_measurable.comp (measurable_snd.comp measurable_snd))).pow_const 2)

theorem criterion (s : Angles σ) (hk : Measurable k) (he : 0 ≤ ε) :
    Integrable (bond k) (beam σ ε δ) ↔ Integrable (face k) (jumps ε δ) := by
  rw [face_iff hk he,beam,integrable_prod_iff (readable hk).aestronglyMeasurable]
  have h : ∀ᵐ r ∂volume.restrict (Ioo ε δ), Integrable (fun p => bond k (r,p)) (σ.prod volume) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact (angular s (he.trans_lt hr.1) (k r)).1
  rw [and_iff_right h]
  have e : (fun r => ∫ p, ‖bond k (r,p)‖ ∂σ.prod volume) =ᵐ[volume.restrict (Ioo ε δ)]
      fun r => area σ * (r*|k r|) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have a : (fun p => ‖bond k (r,p)‖) = row |k r| r := by
      funext p
      simp only [bond,row,Real.norm_eq_abs,abs_mul,abs_pow,sq_abs]
    rw [a]
    exact (angular s (he.trans_lt hr.1) _).2
  rw [integrable_congr e]
  constructor
  · intro hi
    have z := hi.const_mul (area σ)⁻¹
    simp only [inv_mul_cancel_left₀ s.nd.ne'] at z
    exact z
  · intro hi
    exact hi.const_mul _

theorem formula (s : Angles σ) (hk : Measurable k)
    (hi : Integrable (face k) (jumps 0 δ)) :
    (∫ p, bond k p ∂beam σ 0 δ) = area σ * ∫ p, face k p ∂jumps 0 δ := by
  have j := (criterion s hk le_rfl).mpr hi
  unfold beam at j ⊢
  unfold jumps at hi ⊢
  rw [integral_prod _ j,integral_prod _ hi,← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo ?_
  intro r hr
  exact (angular s hr.1 (k r)).2.trans
    (congrArg (area σ * ·) (crossingIntegral k hr.1).symm)

end NonLocalLib.Application.N10.Planar
