module

public import NonLocalLib.Application.E6DecayMoment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Stability of the critical estimate under L¹ convergence

The terminal moments may be only lower semicontinuous. Extract a
convergent subsequence of the scalar moments and use Fatou to pass
the estimate to the L¹ limit.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace


namespace Spectral
open E6Conservation E12Energy Module FourierTransform
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {σ c r : ℝ} {φ ψ : E → ℝ} {ξ z : E}

variable [Nontrivial E]

open E6TimePairing
variable {hσ : σ ∈ Ioo (0:ℝ) 2} {m a b : ℝ} {W : Sobolev E hσ}
    {P Q : Energy (bond E σ)} {w : E → ℝ}
    {f : Lp ℝ 1 (volume : Measure E)} {U : ℝ≥0 → Lp ℝ 1 (volume : Measure E)}

variable {J : Resolver (volume : Measure E)} {T : Flow (bounded (volume : Measure E))}
    {g : State E} {V : ℝ≥0 → State E}

open E6Dissipation E6Coercivity E6EulerSpatial
variable {h p q K B : ℝ}

omit [Nontrivial E] in
theorem estimate_closed (hp : 0 < p) (hq : 0 < q) (hK : 0 ≤ K)
    {u : ℕ → State E} (hu : Tendsto u atTop (𝓝 f))
    (hi : ∀ n, Integrable (fun x => |u n x|^p))
    (he : ∀ n, mass volume p (u n) + K * mass volume p (u n)^q ≤ B) :
    Integrable (fun x => |f x|^p) ∧ mass volume p f + K * mass volume p f^q ≤ B := by
  let D := fun n => mass volume p (u n)
  have hn (n : ℕ) : 0 ≤ D n := integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  have hk (n : ℕ) : D n ∈ Icc 0 B :=
    ⟨hn n,(le_add_of_nonneg_right (mul_nonneg hK (Real.rpow_nonneg (hn n) _))).trans (he n)⟩
  obtain ⟨C,hC,i,hi',hd⟩ := isCompact_Icc.tendsto_subseq (x := D) hk
  obtain ⟨j,hj,hx⟩ := (tendstoInMeasure_of_tendsto_Lp
    (hu.comp hi'.tendsto_atTop)).exists_seq_tendsto_ae
  have hm : Measurable (fun x => |f x|^p) :=
    (Lp.stronglyMeasurable f).measurable.norm.pow_const _
  have ha : ∀ᵐ x, Tendsto (fun n => |u (i (j n)) x|^p) atTop (𝓝 (|f x|^p)) :=
    hx.mono fun _ h => ((continuous_rpow_const hp.le).tendsto _).comp h.abs
  obtain ⟨hf,hle⟩ := bounded_ae (fun n => hi (i (j n)))
    (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) (K := D ∘ i ∘ j)
    (fun _ => le_rfl) (hd.comp hj.tendsto_atTop) hm ha
  have h₁ : 0 ≤ mass volume p f := integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  have hl := hd.add ((((continuous_rpow_const hq.le).tendsto _).comp hd).const_mul K)
  refine ⟨hf,(add_le_add hle (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow h₁ hle hq.le) hK)).trans ?_⟩
  exact le_of_tendsto hl (Eventually.of_forall fun n => he (i n))

theorem critical_flow (hσ : σ ∈ Ioo (0:ℝ) 2) (hm : 0 < m)
    (hN : σ < (finrank ℝ E:ℝ)) (hp : 1 < p) (hpc : p = (1-m)*(finrank ℝ E:ℝ)/σ)
    (hT : BoundedFlow (bond E σ) m J T) (hf : Integrable (fun x => |f x|^p))
    {t : ℝ≥0} (ht : 0 < t) :
    Integrable (fun x => |T.evolve t f x|^p) ∧
    mass volume p (T.evolve t f) + strength (volume : Measure E) m σ p (coefficient E σ) *
      (t:ℝ) * mass volume p (T.evolve t f) ^ (1-σ/(finrank ℝ E:ℝ)) ≤ mass volume p f := by
  have hq : 0 < 1-σ/(finrank ℝ E:ℝ) :=
    sub_pos.mpr ((div_lt_one (hσ.1.trans hN)).mpr hN)
  have hc : 0 < coefficient E σ := coefficient_pos hσ
  have hK := mul_pos (strength_pos (volume : Measure E) σ hm hp hc) (show 0 < (t:ℝ) from ht)
  have h0 := zero_lt_one.trans hp
  obtain ⟨v,hv,hb⟩ := truncate f
  have hv' : Tendsto (fun n => (T.run t (v n)).val) atTop (𝓝 (T.evolve t f)) :=
    (T.uniform hv).tendsto_at t
  refine estimate_closed h0 hq hK.le hv'
    (fun n => E6StepIteration.initial_finite hp.le (T.run t (v n))) ?_
  intro n
  have hb' : mass volume p (v n).val ≤ mass volume p f := by
    apply integral_mono_ae (E6StepIteration.initial_finite hp.le (v n)) hf
    filter_upwards [hb n] with x hx
    exact Real.rpow_le_rpow (abs_nonneg _) hx h0.le
  apply le_trans _ hb'
  exact (estimate_closed h0 hq hK.le (hT.limit (v n) t ht)
    (fun _ => E6StepIteration.initial_finite hp.le _)
    (critical_grid hσ hm hN hp hpc hT.equation (v n) ht)).2

#print axioms critical_flow

end Spectral

end NonLocalLib.Application.E6Continue
