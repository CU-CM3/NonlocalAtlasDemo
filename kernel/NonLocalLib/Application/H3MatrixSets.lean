module

public import NonLocalLib.Application.H3FifthAbsorb
public import NonLocalLib.Application.H3FifthLargeSet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# H3 · Real normalization ratios away from small exceptional sets

Use the measurable pointwise regular variation of Section 2. The
limit is continuous at each positive multiplier. Neither compact-uniform
convergence nor a decay bound is part of the input.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H3.Matrix

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open NonLocalLib.Application.H3Fifth Variation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : ℝ → E ≃L[ℝ] E} {K : ℝ → E →L[ℝ] E} {u v : ℕ → ℝ}
    {a b r d ε : ℝ}

def quotient (B : ℝ → E ≃L[ℝ] E) (s t : ℝ) :=
  (B s).toContinuousLinearMap.comp (B t).symm.toContinuousLinearMap

def ray (B : ℝ → E ≃L[ℝ] E) (s t : ℝ) := quotient B (t*s) s

structure Varying (B : ℝ → E ≃L[ℝ] E) (K : ℝ → E →L[ℝ] E) : Prop where
  meas : Matrices B
  varies : ∀ t > 0, Tendsto (fun r => ray B r t) atTop (𝓝 (K t))
  cont : ∀ t > 0, ContinuousAt K t

theorem Varying.one (h : Varying B K) : K 1 = ContinuousLinearMap.id ℝ E := by
  apply tendsto_nhds_unique (h.varies 1 one_pos)
  apply tendsto_const_nhds.congr
  intro r
  ext x
  change x = B (1*r) ((B r).symm x)
  rw [one_mul,ContinuousLinearEquiv.apply_symm_apply]

theorem Varying.uniform [SecondCountableTopology (E →L[ℝ] E)] (h : Varying B K)
    (hu : Tendsto u atTop atTop) (hd : 0 < d) (he : 0 < ε) (ha : 0 < a) (b : ℝ) :
    ∃ S : Set ℝ, volume S ≤ ENNReal.ofReal d ∧ ∀ᶠ n in atTop,
      ∀ t ∈ Icc a b, t ∉ S → ‖ray B (u n) t - K t‖ < ε := by
  let _ := borel (E →L[ℝ] E)
  have : BorelSpace (E →L[ℝ] E) := ⟨rfl⟩
  have hm : Measurable (fun r => (B r).toContinuousLinearMap) := h.meas
  let K' (t : ℝ) := K (max t a)
  have hk : Continuous K' := continuous_iff_continuousAt.mpr fun t =>
    (h.cont _ (ha.trans_le (le_max_right t a))).comp (f := fun t => max t a) (x := t)
      ((continuous_id'.max continuous_const).continuousAt)
  have hf (n : ℕ) : Measurable (fun t => edist (ray B (u n) t) (K' t)) := by
    have hp : Continuous (fun T : E →L[ℝ] E => T.comp (B (u n)).symm.toContinuousLinearMap) :=
      by fun_prop
    exact (hp.measurable.comp (hm.comp (measurable_id.mul measurable_const))).edist hk.measurable
  have ht : ∀ᵐ t : ℝ ∂volume, t ∈ Icc a b →
      Tendsto (fun n => ray B (u n) t) atTop (𝓝 (K' t)) := by
    refine Eventually.of_forall fun t h₁ => ?_
    rw [show K' t = K t from congrArg K (max_eq_left h₁.1)]
    exact (h.varies _ (ha.trans_le h₁.1)).comp hu
  obtain ⟨S,_,_,hs,hu⟩ := tendstoUniformlyOn_of_ae_tendsto_of_measurable_edist
    hf measurableSet_Icc measure_Icc_lt_top.ne ht (ENNReal.ofReal_pos.mpr hd)
  refine ⟨S,hs,?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu ε he] with n hn
  intro t h₁ h₂
  have hb := hn t ⟨h₁,h₂⟩
  rwa [show K' t = K t from congrArg K (max_eq_left h₁.1),dist_comm,dist_eq_norm] at hb

theorem common {S U : Set ℝ} (hd : 0 < d) (ha : 0 < a)
    (hs : volume S ≤ ENNReal.ofReal (d/4))
    (hu : volume U ≤ ENNReal.ofReal (a*d/8)) (hr : a/2 ≤ r) :
    ∃ t ∈ Icc (1:ℝ) (1+d), t ∉ S ∧ r*t ∉ U := by
  have hp := (half_pos ha).trans_le hr
  have h₁ : volume ((r*·) ⁻¹' U) ≤ ENNReal.ofReal (d/4) := by
    rw [Real.volume_preimage_mul_left hp.ne',abs_of_nonneg (inv_nonneg.mpr hp.le)]
    refine (mul_le_mul_right hu _).trans ?_
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hp.le)]
    apply ENNReal.ofReal_le_ofReal
    rw [inv_mul_le_iff₀ hp]
    nlinarith
  by_contra! hn
  have h₂ : Icc (1:ℝ) (1+d) ⊆ S ∪ (r*·) ⁻¹' U := fun t ht =>
    or_iff_not_imp_left.mpr (hn t ht)
  have h₃ := (measure_mono h₂).trans ((measure_union_le _ _).trans (add_le_add hs h₁))
  rw [Real.volume_Icc,add_sub_cancel_left,← ENNReal.ofReal_add (by positivity) (by positivity)] at h₃
  exact (ENNReal.ofReal_lt_ofReal_iff hd).mpr (by linarith : d/4+d/4 < d) |>.not_ge h₃

#print axioms Varying.uniform

end NonLocalLib.Application.H3.Matrix
