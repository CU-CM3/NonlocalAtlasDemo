module

public import NonLocalLib.Application.E6DecayLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Finite-time extinction from the endpoint moment alone

Use the L¹ flow of Theorem 8.4. The proof does not assume bounded
positive strips or an exponent strictly above the critical moment.
When a weak solution is given, comparison identifies the two paths.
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

theorem flow_extinction (hσ : σ ∈ Ioo (0:ℝ) 2) (hm : 0 < m)
    (hN : σ < (finrank ℝ E:ℝ)) (hp : 1 < p) (hpc : p = (1-m)*(finrank ℝ E:ℝ)/σ)
    (hT : BoundedFlow (bond E σ) m J T) (hf : Integrable (fun x => |f x|^p)) :
    ∃ τ > (0:ℝ≥0), ∀ t ≥ τ, ⇑(T.evolve t f) =ᵐ[volume] 0 := by
  let D := fun t : ℝ => mass volume p (T.evolve t.toNNReal f)
  let q := 1 - σ / (finrank ℝ E:ℝ)
  let K := strength (volume : Measure E) m σ p (coefficient E σ)
  have hq : 0 < q := sub_pos.mpr ((div_lt_one (hσ.1.trans hN)).mpr hN)
  have hq' : q < 1 := sub_lt_self _ (div_pos hσ.1 (hσ.1.trans hN))
  have hK : 0 < K := strength_pos volume σ hm hp (coefficient_pos hσ)
  have hn (t : ℝ) (_ : 0 < t) : 0 ≤ D t :=
    integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _
  have step (s t : ℝ) (hs : 0 < s) (hst : s < t) :
      K * (t-s) * D t ^ q ≤ D s - D t := by
    have hst' := sub_pos.mpr hst
    have hi := (critical_flow hσ hm hN hp hpc hT hf (Real.toNNReal_pos.mpr hs)).1
    have hd := (critical_flow hσ hm hN hp hpc hT hi (Real.toNNReal_pos.mpr hst')).2
    rw [← T.add,← Real.toNNReal_add hst'.le hs.le,sub_add_cancel,
      Real.coe_toNNReal _ hst'.le] at hd
    exact le_sub_iff_add_le.mpr ((add_comm _ _).trans_le hd)
  obtain ⟨τ,hτ,hzero⟩ := E6ExtinctionFull.extinction_by_steps hq hq' hK hn step
  refine ⟨τ.toNNReal,Real.toNNReal_pos.mpr hτ,?_⟩
  intro t ht
  have ht' : τ ≤ (t:ℝ) := by
    rw [← Real.coe_toNNReal _ hτ.le]
    exact ht
  have hv := hzero t ht'
  simp only [D,Real.toNNReal_coe,mass] at hv
  have hi := (critical_flow hσ hm hN hp hpc hT hf (t := t) (hτ.trans_le ht')).1
  have he := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun x =>
    Real.rpow_nonneg (abs_nonneg _) _) hi).mp hv
  filter_upwards [he] with x hx
  exact abs_eq_zero.mp ((Real.rpow_eq_zero (abs_nonneg _) (zero_lt_one.trans hp).ne').mp hx)

-- claim: E6-t9-4@1
/-- Theorem 9.4, arXiv:1104.0306v1 pp. 28 and 33. For any whole-space
weak solution with the critical initial moment, finite-time extinction
holds and persists. The L¹ trace is part of Definition 3.1. No stronger
moment, boundedness of the solution, or energy dissipation is assumed. -/
theorem extinction (hσ : σ ∈ Ioo (0:ℝ) (min 2 (finrank ℝ E:ℝ)))
    (hm : m ∈ Ioo (0:ℝ) (((finrank ℝ E:ℝ)-σ)/(finrank ℝ E:ℝ)))
    (hf : MemLp (⇑f) (ENNReal.ofReal ((1-m)*(finrank ℝ E:ℝ)/σ)) volume)
    (hu : FourierWeak (show σ ∈ Ioo (0:ℝ) 2 from ⟨hσ.1,(lt_min_iff.mp hσ.2).1⟩) m f U) :
    ∃ τ > (0:ℝ≥0), ∀ t ≥ τ, ⇑(U t) =ᵐ[volume] 0 := by
  have hN := (lt_min_iff.mp hσ.2).2
  have hσ' : σ ∈ Ioo (0:ℝ) 2 := ⟨hσ.1,(lt_min_iff.mp hσ.2).1⟩
  let p := (1-m)*(finrank ℝ E:ℝ)/σ
  have hp : 1 < p := by
    unfold p
    rw [lt_div_iff₀ hσ.1]
    linarith only [(lt_div_iff₀ (hσ.1.trans hN)).mp hm.2]
  have hp' := zero_lt_one.trans hp
  have hi : Integrable (fun x => |f x|^p) := by
    change MemLp (⇑f) (ENNReal.ofReal p) volume at hf
    have h := hf.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp').ne' ENNReal.ofReal_ne_top
    simpa only [Real.norm_eq_abs,ENNReal.toReal_ofReal hp'.le] using h
  obtain ⟨_,_,hT⟩ := E6EulerFlow.fractional (volume : Measure E) hσ'
    (coefficient_pos (E := E) hσ') hm.1
  obtain ⟨τ,hτ,he⟩ := flow_extinction hσ' hm.1 hN hp rfl hT hi
  exact ⟨τ,hτ,fun t ht => by rw [hu.identify hm.1 hT t]; exact he t ht⟩

#print axioms flow_extinction
#print axioms extinction

end Spectral

end NonLocalLib.Application.E6Continue
