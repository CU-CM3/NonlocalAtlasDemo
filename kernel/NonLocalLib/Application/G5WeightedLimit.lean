module

public import NonLocalLib.Application.G5GraphLimit
public import NonLocalLib.Kernel.CompactFurther
import Mathlib.Tactic.Ring

/-!
# G5, continuum variation on the weighted L¹ space

Equation (9) is evaluated on the domain itself. The two factors of
density, the radial bandwidth and the outer inverse length are kept
separate. The graph sampling assumptions do not occur in this result.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G5.Variation
open MeasureTheory Set Filter Topology Metric Module
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open NonLocalLib.Kernel.CellAverage (error)
open NonLocalLib.Application.G6.Physical
open scoped ENNReal NNReal Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {D : Set E} {μ : Measure E} {ρ : E → ℝ} {a b : ℝ} {η : ℝ → ℝ}
    {ε : ℕ → ℝ} {e : E} {r : ℝ}

def nonlocalTV (D : Set E) (ρ : E → ℝ) (η : ℝ → ℝ) (r : ℝ) (u : E → ℝ) :=
  (∫ x in D, ∫ y in D,
    η (‖x-y‖ / r) / r^(finrank ℝ E) * |u x - u y| * ρ x * ρ y) / r

theorem DensityDomain.on_domain (h : DensityDomain D μ ρ a b) (g : E → ℝ) :
    (∫ x, g x ∂μ) = ∫ x in D, ρ x * g x := by
  rw [h.average,← integral_indicator h.domain.measurableSet]
  simp only [indicator_mul_left]

theorem formula_nine (h : DensityDomain D μ ρ a b) (hη : Assumptions η (finrank ℝ E))
    (hr : 0 < r) {u : E → ℝ} (hu : MemLp u 1 μ) :
    energy (extendProfile η) μ (finrank ℝ E) 1 r u = nonlocalTV D ρ η r u := by
  have := h.finite
  have hi := finite_pair_integrable hη.profile (p:=1) hr
    (by simpa using hu : MemLp u (↑(1:ℕ)) μ)
  rw [energy,integral_prod _ hi,pow_succ,← div_div,← integral_div,h.on_domain,nonlocalTV]
  congr 1
  apply setIntegral_congr_fun h.domain.measurableSet
  intro x _
  dsimp only
  rw [← integral_div,← integral_const_mul,h.on_domain]
  apply setIntegral_congr_fun h.domain.measurableSet
  intro y _
  simp only [pair,extendProfile,max_eq_left (div_nonneg (norm_nonneg _) hr.le),
    dist_eq_norm,Real.norm_eq_abs,pow_one]
  ring

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem l1_distance (u : Lp ℝ 1 μ) {v : E → ℝ} (hv : MemLp v 1 μ) :
    dist u (hv.toLp v) = error μ 1 u v := by
  rw [dist_eq_norm,L1.norm_eq_integral_norm,error]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub u (hv.toLp v),hv.coeFn_toLp] with x h₁ h₂
  simp only [h₁,Pi.sub_apply,h₂,pow_one]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
theorem l1_metric (u v : Lp ℝ 1 μ) : dist u v = error μ 1 u v := by
  rw [dist_eq_norm,L1.norm_eq_integral_norm,error]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub u v] with x hx
  simp only [hx,Pi.sub_apply,pow_one]

theorem gamma_one (h : DensityDomain D μ ρ a b) (hη : Assumptions η (finrank ℝ E))
    (he : ‖e‖ = 1) (hε : ∀ n, 0 < ε n) (ht : Tendsto ε atTop (𝓝 0)) :
    (∀ (u : Lp ℝ 1 μ) (v : ℕ → Lp ℝ 1 μ), Tendsto v atTop (𝓝 u) →
      limitTV D μ ρ (tension η e) u ≤
        liminf (fun n => ENNReal.ofReal (nonlocalTV D ρ η (ε n) (v n))) atTop) ∧
    (∀ u : Lp ℝ 1 μ, ∃ v : ℕ → Lp ℝ 1 μ, Tendsto v atTop (𝓝 u) ∧
      limsup (fun n => ENNReal.ofReal (nonlocalTV D ρ η (ε n) (v n))) atTop ≤
        limitTV D μ ρ (tension η e) u) := by
  have := h.finite
  have H := continuum h hη.profile hη.moment he
  rw [tension_original] at H
  constructor
  · intro u v hc
    rw [tendsto_iff_dist_tendsto_zero] at hc
    simp only [l1_metric] at hc
    apply (H.below ε hε ht u (fun n => v n) (by simpa using (Lp.memLp u))
      (fun n => by simpa using (Lp.memLp (v n))) hc).trans_eq
    exact liminf_congr (Eventually.of_forall fun n =>
      congrArg _ (formula_nine h hη (hε n) (Lp.memLp (v n))))
  intro u
  obtain ⟨w,hw,hc,hi⟩ := H.recover ε hε ht u (by simpa using (Lp.memLp u))
  have hw' (n : ℕ) : MemLp (w n) 1 μ := by simpa using hw n
  let v (n : ℕ) := (hw' n).toLp (w n)
  refine ⟨v,tendsto_iff_dist_tendsto_zero.mpr (hc.congr (fun n => ?_)),?_⟩
  · rw [l1_metric,error,error]
    apply integral_congr_ae
    filter_upwards [(hw' n).coeFn_toLp] with x hx
    simp only [v,hx]
  refine le_trans (le_of_eq (limsup_congr ?_)) hi
  refine Eventually.of_forall fun n => congrArg ENNReal.ofReal ?_
  rw [← formula_nine h hη (hε n) (Lp.memLp (v n))]
  exact finite_energy_congr _ _ _ _ _ _ (hw' n).coeFn_toLp

theorem compact_one (h : DensityDomain D μ ρ a b) (hη : Assumptions η (finrank ℝ E))
    (hε : ∀ n, 0 < ε n) (ht : Tendsto ε atTop (𝓝 0))
    (j : ℕ → ℕ) (hj : StrictMono j) (v : ℕ → Lp ℝ 1 μ)
    (hv : Bornology.IsBounded (range v))
    (hb : BddAbove (range fun n => nonlocalTV D ρ η (ε (j n)) (v n))) :
    IsCompact (closure (range v)) := by
  have := h.finite
  obtain ⟨A,hA⟩ := hv.exists_norm_le
  obtain ⟨B,hB⟩ := hb
  apply NonLocalLib.Kernel.Observation.compact_of_further
  intro φ hφ
  have hw (n : ℕ) : MemLp (v (φ n)) (↑(1:ℕ)) μ := by simpa using (Lp.memLp (v (φ n)))
  have hlim := ht.comp (hj.tendsto_atTop.comp hφ.tendsto_atTop)
  obtain ⟨ψ,u,hψ,hu,hc⟩ := compact h hη.profile _ (fun n => hε (j (φ n))) hlim
      (fun n => v (φ n)) hw (max A B) (Eventually.of_forall fun n => by
        constructor
        · simp only [pow_one,← L1.norm_eq_integral_norm]
          exact (hA _ (mem_range_self _)).trans (le_max_left _ _)
        rw [formula_nine h hη (hε (j (φ n))) (Lp.memLp (v (φ n)))]
        exact le_trans (hB (mem_range_self (φ n))) (le_max_right _ _))
  have hu' : MemLp u 1 μ := by simpa using hu
  refine ⟨ψ,hψ,Filter.Tendsto.cauchySeq (x:=hu'.toLp u) ?_⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact hc.congr fun n => (l1_distance (v (φ (ψ n))) hu').symm

-- claim: G5-t4-1@1
/-- Theorem 4.1, 2014 author manuscript, p. 18. Definition 2.6 in L¹
and Definition 2.8 for every increasing subsequence. The limiting
variation uses the square of the density, with surface tension (6). -/
theorem theorem41 (hd : IsOpen D) (hn : D.Nonempty) (hb : Bornology.IsBounded D)
    (hbd : graphBoundary D (finrank ℝ E)) (hc : ContinuousOn ρ D) (ha : 0 < a)
    (hl : ∀ x ∈ D, a ≤ ρ x ∧ ρ x ≤ b)
    (hμ : μ = volume.withDensity (fun x => ENNReal.ofReal (D.indicator ρ x)))
    (hη : Assumptions η (finrank ℝ E)) (he : ‖e‖ = 1)
    (hε : ∀ n, 0 < ε n) (ht : Tendsto ε atTop (𝓝 0)) :
    (∀ (u : Lp ℝ 1 μ) (v : ℕ → Lp ℝ 1 μ), Tendsto v atTop (𝓝 u) →
      limitTV D μ ρ (tension η e) u ≤
        liminf (fun n => ENNReal.ofReal (nonlocalTV D ρ η (ε n) (v n))) atTop) ∧
    (∀ u : Lp ℝ 1 μ, ∃ v : ℕ → Lp ℝ 1 μ, Tendsto v atTop (𝓝 u) ∧
      limsup (fun n => ENNReal.ofReal (nonlocalTV D ρ η (ε n) (v n))) atTop ≤
        limitTV D μ ρ (tension η e) u) ∧
    (∀ j : ℕ → ℕ, StrictMono j → ∀ v : ℕ → Lp ℝ 1 μ,
      Bornology.IsBounded (range v) →
      BddAbove (range fun n => nonlocalTV D ρ η (ε (j n)) (v n)) →
        IsCompact (closure (range v))) := by
  have h : DensityDomain D μ ρ a b :=
    ⟨⟨⟨e,0,fun h => by simp [h] at he⟩⟩,hd,hb,hn,hbd,hc,ha,hl,hμ⟩
  have hg := gamma_one h hη he hε ht
  exact ⟨hg.1,hg.2,fun j hj v hv hB => compact_one h hη hε ht j hj v hv hB⟩

#print axioms DensityDomain.on_domain
#print axioms formula_nine
#print axioms l1_distance
#print axioms l1_metric
#print axioms gamma_one
#print axioms compact_one
#print axioms theorem41

end NonLocalLib.Application.G5.Variation
