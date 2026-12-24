module

public import NonLocalLib.Application.F5
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Filter Topology Set NonLocalLib.Kernel.RadialEnergy
open scoped RealInnerProductSpace NNReal ENNReal

noncomputable section

namespace NonLocalLib.Application.F5

variable {X : Type*} [NormedAddCommGroup X]

-- claim: F5-t9-2@1
/-- Theorem 9.2, constancy of the limiting normalized energy and vanishing
of the radial contribution. Use monotonicity, the scaled-energy convergence
from Proposition 9.1 and the normal-energy inequality. Compactness, trace
homogeneity and minimality of the limit are separate. -/
theorem blowupEnergy {Φ Ψ : ℝ → ℝ} {V : ℝ → X} {k : ℝ}
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    (hm : MonotoneOn Φ (Ioo 0 1)) (hn : ∀ t ∈ Ioo 0 1, 0 ≤ Φ t)
    (hc : ∀ r > 0, Tendsto (fun i => Φ (r / L i)) atTop (𝓝 (Ψ r)))
    (hd : ∀ r > 0, r ^ (-k) * ‖V r‖ ^ 2 ≤ deriv Ψ r) :
    ∃ c : ℝ, ∀ r > 0, Ψ r = c ∧ V r = 0 := by
  let c := sInf (Φ '' Ioo 0 1)
  have hb : BddBelow (Φ '' Ioo 0 1) := ⟨0, by rintro _ ⟨t,ht,rfl⟩; exact hn t ht⟩
  have eq (r : ℝ) (hr : 0 < r) : Ψ r = c := by
    have small : Tendsto (fun i => r / L i) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hL
    have pos : ∀ᶠ i in atTop, 0 < r / L i :=
      (hL.eventually (eventually_gt_atTop 0)).mono fun _ h => div_pos hr h
    have bound (i : ℕ) (hi : r / L i ∈ Ioo 0 1) : c ≤ Φ (r / L i) :=
      csInf_le hb ⟨_, hi, rfl⟩
    apply le_antisymm
    · apply le_csInf ((nonempty_Ioo.mpr zero_lt_one).image _)
      rintro _ ⟨t,ht,rfl⟩
      apply le_of_tendsto (hc r hr)
      filter_upwards [pos,small.eventually (gt_mem_nhds ht.1)] with i hi hit
      exact hm ⟨hi,hit.trans ht.2⟩ ht hit.le
    · apply ge_of_tendsto (hc r hr)
      filter_upwards [pos,small.eventually (gt_mem_nhds zero_lt_one)] with i hi hit
      exact bound i ⟨hi,hit⟩
  refine ⟨c, fun r hr => ⟨eq r hr,?_⟩⟩
  have near : Ψ =ᶠ[𝓝 r] (fun _ => c) := (lt_mem_nhds hr).mono fun t ht => eq t ht
  have h := hd r hr
  rw [near.deriv_eq, deriv_const] at h
  by_contra hv
  exact (mul_pos (Real.rpow_pos_of_pos hr _) (pow_pos (norm_pos_iff.mpr hv) 2)).not_ge h

#print axioms blowupEnergy

-- claim: F5-t9-6@1
/-- Theorem 9.6, energy gap on a compact family K of nonflat cones.
Each translated energy increases from the half-space value to the cone
value. A constant translated energy is excluded by rigidity. Derive a
positive uniform gap. Compactness of K, continuity and rigidity are inputs. -/
theorem energyGap {Y : Type*} [TopologicalSpace Y] {K : Set Y}
    {Φ : Y → ℝ} {h : ℝ} (compact : IsCompact K) (cont : ContinuousOn Φ K)
    (T : Y → ℝ → ℝ)
    (mono : ∀ C ∈ K, MonotoneOn (T C) (Ioi 0))
    (small : ∀ C ∈ K, Tendsto (T C) (𝓝[>] 0) (𝓝 h))
    (large : ∀ C ∈ K, Tendsto (T C) atTop (𝓝 (Φ C)))
    (rigid : ∀ C ∈ K, ¬ ∀ r > 0, T C r = h) :
    ∃ δ > 0, ∀ C ∈ K, h + δ ≤ Φ C := by
  rcases K.eq_empty_or_nonempty with hk | hk
  · exact ⟨1,zero_lt_one,by simp [hk]⟩
  obtain ⟨C, hc, hmin⟩ := compact.exists_isMinOn hk cont
  have strict : h < Φ C := by
    by_contra! hle
    apply rigid C hc
    intro r hr
    apply le_antisymm
    · apply le_trans _ hle
      apply ge_of_tendsto (large C hc)
      filter_upwards [eventually_ge_atTop r] with t ht
      exact mono C hc hr (hr.trans_le ht) ht
    · apply le_of_tendsto (small C hc)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with t ht ht'
      exact mono C hc ht hr ht'.le
  refine ⟨Φ C - h, sub_pos.mpr strict, ?_⟩
  intro D hD
  linarith [show Φ C ≤ Φ D from hmin hD]

#print axioms energyGap

variable [NormedSpace ℝ X]

-- claim: F5-t10-3@1
/-- Theorem 10.3, the line-invariance step. For translated cones with
vertices −Lᵢv, every interior limit point eventually belongs to the sets.
Use dilation factors 1+t/Lᵢ to produce the whole line in the limit.
The regular-closed representative, both set convergence properties,
minimality, extraction and transfer of singularity require separate work. -/
theorem axisInvariant {C D : Set X} {L : ℕ → ℝ} {v : X}
    (hL : Tendsto L atTop atTop)
    (cone : ∀ x ∈ C, ∀ q : ℝ, 0 < q → q • x ∈ C)
    (hi : ∀ x ∈ interior D, ∀ᶠ i in atTop, x + L i • v ∈ C)
    (ho : ∀ u : ℕ → X, ∀ x, Tendsto u atTop (𝓝 x) →
      (∀ᶠ i in atTop, u i + L i • v ∈ C) → x ∈ D)
    (reg : closure (interior D) = D) :
    ∀ (x : X) (t : ℝ), x ∈ D ↔ x + t • v ∈ D := by
  have closed : IsClosed D := reg ▸ isClosed_closure
  have line (t : ℝ) : D ⊆ (fun x => x + t • v) ⁻¹' D := by
    conv_lhs => rw [← reg]
    apply closure_minimal _ (closed.preimage (continuous_id.add continuous_const))
    intro x hx
    let u := fun i => x + (t / L i) • x + t • v
    have ht : Tendsto (fun i => t / L i) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hL
    apply ho u
    · simpa only [u, zero_smul, add_zero, Pi.add_apply, id_eq] using ((ht.smul_const x).const_add x).add_const (t • v)
    · filter_upwards [hi x hx, ht.eventually (lt_mem_nhds (by norm_num : (-1 : ℝ) < 0)),
          hL.eventually (eventually_gt_atTop 0)] with i h₁ h₂ h₃
      have eq : u i + L i • v = (1 + t / L i) • (x + L i • v) := by
        simp only [u, smul_add, add_smul, one_smul, smul_smul, add_mul, one_mul, div_mul_cancel₀ t h₃.ne']
        abel
      rw [eq]
      exact cone _ h₁ _ (by linarith)
  intro x t
  constructor
  · exact fun hx => line t hx
  · intro hx
    have h := line (-t) hx
    change x + t • v + (-t) • v ∈ D at h
    simpa using h

#print axioms axisInvariant

open MeasureTheory.Measure

-- claim: F5-t10-4@1
/-- Theorem 10.4, Step 1 of the dimension reduction argument. On each
stratum, iterating a diameter-cost improvement by a factor 1/2 forces
zero Hausdorff measure. Pass to the countable union of strata. The
existence of the improving covers at the chosen exponent q and the
induction on cones are geometric inputs. -/
theorem nullFromCover {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (q : ℝ) (S : ℕ → Set Y) (U : ℕ → ℕ → ℕ → Set Y)
    (r : ℕ → ℕ → ℝ≥0∞) (A : ℕ → ℝ)
    (hr : ∀ j, Tendsto (r j) atTop (𝓝 0)) (hc : ∀ j k, S j ⊆ ⋃ i, U j k i)
    (hd : ∀ j k i, Metric.ediam (U j k i) ≤ r j k)
    (hc₀ : ∀ j, (∑' i, Metric.ediam (U j 0 i) ^ q) ≤ ENNReal.ofReal (A j))
    (halve : ∀ j k, (∑' i, Metric.ediam (U j (k+1) i) ^ q) ≤
      ENNReal.ofReal (1/2) * ∑' i, Metric.ediam (U j k i) ^ q) :
    μH[q] (⋃ j, S j) = 0 := by
  apply measure_iUnion_null
  intro j
  have bound (k : ℕ) : (∑' i, Metric.ediam (U j k i) ^ q) ≤
      ENNReal.ofReal ((1/2 : ℝ) ^ k * A j) := by
    induction k with
    | zero => simpa using hc₀ j
    | succ k ih =>
      refine (halve j k).trans ((mul_le_mul_right ih _).trans_eq ?_)
      rw [← ENNReal.ofReal_mul (by norm_num), pow_succ']
      ring_nf
  have h : Tendsto (fun k : ℕ => ENNReal.ofReal ((1/2 : ℝ) ^ k * A j)) atTop (𝓝 0) := by
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)).mul_const (A j)
    simpa using (ENNReal.tendsto_ofReal ht)
  apply le_antisymm _ bot_le
  refine (hausdorffMeasure_le_liminf_tsum q (S j) (r j) (hr j)
    (U j) (.of_forall (hd j)) (.of_forall (hc j))).trans ?_
  exact (liminf_le_liminf (.of_forall bound)).trans_eq h.liminf_eq

#print axioms nullFromCover

end NonLocalLib.Application.F5
