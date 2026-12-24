module

public import NonLocalLib.Application.P18
public import NonLocalLib.Kernel.ProcessZone
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concentration of antiplane fracture nucleation sites
-/

@[expose] public section

open MeasureTheory Set Filter Topology NonLocalLib.Kernel.ProcessZone
open scoped ENNReal

noncomputable section

namespace NonLocalLib.Application.P18

/-- At exponent zero use the equality in (2.26). At positive
exponents use the strict inequality in (2.25). -/
def unstable (p : ℕ → Plane → ℝ≥0∞) (α : ℝ) (k : ℕ) : Set Plane :=
  {x | if α = 0 then p k x = 1 else ENNReal.ofReal (horizon k ^ α) < p k x}

def centroids (p : ℕ → Plane → ℝ≥0∞) (α δ : ℝ) : Set Plane :=
  {x | ∃ k, horizon k < δ ∧ x ∈ unstable p α k}

variable {p : ℕ → Plane → ℝ≥0∞} {μ : Measure Plane}
    {α C δ : ℝ}

theorem horizon_pos (k : ℕ) : 0 < horizon k := by unfold horizon; positivity

/-- The Markov estimate also applies to completely failed cells. -/
theorem unstable_area (k : ℕ) (hp : AEMeasurable (p k) μ)
    (hb : (∫⁻ x, p k x ∂μ) ≤ ENNReal.ofReal (C * horizon k)) :
    μ (unstable p α k) ≤ ENNReal.ofReal (C * horizon k ^ (1 - α)) := by
  have h := horizon_pos k
  rw [Real.rpow_sub h, Real.rpow_one, ← mul_div_assoc]
  refine le_trans (measure_mono ?_) (area hp hb (Real.rpow_pos_of_pos h α))
  intro x hx
  simp only [unstable, mem_ofPred_eq] at hx ⊢
  split at hx
  · rename_i hα
    simp [hα, hx]
  · exact hx.le

/-- Sum only the part of the geometric series below the chosen radius.
There is no continuity assumption on the dependence on time. -/
theorem centroid_area (hC : 0 ≤ C) (hα : α < 1) (hδ : 0 < δ)
    (hp : ∀ k, AEMeasurable (p k) μ)
    (hb : ∀ k, (∫⁻ x, p k x ∂μ) ≤ ENNReal.ofReal (C * horizon k)) :
    μ (centroids p α δ) ≤
      ENNReal.ofReal (C * δ ^ (1 - α) * (1 - (1 / 2 : ℝ) ^ (1 - α))⁻¹) := by
  classical
  by_cases h : ∃ k, horizon k < δ
  · let N := Nat.find h
    have hN : horizon N < δ := Nat.find_spec h
    have hsub : centroids p α δ ⊆ ⋃ i, unstable p α (N + i) := by
      rintro x ⟨k, hk, hx⟩
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (show N ≤ k from Nat.find_min' h hk)
      exact mem_iUnion.mpr ⟨i, hx⟩
    let a := 1 - α
    let r := (1 / 2 : ℝ) ^ a
    have ha : 0 < a := sub_pos.mpr hα
    have hr : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) ha
    have hr₀ : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
    have hs : HasSum (fun i : ℕ => C * δ ^ a * r ^ i) (C * δ ^ a * (1 - r)⁻¹) :=
      (hasSum_geometric_of_lt_one hr₀ hr).mul_left _
    refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
    change _ ≤ ENNReal.ofReal (C * δ ^ a * (1 - r)⁻¹)
    rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) hs.summable]
    apply tsum_le_tsum
    intro i
    refine (unstable_area (N + i) (hp _) (hb _)).trans (ENNReal.ofReal_le_ofReal ?_)
    have heq : horizon (N + i) = horizon N * (1 / 2 : ℝ) ^ i := by
      rw [horizon, horizon, Nat.add_right_comm N i 1, pow_add, one_div, inv_pow, mul_inv]
    have heqr : r ^ i = ((1 / 2 : ℝ) ^ i) ^ a := by
      unfold r
      rw [← Real.rpow_mul_natCast (by norm_num), mul_comm,
        Real.rpow_natCast_mul (by norm_num)]
    change C * horizon (N + i) ^ a ≤ C * δ ^ a * r ^ i
    rw [heq, Real.mul_rpow (horizon_pos N).le (by positivity), heqr, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (horizon_pos N).le hN.le ha.le) hC) (by positivity)
  · have hemp : centroids p α δ = ∅ := by
      exact eq_empty_iff_forall_notMem.mpr fun _ ⟨k, hk, _⟩ => h ⟨k, hk⟩
    rw [hemp, measure_empty]
    exact bot_le

-- claim: P18-t2-3@2
/-- Theorem 2.3, (2.25)–(2.28) and §4.5.4. From the uniform integrated
fraction estimate (4.84) for measurable weighted damage fractions,
derive nested centroid sets, the linear area estimate for fully failed
cells and zero limiting area for every exponent in [0,1). The estimate
uses the paper's dyadic horizons and is uniform in time. The fracture
evolution and the derivation of (4.84) are inputs. -/
theorem concentration {D : Set Plane} {T : ℝ}
    (P : ℝ → ℕ → Plane → ℝ≥0∞) (hC : 0 ≤ C)
    (hp : ∀ t ∈ Icc 0 T, ∀ k, AEMeasurable (P t k) (volume.restrict D))
    (hb : ∀ t ∈ Icc 0 T, ∀ k, (∫⁻ x in D, P t k x) ≤ ENNReal.ofReal (C * horizon k)) :
    ∀ t ∈ Icc 0 T,
      Monotone (centroids (P t) 0) ∧
      (∀ δ : ℝ, 0 < δ → (volume.restrict D) (centroids (P t) 0 δ) ≤
        ENNReal.ofReal (2 * C * δ)) ∧
      ∀ α ∈ Ico (0 : ℝ) 1,
        (volume.restrict D) {x | ∀ δ : ℝ, 0 < δ → x ∈ centroids (P t) α δ} = 0 := by
  intro t ht
  refine ⟨?_, ?_, ?_⟩
  · intro a b hab x hx
    obtain ⟨k, hk, hx⟩ := hx
    exact ⟨k, hk.trans_le hab, hx⟩
  · intro δ hδ
    have h := centroid_area hC zero_lt_one hδ (hp t ht) (hb t ht)
    rw [sub_zero, Real.rpow_one, Real.rpow_one] at h
    refine h.trans_eq ?_
    congr 1
    ring
  · intro α hα
    let a := 1 - α
    let r := (1 / 2 : ℝ) ^ a
    have ha : 0 < a := sub_pos.mpr hα.2
    have hz : Tendsto (fun δ : ℝ => ENNReal.ofReal (C * δ ^ a * (1 - r)⁻¹))
        (𝓝[>] 0) (𝓝 0) := by
      have hδ : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa only [mul_zero, zero_mul, ENNReal.ofReal_zero] using
        ENNReal.tendsto_ofReal
          (((hδ.rpow_const_nhds_zero ha).const_mul C).mul_const (1 - r)⁻¹)
    refine le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds hz ?_) bot_le
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hsub : {x | ∀ s : ℝ, 0 < s → x ∈ centroids (P t) α s} ⊆
        centroids (P t) α δ := fun _ hx => hx δ hδ
    exact (measure_mono hsub).trans (centroid_area hC hα.2 hδ (hp t ht) (hb t ht))

#print axioms concentration

end NonLocalLib.Application.P18
