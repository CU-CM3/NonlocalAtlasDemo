module

public import NonLocalLib.Application.P18Compact
public import NonLocalLib.Kernel.BoundedRecovery
public import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Tactic.Positivity

/-!
# Antiplane fracture energy integrated along a limit motion
-/

public section

open Set Filter Topology MeasureTheory NonLocalLib.Kernel
open scoped ENNReal

namespace NonLocalLib.Application.P18

variable {D : Set Plane} {ρ T L : ℝ} {b : ℝ → Field D}
    {P : ℝ → Field D → ℝ} {u v a g : ℕ → ℝ → Field D} {u₀ v₀ : Field D}

-- claim: P18-t3-3@1
/-- Theorem 3.3, PDF p. 13 and (4.27)–(4.30), pp. 19–20.
On each time subinterval starting at zero, prove finiteness of
the extended time integrals of Griffith energy and of the actual
one-dimensional Hausdorff measure of the supplied jump set. Obtain
lower semicontinuity of the energy from a bounded-sequence lower
bound and fixed-state comparison. Strong displacement convergence,
the spatial estimates and the representation by nonnegative bulk
and positive surface costs are inputs. The Hausdorff term uses the
outer nonnegative integral, without assuming a measurable crack path.
This does not construct the SBV jump set. -/
theorem integratedLength (hρ : 0 < ρ) (hb : ContinuousOn b (Icc 0 T))
    (hm : ∀ k, Trajectory.Motion ρ T b (P (horizon k)) (u k) (v k) (a k) (g k))
    (hu : ∀ k, u k 0 = u₀) (hv : ∀ k, v k 0 = v₀)
    (hlefm : ∀ k, P (horizon k) u₀ ≤ L)
    (x : ℝ → Field D) (r : ℕ → ℕ) (hr : StrictMono r)
    (hx : TendstoUniformlyOn (u ∘ r) x atTop (Icc 0 T))
    (G bulk : Field D → ℝ≥0∞) (jump : Field D → Set Plane) (Gc : ℝ) (hg : 0 < Gc)
    (hl : Gamma.BoundedLower (fun n y => ENNReal.ofReal (P (horizon n) y)) G)
    (hupper : ∀ y, G y < ⊤ → ∀ n, ENNReal.ofReal (P (horizon n) y) ≤ G y)
    (hc : ∀ t ∈ Icc 0 T, G (x t) = bulk (x t) + ENNReal.ofReal Gc * μH[1] (jump (x t))) :
    LowerSemicontinuous G ∧ ∃ M : ℝ, 0 < M ∧ ∀ t ∈ Icc 0 T,
      (∫⁻ s in Icc (0 : ℝ) t, G (x s)) ≤ ENNReal.ofReal M * ENNReal.ofReal t ∧
      (∫⁻ s in Icc (0 : ℝ) t, G (x s)) < ⊤ ∧
      (∫⁻ s in Icc (0 : ℝ) t, μH[1] (jump (x s))) < ⊤ := by
  obtain ⟨M, hM, he⟩ := uniformEnergy hρ hb hm hu hv hlefm
  refine ⟨hl.lsc hupper, M, hM, ?_⟩
  intro t ht
  have hpt (s : ℝ) (hs : s ∈ Icc 0 t) : G (x s) ≤ ENNReal.ofReal M :=
    Trajectory.potential_bound hρ he hr hx hl.lower (Icc_subset_Icc_right ht.2 hs)
  have hG : (∫⁻ s in Icc (0 : ℝ) t, G (x s)) ≤ ∫⁻ _s in Icc (0 : ℝ) t, ENNReal.ofReal M :=
    lintegral_mono_ae ((ae_restrict_mem measurableSet_Icc).mono hpt)
  rw [setLIntegral_const, Real.volume_Icc, sub_zero] at hG
  refine ⟨hG, hG.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top), ?_⟩
  have hne : ENNReal.ofReal Gc ≠ 0 := (ENNReal.ofReal_pos.mpr hg).ne'
  have hj : (∫⁻ s in Icc (0 : ℝ) t, μH[1] (jump (x s))) ≤
      ∫⁻ _s in Icc (0 : ℝ) t, ENNReal.ofReal M / ENNReal.ofReal Gc := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [ENNReal.le_div_iff_mul_le (Or.inl hne) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    apply le_trans _ (hpt s hs)
    rw [hc s (Icc_subset_Icc_right ht.2 hs)]
    exact le_add_self
  rw [setLIntegral_const, Real.volume_Icc, sub_zero] at hj
  exact hj.trans_lt (ENNReal.mul_lt_top (ENNReal.div_lt_top ENNReal.ofReal_ne_top hne)
    ENNReal.ofReal_lt_top)

#print axioms integratedLength

end NonLocalLib.Application.P18
