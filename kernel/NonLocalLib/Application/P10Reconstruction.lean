module

public import NonLocalLib.Kernel.SecondOrder
public import NonLocalLib.Kernel.Convergence
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open Set Filter Topology MeasureTheory NonLocalLib.Kernel
open NonLocalLib.Kernel.LinearEvolution NonLocalLib.Kernel.SecondOrder

namespace NonLocalLib.Application.P10Reconstruction

set_option maxHeartbeats 600000

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {A : ℕ → X →L[ℝ] X} {B : Y →L[ℝ] Y} {T t L C : ℝ}

/-- A pointwise load limit suffices, even when the propagator depends on the
index. The limit at each fixed time follows by dominated convergence. -/
theorem vanishingResponse [CompleteSpace X] {D e : ℕ → ℝ → X}
    (ha : ∀ n, ‖A n‖ ≤ L)
    (he : ∀ n, Solves (A n) (D n) 0 T (e n))
    (hc : ∀ n, ContinuousOn (D n) (Icc 0 T))
    (hb : ∀ n, ∀ s ∈ Icc 0 T, ‖D n s‖ ≤ C)
    (hl : ∀ s ∈ Icc 0 T, Tendsto (fun n => D n s) atTop (𝓝 0))
    (ht : t ∈ Icc 0 T) :
    Tendsto (fun n => e n t) atTop (𝓝 0) := by
  let f := fun n s => prop (A n) (t - s) (D n s)
  have hsub (s : ℝ) (hs : s ∈ uIoc 0 t) : s ∈ Icc 0 T ∧ 0 ≤ t-s := by
    rw [uIoc_of_le ht.1] at hs
    exact ⟨⟨hs.1.le, hs.2.trans ht.2⟩, sub_nonneg.mpr hs.2⟩
  have hf (n : ℕ) (s : ℝ) (hs : s ∈ uIoc 0 t) :
      ‖f n s‖ ≤ Real.exp (L*t) * ‖D n s‖ := by
    obtain ⟨h, hts⟩ := hsub s hs
    refine (prop_bound (ha n) hts _).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr ?_) (norm_nonneg _))
    exact mul_le_mul_of_nonneg_left (sub_le_self _ h.1) ((norm_nonneg _).trans (ha n))
  have hi : Tendsto (fun n => ∫ s in (0:ℝ)..t, f n s) atTop
      (𝓝 (∫ _ in (0:ℝ)..t, (0 : X))) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => Real.exp (L*t)*C)
    · refine Eventually.of_forall fun n => ?_
      have hcont : Continuous (fun s => prop (A n) (t-s)) :=
        (prop_continuous _).comp (continuous_const.sub continuous_id)
      exact (hcont.continuousOn.clm_apply
        ((hc n).mono (fun s hs => (hsub s hs).1))).aestronglyMeasurable measurableSet_uIoc
    · exact Eventually.of_forall fun n => Eventually.of_forall fun s hs =>
        (hf n s hs).trans (mul_le_mul_of_nonneg_left (hb n s (hsub s hs).1)
          (Real.exp_pos _).le)
    · exact intervalIntegrable_const
    · refine Eventually.of_forall fun s hs => squeeze_zero_norm (fun n => hf n s hs) ?_
      simpa using ((hl s (hsub s hs).1).norm.const_mul (Real.exp (L*t)))
  simp only [intervalIntegral.integral_zero] at hi
  refine hi.congr' (Eventually.of_forall fun n => ?_)
  change _ = e n t
  rw [(he n).eq_response (hc n) ht, duhamel _ (hc n) _ ht, map_zero, zero_add]

variable {R : ℕ → Y →L[ℝ] X} {x y : Y} {u v b : ℝ → Y} {U V : ℕ → ℝ → X}

/-- The family of defects along a continuous trajectory is uniformly bounded. -/
theorem uniformDefect (ha : ∀ n, ‖A n‖ ≤ L) (hr : ∀ n, ‖R n‖ ≤ C)
    (B : Y →L[ℝ] Y) (hu : ContinuousOn u (Icc 0 T)) :
    ∃ K : ℝ, ∀ n, ∀ s ∈ Icc 0 T, ‖A n (R n (u s)) - R n (B (u s))‖ ≤ K := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  obtain ⟨N, hN⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (B.continuous.comp_continuousOn hu)
  have hL := (norm_nonneg _).trans (ha 0)
  have hC := (norm_nonneg _).trans (hr 0)
  refine ⟨L * (C * M) + C * N, fun n s hs => (norm_sub_le _ _).trans
    (add_le_add ?_ ?_)⟩
  · exact ((A n).le_of_opNorm_le (ha n) _).trans (mul_le_mul_of_nonneg_left
      (((R n).le_of_opNorm_le (hr n) _).trans
        (mul_le_mul_of_nonneg_left (hM s hs) hC)) hL)
  · exact ((R n).le_of_opNorm_le (hr n) _).trans (mul_le_mul_of_nonneg_left (hN s hs) hC)

variable [CompleteSpace X]

-- claim: P10-t3-3@1
/-- Theorem 3.3, (3.7)–(3.8). For a sequence of bounded diagonal
reconstructions R from the periodic state space into the microscopic space,
derive the error equation and prove strong convergence at each time.
The pointwise commutator limit is required only on fixed states.
Proving it for the convolution in (3.1) is a separate spatial step. -/
theorem firstReconstruction (ha : ∀ n, ‖A n‖ ≤ L) (hr : ∀ n, ‖R n‖ ≤ C)
    (hD : ∀ z, Tendsto (fun n => A n (R n z) - R n (B z)) atTop (𝓝 0))
    (hu : Solves B b x T u) (hU : ∀ n, Solves (A n) (R n ∘ b) (R n x) T (U n))
    (ht : t ∈ Icc 0 T) :
    Tendsto (fun n => ‖U n t - R n (u t)‖) atTop (𝓝 0) := by
  let D := fun n s => A n (R n (u s)) - R n (B (u s))
  let e := fun n => U n - (R n) ∘ u
  have hc : ContinuousOn u (Icc 0 T) := fun s hs => (hu.2 s hs).continuousWithinAt
  obtain ⟨K,hK⟩ := uniformDefect ha hr B hc
  have he (n : ℕ) : Solves (A n) (D n) 0 T (e n) := by
    refine ⟨by simp only [e, Pi.sub_apply, Function.comp_apply, (hU n).1, hu.1, sub_self], fun s hs => ?_⟩
    have h := ((hU n).2 s hs).sub
      ((R n).hasFDerivAt.comp_hasDerivWithinAt s (hu.2 s hs))
    convert h using 1
    simp only [e, D, Pi.sub_apply, Function.comp_apply, map_add, map_sub]
    abel
  have hd (n : ℕ) : ContinuousOn (D n) (Icc 0 T) :=
    ((A n).continuous.comp_continuousOn ((R n).continuous.comp_continuousOn hc)).sub
      ((R n).continuous.comp_continuousOn (B.continuous.comp_continuousOn hc))
  simpa only [e, Pi.sub_apply, Function.comp_apply, norm_zero] using (vanishingResponse ha he hd hK (fun s _ => hD (u s)) ht).norm
#print axioms firstReconstruction

-- claim: P10-t4-10@1
/-- Theorem 4.10, (4.9). Take the microscopic and limiting accelerations
after division by density, with the same reconstruction on loads and data.
Pass a strong pointwise force defect through the block propagator.
The conclusion also controls the velocity. This leaves the spatial
consistency for actual two-scale coefficients, including Lemma 4.11, open. -/
theorem secondReconstruction (ha : ∀ n, ‖A n‖ ≤ L) (hr : ∀ n, ‖R n‖ ≤ C)
    (hD : ∀ z, Tendsto (fun n => A n (R n z) - R n (B z)) atTop (𝓝 0))
    (hu : System B 0 b x y T u v)
    (hU : ∀ n, System (A n) 0 (R n ∘ b) (R n x) (R n y) T (U n) (V n))
    (ht : t ∈ Icc 0 T) :
    Tendsto (fun n => max ‖U n t - R n (u t)‖ ‖V n t - R n (v t)‖) atTop (𝓝 0) := by
  let D := fun n s => A n (R n (u s)) - R n (B (u s))
  let e := fun n => U n - (R n) ∘ u
  let w := fun n => V n - (R n) ∘ v
  have hc := hu.continuous_position
  obtain ⟨K,hK⟩ := uniformDefect ha hr B hc
  have he (n : ℕ) : System (A n) 0 (D n) 0 0 T (e n) (w n) := by
    refine ⟨by simp only [e, Pi.sub_apply, Function.comp_apply, (hU n).position, hu.position, sub_self],
      by simp only [w, Pi.sub_apply, Function.comp_apply, (hU n).velocity, hu.velocity, sub_self], fun s hs => ?_, fun s hs => ?_⟩
    · have h := ((hU n).first s hs).sub
        ((R n).hasFDerivAt.comp_hasDerivWithinAt s (hu.first s hs))
      simpa only [Pi.zero_apply, add_zero, e, w, Pi.sub_apply, Function.comp_apply] using h
    · have h := ((hU n).second s hs).sub
        ((R n).hasFDerivAt.comp_hasDerivWithinAt s (hu.second s hs))
      convert h using 1
      simp only [e, D, Pi.sub_apply, Function.comp_apply, map_add, map_sub]
      abel
  have hd (n : ℕ) : ContinuousOn (D n) (Icc 0 T) :=
    ((A n).continuous.comp_continuousOn ((R n).continuous.comp_continuousOn hc)).sub
      ((R n).continuous.comp_continuousOn (B.continuous.comp_continuousOn hc))
  have hmax (n : ℕ) (s : ℝ) (hs : s ∈ Icc 0 T) : ‖((0 : X), D n s)‖ ≤ K := by
    rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
    exact hK n s hs
  have hlim := vanishingResponse (fun n => block_norm (ha n)) (fun n => (he n).pair)
      (fun n => continuousOn_const.prodMk (hd n)) hmax
      (fun s _ => (tendsto_const_nhds (x := (0 : X))).prodMk_nhds (hD (u s))) ht
  simpa only [norm_zero, Prod.norm_def, e, w, max_self, Pi.sub_apply, Function.comp_apply, Prod.fst_zero, Prod.snd_zero] using hlim.norm
#print axioms secondReconstruction

-- claim: P10-t1-1@1
/-- Theorem 1.1, strong approximation for (1.1). G is the microscopic
convolution, H its cell-average counterpart, M the mass multiplier and Q
multiplication by the oscillating coefficient. When evaluation commutes
with both multipliers, strong consistency is needed only for G on fixed
periodic fields. The oscillatory convolution limit and the two-scale weak
limit are external to this implication. -/
theorem convection {G M : X →L[ℝ] X} {H N Q : Y →L[ℝ] Y} {q : ℕ → X →L[ℝ] X}
    (ha : ∀ n, ‖(G - M).comp (q n)‖ ≤ L) (hr : ∀ n, ‖R n‖ ≤ C)
    (hm : ∀ n z, M (R n z) = R n (N z))
    (hq : ∀ n z, q n (R n z) = R n (Q z))
    (hg : ∀ z, Tendsto (fun n => G (R n z) - R n (H z)) atTop (𝓝 0))
    (hu : Solves ((H - N).comp Q) 0 x T u)
    (hU : ∀ n, Solves ((G - M).comp (q n)) 0 (R n x) T (U n))
    (ht : t ∈ Icc 0 T) :
    Tendsto (fun n => ‖U n t - R n (u t)‖) atTop (𝓝 0) := by
  apply firstReconstruction ha hr _ hu _ ht
  · intro z
    change Tendsto (fun n => G (q n (R n z)) - M (q n (R n z)) -
      R n (H (Q z) - N (Q z))) atTop (𝓝 0)
    simp only [hq, hm, map_sub, sub_sub_sub_cancel_right]
    exact hg (Q z)
  · intro n
    have hz : R n ∘ (0 : ℝ → Y) = 0 := by funext; simp
    rw [hz]
    exact hU n
#print axioms convection

end NonLocalLib.Application.P10Reconstruction
