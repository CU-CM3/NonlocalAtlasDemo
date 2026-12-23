module

public import Applications.S02Reflection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# S02, Proposition 7 · one-sided limits from local monotonicity

The hypotheses outside the smaller interval are just the two sign conditions.
The reflected comparison works for the full power kernel up to the horizon.
-/

public section
namespace Applications.S02.Interface
open MeasureTheory Set Real Filter Topology NonlocalKernel.Smoothing

-- claim: S02-proposition-7@1
/-- Proposition 7, (4.7), pp. 1913–1914. In the integrable range an isolated
increasing interface has the two stated one-sided limits and their stated
difference. Monotonicity is required only on the open δ-neighborhood.
The sign intervals extend to 2δ. The steady equation is pointwise. -/
theorem jump_amplitude {α δ ε a B : ℝ} {u : ℝ → ℝ}
    (ha : 0 ≤ α) (ha' : α < 1) (hd : 0 < δ)
    (hu : Measurable u) (hb : ∀ y, |u y| ≤ B)
    (cross : Crossing u a δ) (h0 : u a = 0)
    (hm : ε ^ 2 * (∫ t, density α δ t) < 1)
    (he : ∀ x, steady (density α δ) u ε x) :
    let D := 1 - ε ^ 2 * (∫ s, density α δ s)
    Tendsto u (𝓝[>] a) (𝓝 (√D)) ∧ Tendsto u (𝓝[<] a) (𝓝 (-√D)) ∧
    Tendsto (fun t => u (a+t) - u (a-t)) (𝓝[>] 0) (𝓝 (2*√D)) ∧
    ¬ContinuousAt u a := by
  let D := 1 - ε ^ 2 * (∫ s, density α δ s)
  let F := fun x => ε ^ 2 * average (density α δ) u x
  have bound : ∀ᵐ y ∂volume, ‖u y‖ ≤ B := .of_forall fun y => by
    simpa only [Real.norm_eq_abs] using hb y
  have hi := density_integrable ha' hd
  have hD : 0 < D := sub_pos.mpr hm
  have eq (x : ℝ) : u x ^ 3 - D * u x = F x := by
    unfold D F
    linarith only [physical hi hu.aestronglyMeasurable bound x (he x)]
  have hF : Continuous F := continuous_const.mul
    (continuous_average hi (density_continuous _ _) hu.aestronglyMeasurable bound)
  have hZ : F a = 0 := by rw [← eq, h0]; ring
  have ht := hF.tendsto a
  rw [hZ] at ht
  have le {x y : ℝ} (h : x ≤ a) (h' : a ≤ y) (w : y-x < δ) : F x ≤ F y :=
    mul_le_mul_of_nonneg_left (average_sign ha ha' hd cross hu hb h h' w) (sq_nonneg _)
  have hR : Tendsto u (𝓝[>] a) (𝓝 (√D)) := by
    apply positiveBranch hD (ht.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show a < a + δ by linarith))] with x hx hx'
    have hax : a < x := hx
    have hxa : x < a + δ := hx'
    exact ⟨cross.right _ ⟨hax,by linarith⟩, hZ.symm.trans_le (le le_rfl hax.le (by linarith)), eq x⟩
  have hL : Tendsto (fun x => -u x) (𝓝[<] a) (𝓝 (√D)) := by
    have hl := (ht.mono_left (nhdsWithin_le_nhds (s := Iio a))).neg
    rw [neg_zero] at hl
    apply positiveBranch hD hl
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show a - δ < a by linarith))] with x hx hx'
    have hxa : x < a := hx
    have hax : a - δ < x := hx'
    exact ⟨neg_pos.mpr (cross.left _ ⟨by linarith,hxa⟩),
      neg_nonneg.mpr ((le hxa.le le_rfl (by linarith)).trans_eq hZ), by linarith only [eq x]⟩
  have left : Tendsto u (𝓝[<] a) (𝓝 (-√D)) := by simpa using hL.neg
  refine ⟨hR,left,?_,?_⟩
  · have plus : Tendsto (fun t : ℝ => a+t) (𝓝[>] 0) (𝓝[>] a) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · simpa only [add_zero, id_eq] using (tendsto_const_nhds (x := a)).add
          (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0)))
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact lt_add_of_pos_right a (show 0 < t from ht)
    have minus : Tendsto (fun t : ℝ => a-t) (𝓝[>] 0) (𝓝[<] a) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · simpa only [sub_zero, id_eq] using (tendsto_const_nhds (x := a)).sub
          (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0)))
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact sub_lt_self a (show 0 < t from ht)
    rw [two_mul, ← sub_neg_eq_add]
    exact (hR.comp plus).sub (left.comp minus)
  · intro hc
    have eqn := tendsto_nhds_unique hR (hc.tendsto.mono_left nhdsWithin_le_nhds)
    exact (Real.sqrt_pos.mpr hD).ne' (eqn.trans h0)

#print axioms jump_amplitude

end Applications.S02.Interface
