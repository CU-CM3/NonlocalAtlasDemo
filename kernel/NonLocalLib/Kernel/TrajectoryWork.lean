module

public import NonLocalLib.Kernel.TrajectoryWeak
public import NonLocalLib.Kernel.WeakKinetic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Mechanical work inequality of a weak velocity limit

The kinetic term needs an upper limit along some indices at almost
every time. The potential term has a lower bound along every tail.
Combining them avoids a pointwise convergence assumption on velocity.
-/

public section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace

namespace NonLocalLib.Kernel.Trajectory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ρ T C L : ℝ} {b db u : ℝ → H} {p : ℕ → H → ℝ} {x w y q : ℕ → ℝ → H}
    {x₀ w₀ : H}

/-- A frequent kinetic threshold and an eventual potential threshold
can always be tested at the same index. -/
theorem threshold_work {P V A : ℕ → ℝ} {g k a : ℝ} (hρ : 0 < ρ)
    (he : ∀ n, P n + ρ / 2 * V n ≤ A n)
    (hp : ∀ c < g, ∀ᶠ n in atTop, c < P n)
    (hv : ∀ c < k, ∃ᶠ n in atTop, c < V n)
    (ha : Tendsto A atTop (𝓝 a)) : g + ρ / 2 * k ≤ a := by
  by_contra! h
  obtain ⟨d, hd, hd'⟩ := exists_between
    (show (a - g) / (ρ / 2) < k from (div_lt_iff₀ (half_pos hρ)).mpr (by nlinarith))
  have hl := (div_lt_iff₀ (half_pos hρ)).mp hd
  obtain ⟨c, hc, hc'⟩ := exists_between (show a - ρ / 2 * d < g by nlinarith)
  have hu := ha.eventually (gt_mem_nhds (show a < c + ρ / 2 * d by linarith))
  obtain ⟨n, hn, hn', hn''⟩ := ((hv d hd').and_eventually ((hp c hc').and hu)).exists
  change A n < c + ρ / 2 * d at hn''
  have hv' := mul_lt_mul_of_pos_left hn (half_pos hρ)
  linarith [he n]

theorem work_integral_limit (hρ : 0 < ρ) (hd : ContinuousOn db (Icc 0 T))
    (hm : ∀ i, Motion ρ T b (p i) (x i) (w i) (y i) (q i))
    (he : ∀ i, ∀ t ∈ Icc 0 T, total ρ (p i) (x i) (w i) t ≤ C)
    (h₀ : ∀ n, x n 0 = x₀)
    (hu : ∀ t ∈ Icc 0 T, Tendsto (fun n => x n t) atTop (𝓝 (u t)))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    Tendsto (fun n => ∫ s in (0 : ℝ)..t, ⟪db s, x n s⟫) atTop
      (𝓝 (∫ s in (0 : ℝ)..t, ⟪db s, u s⟫)) := by
  simp only [intervalIntegral.integral_of_le ht.1, ← integral_Icc_eq_integral_Ioc]
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  let K := ‖x₀‖ + √(2 * C / ρ) * t
  refine tendsto_integral_of_dominated_convergence (fun s => ‖db s‖ * K)
    ?_ ((hd.mono hsub).norm.integrableOn_Icc.mul_const _) ?_ ?_
  · intro n
    exact ((hd.inner (motion_continuous (hm n)).1).mono hsub).aestronglyMeasurable_of_isCompact
      isCompact_Icc measurableSet_Icc
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hz : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
    have h := (hm n).time_bound hρ (he n) hz (hsub hs)
    rw [h₀, sub_zero, abs_of_nonneg hs.1] at h
    have hb := (norm_sub_norm_le (x n s) x₀).trans
      (h.trans (mul_le_mul_of_nonneg_left hs.2 (Real.sqrt_nonneg _)))
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (show ‖x n s‖ ≤ K by unfold K; linarith) (norm_nonneg _))
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact tendsto_const_nhds.inner (hu s (hsub hs))

/-- The limit z is characterized by weak convergence in Bochner L².
No velocity convergence at a prescribed time is used. -/
theorem limit_work (hρ : 0 < ρ)
    (hb : ∀ t ∈ Icc 0 T, HasDerivWithinAt b (db t) (Icc 0 T) t)
    (hd : ContinuousOn db (Icc 0 T))
    (hm : ∀ i, Motion ρ T b (p i) (x i) (w i) (y i) (q i))
    (he : ∀ i, ∀ t ∈ Icc 0 T, total ρ (p i) (x i) (w i) t ≤ C)
    (h₀ : ∀ n, x n 0 = x₀) (hv : ∀ n, w n 0 = w₀) (hi : ∀ n, p n x₀ ≤ L)
    (hu : ∀ t ∈ Icc 0 T, Tendsto (fun n => x n t) atTop (𝓝 (u t)))
    (G : H → ℝ)
    (hl : ∀ t ∈ Icc 0 T, ∀ c < G (u t), ∀ᶠ n in atTop, c < p n (x n t))
    {z : Path T H} (hz : ∀ f : Path T H,
      Tendsto (fun n => ⟪sample (motion_continuous (hm n)).2, f⟫) atTop (𝓝 ⟪z, f⟫)) :
    ∀ᵐ t ∂time T, G (u t) + ρ / 2 * ‖z t‖ ^ 2 - ⟪b t, u t⟫ ≤
      L + ρ / 2 * ‖w₀‖ ^ 2 - ⟪b 0, x₀⟫ - ∫ s in (0 : ℝ)..t, ⟪db s, u s⟫ := by
  let V := fun n => sample (motion_continuous (hm n)).2
  have hrep : ∀ᵐ t ∂time T, ∀ n, V n t = w n t :=
    ae_all_iff.mpr fun n => (path_mem (motion_continuous (hm n)).2).coeFn_toLp
  filter_upwards [WeakKinetic.frequent hz, hrep, ae_restrict_mem measurableSet_Icc] with t hk hr ht
  have hv' (c : ℝ) (hc : c < ‖z t‖ ^ 2) : ∃ᶠ n in atTop, c < ‖w n t‖ ^ 2 := by
    have h : ∃ᶠ n in atTop, c < ‖V n t‖ ^ 2 := hk c hc
    simpa only [hr] using h
  let A := L + ρ / 2 * ‖w₀‖ ^ 2 - ⟪b 0, x₀⟫
  have hw := work_integral_limit hρ hd hm he h₀ hu ht
  have ha := ((tendsto_const_nhds (x := A)).sub hw).add
    ((tendsto_const_nhds (x := b t)).inner (𝕜 := ℝ) (hu t ht))
  rw [sub_le_iff_le_add]
  refine threshold_work hρ ?_ (hl t ht) hv' ha
  intro n
  have h := (hm n).work_balance hb hd ht
  rw [total, total, h₀, hv] at h
  unfold A
  linarith [hi n]

end NonLocalLib.Kernel.Trajectory
