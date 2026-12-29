module
public import NonLocalLib.Kernel.TrajectoryWork
public import NonLocalLib.Kernel.InitialWorkBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Work estimate for a converging sequence of initial energies
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Trajectory
open scoped RealInnerProductSpace
open Set Filter Topology MeasureTheory
open scoped ENNReal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ρ T C L : ℝ} {b db u : ℝ → H} {p : ℕ → H → ℝ} {x w y q : ℕ → ℝ → H}
    {x₀ w₀ : H} {R : ℝ → ℝ} {G : ℝ → ℝ≥0∞}

theorem varying_initial (hρ : 0 < ρ)
    (hb : ∀ t ∈ Icc 0 T, HasDerivWithinAt b (db t) (Icc 0 T) t)
    (hd : ContinuousOn db (Icc 0 T))
    (hm : ∀ i, Motion ρ T b (p i) (x i) (w i) (y i) (q i))
    (he : ∀ i, ∀ t ∈ Icc 0 T, total ρ (p i) (x i) (w i) t ≤ C)
    (h₀ : ∀ n, x n 0 = x₀) (hv : ∀ n, w n 0 = w₀)
    (hi : Tendsto (fun n => p n x₀) atTop (𝓝 L))
    (hu : ∀ t ∈ Icc 0 T, Tendsto (fun n => x n t) atTop (𝓝 (u t)))
    (hl : ∀ t ∈ Icc 0 T, ∀ c < R t, ∀ᶠ n in atTop, c < p n (x n t))
    {z : Path T H} (hz : ∀ f : Path T H,
      Tendsto (fun n => ⟪sample (motion_continuous (hm n)).2, f⟫) atTop (𝓝 ⟪z, f⟫)) :
    ∀ᵐ t ∂time T, R t + ρ / 2 * ‖z t‖ ^ 2 - ⟪b t, u t⟫ ≤
      L + ρ / 2 * ‖w₀‖ ^ 2 - ⟪b 0, x₀⟫ - ∫ s in (0 : ℝ)..t, ⟪db s, u s⟫ := by
  let V := fun n => sample (motion_continuous (hm n)).2
  have hrep : ∀ᵐ t ∂time T, ∀ n, V n t = w n t :=
    ae_all_iff.mpr fun n => (path_mem (motion_continuous (hm n)).2).coeFn_toLp
  filter_upwards [WeakKinetic.frequent hz,hrep,ae_restrict_mem measurableSet_Icc] with t hk hr ht
  have hv' (c : ℝ) (hc : c < ‖z t‖ ^ 2) : ∃ᶠ n in atTop, c < ‖w n t‖ ^ 2 := by
    have h : ∃ᶠ n in atTop, c < ‖V n t‖ ^ 2 := hk c hc
    simpa only [hr] using h
  have hw := work_integral_limit hρ hd hm he h₀ hu ht
  have hinit := (hi.add_const (ρ / 2 * ‖w₀‖ ^ 2)).sub_const ⟪b 0, x₀⟫
  have ha := (hinit.sub hw).add
    ((tendsto_const_nhds (x := b t)).inner (𝕜 := ℝ) (hu t ht))
  rw [sub_le_iff_le_add]
  refine threshold_work hρ ?_ (hl t ht) hv' ha
  intro n
  have h := (hm n).work_balance hb hd ht
  rw [total,total,h₀,hv] at h
  exact (sub_eq_iff_eq_add.mp h).le

theorem below_liminf {g : ℝ≥0∞} {v : ℕ → ℝ} (h : g ≤ liminf (fun n => ENNReal.ofReal (v n)) atTop)
    (hv : ∀ n, 0 ≤ v n) : ∀ c < g.toReal, ∀ᶠ n in atTop, c < v n := by
  intro c hc
  by_cases h₀ : c < 0
  · exact Eventually.of_forall fun n => h₀.trans_le (hv n)
  have hg : ENNReal.ofReal c < g := by
    by_contra! hg'
    have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hg'
    rw [ENNReal.toReal_ofReal (le_of_not_gt h₀)] at h'
    exact hc.not_ge h'
  filter_upwards [eventually_lt_of_lt_liminf (hg.trans_le h)] with n hn
  exact lt_of_not_ge fun he => hn.not_ge (ENNReal.ofReal_le_ofReal he)

#print axioms varying_initial
#print axioms below_liminf

end NonLocalLib.Kernel.Trajectory
