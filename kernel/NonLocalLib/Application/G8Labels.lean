module

public import NonLocalLib.Application.G8Annular
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From the annular comparison to the power estimate at all labels

Calder and Slepčev, arXiv:1810.04351v2, Theorem 2.10 on pp. 12–13.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Barrier
open Real Module Filter Metric Topology
open scoped Gradient
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {x y : E} {ρ : E → ℝ}

open Set
variable {u W : E → ℝ}

def weight (ρ : E → ℝ) (y : E) (b a : ℝ) (z : E) : ℝ :=
  ρ z ^ 2 * (1 + (b / ‖z - y‖) ^ a)

def current (W u : E → ℝ) (z : E) : E := W z • ∇ u z

theorem represents_current (hw : 0 < W x) (hd : DifferentiableAt ℝ u x) :
    Represents W u (current W u) x := by
  refine ⟨hw,hd,fun v => ?_⟩
  rw [current,real_inner_smul_right, real_inner_comm]
  have h := hd.hasGradientAt.hasFDerivAt.fderiv
  exact congrArg (fun L : E →L[ℝ] ℝ => W x * L v) h.symm

/-- The classical equation away from the label on the annulus where (11)
applies, with constant data on the hole. No condition at the outer
sphere is built into this predicate. -/
def Punctured (W u : E → ℝ) (y : E) (g ε R : ℝ) : Prop :=
  ContinuousOn u (annulus y ε R) ∧
  (∀ z, ‖z-y‖ = ε → u z = g) ∧
  ∀ z, ε < ‖z-y‖ → ‖z-y‖ < R →
    DifferentiableAt ℝ u z ∧ DifferentiableAt ℝ (current W u) z ∧
      div (current W u) z = 0

theorem smaller {g ε R c : ℝ} (hu : Punctured W u y g ε R) (hle : c ≤ R) :
    Punctured W u y g ε c := by
  refine ⟨hu.1.mono (fun _ h => ⟨h.1,h.2.trans hle⟩),hu.2.1,?_⟩
  exact fun z h₁ h₂ => hu.2.2 z h₁ (h₂.trans_le hle)

theorem compare_power {a b β c g ε C : ℝ} (hβ : 0 < β) (hε : 0 < ε) (hC : 0 < C)
    (hu : Punctured (weight ρ y b a) u y g ε c)
    (hw : ∀ z, 0 < ‖z-y‖ → ‖z-y‖ ≤ c →
      0 < weight ρ y b a z ∧ div (flux ρ y b a β) z < 0)
    (hout : ∀ z, ‖z-y‖ = c → |u z - g| ≤ C * c ^ β)
    (hx : x ∈ annulus y ε c) : |u x - g| ≤ C * ‖x-y‖ ^ β := by
  refine comparison (W := weight ρ y b a) (F := current (weight ρ y b a) u)
    (V := flux ρ y b a β) (w := fun z => ‖z-y‖ ^ β) hu.1
    (((continuous_id.sub continuous_const).norm.rpow_const (fun _ => Or.inr hβ.le)).continuousOn)
    hC ?_ ?_ ?_ hx
  · intro z hz
    rw [hu.2.1 z hz, sub_self,abs_zero]
    positivity
  · intro z hz
    rw [hz]
    exact hout z hz
  intro z hi ho
  obtain ⟨hd,hf,h₀⟩ := hu.2.2 z hi ho
  have hp := hε.trans hi
  obtain ⟨hw',hn⟩ := hw z hp ho.le
  have hz : z ≠ y := sub_ne_zero.mp (norm_pos_iff.mp hp)
  exact ⟨represents_current hw' hd,hf,h₀,represents_current hw' (power_diff β hz).differentiableAt,hn⟩

theorem positive_radius {a b β R : ℝ} (hb : 0 < b) (ha : 0 ≤ a)
    (hβ : 0 < β) (hlt : β < a+2-finrank ℝ E)
    (hc : ContDiffAt ℝ 1 ρ y) (hp : 0 < ρ y) (hR : 0 < R) :
    ∃ c > 0, c ≤ R ∧ ∀ z, 0 < ‖z-y‖ → ‖z-y‖ ≤ c →
      0 < weight ρ y b a z ∧ div (flux ρ y b a β) z < 0 := by
  obtain ⟨r,hr,hh⟩ := barrier hb ha hβ hlt hc hp
  obtain ⟨d,hd,hd'⟩ := Metric.mem_nhds_iff.mp (hc.continuousAt.eventually (lt_mem_nhds hp))
  refine ⟨min R (min r (d / 2)), by positivity, min_le_left _ _, ?_⟩
  intro z hz hle
  have h := le_trans hle (min_le_right _ _)
  have hzρ : 0 < ρ z := hd' (show z ∈ ball y d by
    rw [mem_ball, dist_eq_norm]
    linarith [le_trans h (min_le_right _ _)])
  refine ⟨?_,(hh z hz (le_trans h (min_le_left _ _))).2⟩
  unfold weight
  positivity

-- claim: G8-t2-10@2
/-- Equation (45) on a fixed neighborhood of a label, for classical
solutions of (41) with a uniform bound from (44). The constant is
chosen before the hole radius and solution. Both signs are proved.
Existence and compactness of the approximants are separate issues. -/
theorem uniform_estimate {a b β R M : ℝ} (hb : 0 < b) (ha : 0 ≤ a)
    (hβ : 0 < β) (hlt : β < a+2-finrank ℝ E)
    (hc : ContDiffAt ℝ 1 ρ y) (hp : 0 < ρ y) (hR : 0 < R) (hM : 0 ≤ M) :
    ∃ C > 0, ∀ (ε g : ℝ) (u : E → ℝ), 0 < ε →
      Punctured (weight ρ y b a) u y g ε R →
      (∀ z ∈ annulus y ε R, |u z - g| ≤ M) →
      ∀ z ∈ annulus y ε R, |u z - g| ≤ C * ‖z-y‖ ^ β := by
  obtain ⟨c,hc',hle,h⟩ := positive_radius hb ha hβ hlt hc hp hR
  let C := (M + 1) / c ^ β
  have hC : 0 < C := by unfold C; positivity
  have hm : M ≤ C * c ^ β := by
    unfold C
    rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hc' β).ne']
    linarith
  refine ⟨C,hC,?_⟩
  intro ε g u hε hu huM z hz
  rcases le_total ‖z-y‖ c with hl|hl
  · refine compare_power hβ hε hC (smaller hu hle) h ?_ (x:=z) ⟨hz.1,hl⟩
    intro v hv
    exact (huM v ⟨(hz.1.trans hl).trans_eq hv.symm, hv.le.trans hle⟩).trans hm
  exact (huM z hz).trans (hm.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hc'.le hl hβ.le) hC.le))

#print axioms uniform_estimate

variable {Ω : Set E} {a b β R M g : ℝ} {ε : ℕ → ℝ} {U : ℕ → E → ℝ}

/-- The label value is set by extension. Convergence is needed only
off the label, where a fixed point eventually misses the shrinking hole. -/
theorem pass_to_limit (hb : 0 < b) (ha : 0 ≤ a)
    (hβ : 0 < β) (hlt : β < a+2-finrank ℝ E)
    (hc : ContDiffAt ℝ 1 ρ y) (hp : 0 < ρ y) (hR : 0 < R) (hM : 0 ≤ M)
    (hε : Tendsto ε atTop (𝓝 0))
    (hu : ∀ᶠ n in atTop, 0 < ε n ∧ Punctured (weight ρ y b a) (U n) y g (ε n) R ∧
      ∀ z ∈ annulus y (ε n) R, |U n z - g| ≤ M)
    (hy : u y = g)
    (hlim : ∀ z ∈ Ω, z ≠ y → ‖z-y‖ ≤ R → Tendsto (fun n => U n z) atTop (𝓝 (u z)))
    (hfar : ∀ z ∈ Ω, R < ‖z-y‖ → |u z - g| ≤ M) :
    ∃ C > 0, ∀ z ∈ Ω, |u z - u y| ≤ C * ‖z-y‖ ^ β := by
  obtain ⟨K,hK,H⟩ := uniform_estimate hb ha hβ hlt hc hp hR hM
  let C := max K (M / R ^ β)
  have hC : 0 < C := hK.trans_le (le_max_left _ _)
  refine ⟨C,hC,?_⟩
  intro z hz
  rw [hy]
  by_cases he : z = y
  · rw [he,hy, sub_self,abs_zero]
    positivity
  have hr : 0 < ‖z-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  rcases le_or_gt ‖z-y‖ R with hnear|hgt
  · refine le_of_tendsto ((hlim z hz he hnear).sub_const g).abs ?_
    filter_upwards [hu, hε.eventually (gt_mem_nhds hr)] with n hn hn'
    exact (H (ε n) g (U n) hn.1 hn.2.1 hn.2.2 z ⟨hn'.le,hnear⟩).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hr.le _))
  exact (hfar z hz hgt).trans
    (((div_le_iff₀ (Real.rpow_pos_of_pos hR β)).mp
      (show M / R ^ β ≤ C from le_max_right _ _)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hR.le hgt.le hβ.le) hC.le))

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem continuous_at_label {C : ℝ} (hβ : 0 < β)
    (h : ∀ z ∈ Ω, |u z - u y| ≤ C * ‖z-y‖ ^ β) : ContinuousWithinAt u Ω y := by
  have hd : ContinuousAt (fun z : E => C * ‖z-y‖ ^ β) y :=
    continuousAt_const.mul
      ((continuousAt_id.sub continuousAt_const).norm.rpow_const (.inr hβ.le))
  have ht : Tendsto (fun z : E => C * ‖z-y‖ ^ β) (𝓝[Ω] y) (𝓝 0) := by
    simpa only [sub_self,norm_zero,Real.zero_rpow hβ.ne',mul_zero]
      using hd.tendsto.mono_left (nhdsWithin_le_nhds (s := Ω))
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro r hr
  filter_upwards [self_mem_nhdsWithin, ht.eventually (gt_mem_nhds hr)] with z hz hz'
  rw [Real.dist_eq]
  exact (h z hz).trans_lt hz'

variable {ι : Type*} [Fintype ι] {p : ι → E}

omit [Fintype ι] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem misses_holes (sep : ∀ i j, i ≠ j → 2 * R < ‖p i - p j‖)
    {r : ℝ} (hr : r ≤ R) (i : ι) (hx : x ∈ annulus (p i) r R) :
    ∀ j, r ≤ ‖x - p j‖ := by
  intro j
  by_cases hij : i = j
  · exact hij ▸ hx.1
  have ht := dist_triangle (p i) x (p j)
  rw [dist_comm (p i) x] at ht
  simp only [dist_eq_norm] at ht
  linarith [hx.2, sep i j hij]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem misses_eventually (hε : Tendsto ε atTop (𝓝 0)) (hx : x ∉ range p) :
    ∀ᶠ n in atTop, ∀ i, ε n ≤ ‖x - p i‖ := by
  rw [Filter.eventually_all]
  intro i
  have h : x ≠ p i := fun e => hx ⟨i,e.symm⟩
  have hr : 0 < ‖x - p i‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  exact (hε.eventually (gt_mem_nhds hr)).mono fun _ hlt => hlt.le

-- claim: G8-t2-10@2
/-- The passage from (41) and (44) to (40) for finitely many labels.
Given classical approximants satisfying the local equation and a single
uniform bound on the perforated domain, their pointwise limit off the
labels extends continuously at every label, with a common constant in
(40). The compactness and identification of this limit as the weak
solution, and Schauder regularity off the labels, are not assumed proved. -/
theorem limit_at_labels {g : ι → ℝ}
    (hb : 0 < b) (ha : 0 ≤ a) (hβ : 0 < β) (hlt : β < a+2-finrank ℝ E)
    (hc : ∀ i, ContDiffAt ℝ 1 ρ (p i)) (hp : ∀ i, 0 < ρ (p i))
    (hR : 0 < R) (hΩ : ∀ i, closedBall (p i) R ⊆ Ω)
    (sep : ∀ i j, i ≠ j → 2 * R < ‖p i - p j‖)
    (hM : 0 ≤ M) (hg : ∀ i, |g i| ≤ M) (he : ∀ᶠ n in atTop, 0 < ε n)
    (hε : Tendsto ε atTop (𝓝 0))
    (hu : ∀ i, ∀ᶠ n in atTop, Punctured (weight ρ (p i) b a) (U n) (p i) (g i) (ε n) R)
    (hU : ∀ᶠ n in atTop, ∀ z ∈ Ω, (∀ i, ε n ≤ ‖z-p i‖) → |U n z| ≤ M)
    (hy : ∀ i, u (p i) = g i)
    (hlim : ∀ z ∈ Ω, z ∉ range p → Tendsto (fun n => U n z) atTop (𝓝 (u z))) :
    (∃ C > 0, ∀ i, ∀ z ∈ Ω, |u z - u (p i)| ≤ C * ‖z-p i‖ ^ β) ∧
      ∀ i, ContinuousWithinAt u Ω (p i) := by
  have huM (z : E) (hz : z ∈ Ω) : |u z| ≤ M := by
    by_cases h : z ∈ range p
    · obtain ⟨i,rfl⟩ := h
      rw [hy]
      exact hg _
    apply le_of_tendsto (hlim z hz h).abs
    filter_upwards [hU,misses_eventually hε h] with n hn he' using hn z hz he'
  have hdiff (t : ℝ) (ht : |t| ≤ M) (i : ι) : |t - g i| ≤ M + M :=
    (abs_sub t (g i)).trans (add_le_add ht (hg i))
  have hloc (i : ι) : ∃ C > 0, ∀ z ∈ Ω, |u z - u (p i)| ≤ C * ‖z-p i‖ ^ β := by
    refine pass_to_limit (M := M + M) (U := U) hb ha hβ hlt (hc i) (hp i) hR
      (add_nonneg hM hM) hε ?_ (hy i) ?_ (fun z hz _ => hdiff _ (huM z hz) i)
    · filter_upwards [he,hu i,hU,hε.eventually (gt_mem_nhds hR)] with n hn hs hm hr
      refine ⟨hn,hs,fun z hz => hdiff _ (hm z (hΩ i ?_) (misses_holes sep hr.le i hz)) i⟩
      rw [mem_closedBall,dist_eq_norm]
      exact hz.2
    intro z hz hne hd
    refine hlim z hz ?_
    rintro ⟨j,rfl⟩
    have hji : j ≠ i := fun e => hne (congrArg p e)
    linarith [sep j i hji]
  choose C hC H using hloc
  have hsum : 0 ≤ ∑ i, C i := Finset.sum_nonneg fun i _ => (hC i).le
  refine ⟨⟨1 + ∑ i, C i,by positivity,fun i z hz => ?_⟩,fun i =>
    continuous_at_label hβ (H i)⟩
  have hi : C i ≤ ∑ j, C j := Finset.single_le_sum
    (f := C) (fun j _ => (hC j).le) (Finset.mem_univ i)
  exact (H i z hz).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

#print axioms limit_at_labels

end NonLocalLib.Application.G8.Barrier
