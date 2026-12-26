module

public import NonLocalLib.Application.F5ContinueResponse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Gluing perimeter test fields near a strict barrier

Inside the smaller disk, the cutoff is a decreasing function of the
barrier. Thus the derivative term in the product rule is nonpositive.
The spatial transition is entirely outside the added portion.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.ClassicalArea
open MeasureTheory Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff Classical

variable {n : ℕ} {E Ω : Set (Space n)} {x y : Space n}
  {V W N : Space n → Space n} {q : Space n → ℝ} {c t : ℝ}
  {b : OrthonormalBasis (Fin n) ℝ (Space n)}
local notation "X" => Space n

def ramp (t : ℝ) (i : ℕ) (a : ℝ) := Real.smoothTransition ((i:ℝ) * (t-a))

theorem ramp_smooth (t : ℝ) (i : ℕ) : ContDiff ℝ 1 (ramp t i) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id))

theorem ramp_anti (t : ℝ) (i : ℕ) : Antitone (ramp t i) :=
  fun _ _ h => Real.smoothTransition.monotone
    (mul_le_mul_of_nonneg_left (sub_le_sub_left h _) (Nat.cast_nonneg _))

theorem ramp_pos (t a : ℝ) (i : ℕ) : 0 ≤ ramp t i a := Real.smoothTransition.nonneg _

theorem ramp_le (t a : ℝ) (i : ℕ) : ramp t i a ≤ 1 := Real.smoothTransition.le_one _

theorem ramp_zero {a : ℝ} (h : t ≤ a) (i : ℕ) : ramp t i a = 0 :=
  Real.smoothTransition.zero_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr h))

theorem ramp_limit {a : ℝ} (h : a < t) : Tendsto (fun i => ramp t i a) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (1/(t-a)))] with i hi
  exact (Real.smoothTransition.one_of_one_le ((div_le_iff₀ (sub_pos.mpr h)).mp hi)).symm

theorem decreasing (i : ℕ) (t : ℝ) (h : DifferentiableAt ℝ q y) {v : X}
    (hv : 0 ≤ fderiv ℝ q y v) : fderiv ℝ (ramp t i ∘ q) y v ≤ 0 := by
  have hr := ((ramp_smooth t i).differentiable one_ne_zero (q y)).hasDerivAt
  rw [fderiv_comp y hr.differentiableAt h,hr.hasFDerivAt.fderiv]
  change fderiv ℝ q y v * deriv (ramp t i) (q y) ≤ 0
  exact mul_nonpos_of_nonneg_of_nonpos hv (ramp_anti t i).deriv_nonpos

structure Barrier (b : OrthonormalBasis (Fin n) ℝ X) (Ω E : Set X)
    (χ : ContDiffBump x) (q : X → ℝ) (N : X → X) (t c : ℝ) : Prop where
  inside : tsupport χ ⊆ Ω
  regular : ContDiff ℝ 1 q
  smooth : ∀ y ∈ tsupport χ, ContDiffAt ℝ 1 N y
  unit : ∀ y ∈ tsupport χ, ‖N y‖ ≤ 1
  steep : ∀ y ∈ tsupport χ, ∀ v, ‖v‖ ≤ 1 → 0 ≤ fderiv ℝ q y (N y - v)
  bend : ∀ y ∈ tsupport χ, div b N y ≤ c
  sep : ∀ y ∈ tsupport χ, y ∉ E → y ∉ ball x χ.rIn → t < q y

variable {χ : ContDiffBump x}

def addition (E : Set X) (χ : ContDiffBump x) (q : X → ℝ) (t : ℝ) :=
  (ball x χ.rIn ∩ {y | q y < t}) \ E

def mix (χ : ContDiffBump x) (q : X → ℝ) (N V : X → X) (t : ℝ) (i : ℕ) :=
  (χ : X → ℝ) • ((ramp t i ∘ q) • (N - V))

theorem local_zero (hy : y ∉ tsupport χ) (i : ℕ) : mix χ q N V t i =ᶠ[𝓝 y] 0 := by
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
  simp [mix,hz]

theorem mix_compact (χ : ContDiffBump x) (q : X → ℝ) (N V : X → X) (t : ℝ) (i : ℕ) :
    HasCompactSupport (mix χ q N V t i) := χ.hasCompactSupport.smul_right

theorem Barrier.mix_smooth (h : Barrier b Ω E χ q N t c) (hV : Field Ω V) (i : ℕ) :
    ContDiff ℝ 1 (mix χ q N V t i) := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  by_cases hy : y ∈ tsupport χ
  · have hχ : ContDiff ℝ 1 χ := χ.contDiff
    exact hχ.contDiffAt.smul (((ramp_smooth t i).comp h.regular).contDiffAt.smul
      ((h.smooth y hy).sub hV.smooth.contDiffAt))
  exact contDiffAt_const.congr_of_eventuallyEq (local_zero hy i)

theorem Barrier.mix_field (h : Barrier b Ω E χ q N t c) (hV : Field Ω V) (i : ℕ) :
    Field Ω (V + mix χ q N V t i) := by
  refine ⟨hV.smooth.add (h.mix_smooth hV i),hV.compact.add (mix_compact _ _ _ _ _ _),
    (tsupport_add V _).trans (union_subset hV.inside ((tsupport_smul_subset_left χ _).trans
      h.inside)),fun y => ?_⟩
  by_cases hy : y ∈ tsupport χ
  · let a := χ y * ramp t i (q y)
    have ha : 0 ≤ a := mul_nonneg χ.nonneg (ramp_pos _ _ _)
    have ha' : a ≤ 1 :=
      (mul_le_of_le_one_right χ.nonneg (ramp_le _ _ _)).trans χ.le_one
    have heq : (V + mix χ q N V t i) y = (1-a) • V y + a • N y := by
      change V y + χ y • (ramp t i (q y) • (N y - V y)) = _
      unfold a
      module
    rw [heq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul_of_nonneg (sub_nonneg.mpr ha'), norm_smul_of_nonneg ha]
    nlinarith [hV.bound y,h.unit y hy]
  have hh : mix χ q N V t i y = 0 := (local_zero hy i).eq_of_nhds
  simpa [hh] using hV.bound y

theorem inner_cost (h : Barrier b Ω E χ q N t c) (hV : Field Ω V) (i : ℕ)
    (hy : y ∈ tsupport χ) (hin : y ∈ ball x χ.rIn) :
    div b (mix χ q N V t i) y ≤ ramp t i (q y) * (c - div b V y) := by
  have hh : mix χ q N V t i =ᶠ[𝓝 y] (ramp t i ∘ q) • (N-V) := by
    filter_upwards [χ.eventuallyEq_one_of_mem_ball hin] with z hz
    simp [mix,hz]
  have he : div b (mix χ q N V t i) y = div b ((ramp t i ∘ q) • (N-V)) y := by
    unfold div
    rw [hh.fderiv_eq]
  have hN := (h.smooth _ hy).differentiableAt one_ne_zero
  have hv := hV.smooth.differentiable one_ne_zero y
  have hf := ((ramp_smooth t i).comp h.regular).differentiable one_ne_zero y
  rw [he,div_smul b hf (hN.sub hv),div_diff b hN hv]
  exact (add_le_of_nonpos_right (decreasing i t (h.regular.differentiable one_ne_zero y)
    (h.steep y hy _ (hV.bound y)))).trans (mul_le_mul_of_nonneg_left
      (sub_le_sub (h.bend y hy) le_rfl) (ramp_pos _ _ _))

theorem Barrier.mix_cost (h : Barrier b Ω E χ q N t c) (hV : Field Ω V) (i : ℕ)
    (hy : y ∉ E) :
    div b (mix χ q N V t i) y ≤ (addition E χ q t).indicator
      (fun z => ramp t i (q z) * (c - div b V z)) y := by
  have hsub : ball x χ.rIn ⊆ tsupport χ := by
    rw [χ.tsupport_eq]
    exact (ball_subset_ball χ.rIn_lt_rOut.le).trans ball_subset_closedBall
  by_cases hi : y ∈ ball x χ.rIn
  · have hh := inner_cost h hV i (hsub hi) hi
    by_cases hq : q y < t
    · rw [indicator_of_mem (show y ∈ addition E χ q t from ⟨⟨hi,hq⟩,hy⟩)]
      exact hh
    rw [indicator_of_notMem (show y ∉ addition E χ q t from fun hy => hq hy.1.2)]
    rwa [ramp_zero (le_of_not_gt hq),zero_mul] at hh
  rw [indicator_of_notMem (show y ∉ addition E χ q t from fun hy => hi hy.1.1)]
  have hh : mix χ q N V t i =ᶠ[𝓝 y] 0 := by
    by_cases ht : y ∈ tsupport χ
    · filter_upwards [(h.regular.continuous.tendsto y).eventually
        (lt_mem_nhds (h.sep y ht hy hi))] with z hz
      change χ z • (ramp t i (q z) • (N z - V z)) = (0:X)
      rw [ramp_zero hz.le,zero_smul,smul_zero]
    exact local_zero ht i
  unfold div
  rw [hh.fderiv_eq]
  simp

def Barrier.answer (h : Barrier b Ω E χ q N t c) (hV : Field Ω V) :
    Response b Ω E (addition E χ q t) c V where
  w := mix χ q N V t
  cutoff := fun i => ramp t i ∘ q
  smooth := h.mix_smooth hV
  compact := mix_compact _ _ _ _ _
  field := h.mix_field hV
  meas := fun i => ((ramp_smooth t i).comp h.regular).continuous.measurable
  bound := fun i y => by
    rw [Function.comp_apply,abs_of_nonneg (ramp_pos _ _ _)]
    exact ramp_le _ _ _
  limit := fun _ hy => ramp_limit hy.1.2
  cost := fun i _ hy => h.mix_cost hV i hy

theorem Barrier.impossible (h : Barrier b Ω E χ q N t c) (he : MeasurableSet E)
    (hm : Minimal b Ω E) (h₀ : ∀ r > (0:ℝ), 0 < volume (Eᶜ ∩ ball x r))
    (ht : q x < t) (hc : c < 0) : False := by
  have ha : MeasurableSet (addition E χ q t) :=
    (measurableSet_ball.inter (measurableSet_lt h.regular.continuous.measurable
      measurable_const)).diff he
  have hs : addition E χ q t ⊆ tsupport χ := by
    rw [χ.tsupport_eq]
    exact sdiff_subset.trans (inter_subset_left.trans
      ((ball_subset_ball χ.rIn_lt_rOut.le).trans ball_subset_closedBall))
  have hp : 0 < volume (addition E χ q t) := by
    obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (inter_mem (ball_mem_nhds x χ.rIn_pos)
      ((h.regular.continuous.tendsto x).eventually (gt_mem_nhds ht)))
    exact (h₀ r hr).trans_le (measure_mono fun _ hy => ⟨hr' hy.2,hy.1⟩)
  exact no_response he hm ha hp (fun _ hy => hy.2) χ.hasCompactSupport h.inside hs hc
    (fun _ hv => h.answer hv)

#print axioms Barrier.impossible

end NonLocalLib.Application.F5.ClassicalArea
