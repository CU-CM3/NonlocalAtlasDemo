module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# G7 · Consistency of the max–min infinity Laplacian

Calder, arXiv:1711.10144v4, (11)–(13), (41), (44). Use the local
Euclidean lift of a test function on the flat torus. Once h < 1/4,
every contributing displacement is h times a vector of norm at most 2.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G7Infinity
open Set Filter Topology Metric
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : E → ℝ} {Φ : ℝ → ℝ} {s θ : ℝ}

def D (u : E → ℝ) := fderiv ℝ u
def H (u : E → ℝ) := fderiv ℝ (D u)

def step (u : E → ℝ) (Φ : ℝ → ℝ) (x : E) (h : ℝ) (y : E) :=
  Φ ‖y‖ * (u (x + h • y) - u x)

/-- The two extrema of (41) in displacement coordinates y = (z − x)/h. -/
def operator (u : E → ℝ) (Φ : ℝ → ℝ) (x : E) (h : ℝ) :=
  sSup (range (step u Φ x h)) + sInf (range (step u Φ x h))

/-- Exact second-order Taylor formula with an intermediate point.
The two applications of the mean value theorem use no fixed-base limit. -/
private theorem expansion (hu : ContDiff ℝ 3 u) (x y : E) {h : ℝ} (hh : 0 < h) :
    ∃ t ∈ Ioo (0 : ℝ) h, u (x + h • y) - u x =
      h * D u x y + h^2 * H u (x + t • y) y y / 2 := by
  have hd : ContDiff ℝ 1 (D u) := hu.fderiv_right (by norm_num)
  let p := fun t : ℝ => x + t • y
  have hp (t : ℝ) : HasDerivAt p y t := by
    simpa [p] using (((hasDerivAt_id' t).smul_const y).const_add x)
  let f := fun t : ℝ => u (p t) - t * D u x y
  let g := fun t : ℝ => D u (p t) y
  have hf (t : ℝ) : HasDerivAt f (g t - D u x y) t := by
    have hv : HasDerivAt (fun t => u (p t)) (g t) t :=
      ((hu.differentiable (by norm_num)) (p t)).hasFDerivAt.comp_hasDerivAt t (hp t)
    simpa only [one_mul] using! hv.sub ((hasDerivAt_id' t).mul_const (D u x y))
  have hg (t : ℝ) : HasDerivAt g (H u (p t) y y) t := by
    have hv : HasDerivAt (fun t => D u (p t)) (H u (p t) y) t :=
      ((hd.differentiable one_ne_zero) (p t)).hasFDerivAt.comp_hasDerivAt t (hp t)
    simpa only [map_zero, add_zero] using hv.clm_apply (hasDerivAt_const t y)
  have hsq (t : ℝ) : HasDerivAt (fun t : ℝ => t^2) (2 * t) t := by
    simpa using! (hasDerivAt_id' t).pow 2
  obtain ⟨r, hr, he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f
    (fun t => g t - D u x y) hh
    (continuous_iff_continuousAt.mpr fun t => (hf t).continuousAt).continuousOn
    (fun t _ => hf t) (fun t => t^2) (fun t => 2*t)
    (continuous_iff_continuousAt.mpr fun t => (hsq t).continuousAt).continuousOn
    (fun t _ => hsq t)
  obtain ⟨t, ht, he'⟩ := exists_hasDerivAt_eq_slope g (fun t => H u (p t) y y) hr.1
    (continuous_iff_continuousAt.mpr fun t => (hg t).continuousAt).continuousOn
    (fun t _ => hg t)
  refine ⟨t, ⟨ht.1, ht.2.trans hr.2⟩, ?_⟩
  simp only [f, g, p, zero_smul, add_zero, zero_mul, sub_zero, zero_pow (by decide : 2 ≠ 0)]
    at he he'
  rw [eq_div_iff hr.1.ne'] at he'
  rw [← he'] at he
  apply mul_right_cancel₀ hr.1.ne'
  linarith only [he]

variable {x y : ℕ → E} {x₀ v : E} {h : ℕ → ℝ}

private theorem remainder (hu : ContDiff ℝ 3 u) (hx : Tendsto x atTop (𝓝 x₀))
    (hy : Tendsto y atTop (𝓝 v)) (hh : ∀ n, 0 < h n) (h0 : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n => (u (x n + h n • y n) - u (x n) - h n * D u (x n) (y n)) /
      h n ^ 2) atTop (𝓝 (H u x₀ v v / 2)) := by
  choose t ht he using fun n => expansion hu (x n) (y n) (hh n)
  have ht0 : Tendsto t atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
      (fun n => (ht n).1.le) fun n => (ht n).2.le
  have hp : Tendsto (fun n => (x n + t n • y n, y n)) atTop (𝓝 (x₀, v)) := by
    simpa using (hx.add (ht0.smul hy)).prodMk_nhds hy
  have hd : ContDiff ℝ 1 (D u) := hu.fderiv_right (by norm_num)
  have hc : Continuous (H u) := hd.continuous_fderiv one_ne_zero
  have hc' : Continuous (fun p : E × E => H u p.1 p.2 p.2) :=
    ((hc.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd
  have hlim : Tendsto (fun n => H u (x n + t n • y n) (y n) (y n) / 2)
      atTop (𝓝 (H u x₀ v v / 2)) := (hc'.continuousAt.tendsto.comp hp).div_const 2
  refine hlim.congr' <| Eventually.of_forall fun n => ?_
  simp only [he n]
  have hn := (hh n).ne'
  field_simp
  ring

private theorem leading (hu : ContDiff ℝ 3 u) (hf : ContinuousOn Φ (Ici 0))
    (hx : Tendsto x atTop (𝓝 x₀)) (hy : Tendsto y atTop (𝓝 v))
    (hh : ∀ n, 0 < h n) (h0 : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n => step u Φ (x n) (h n) (y n) / h n) atTop (𝓝 (Φ ‖v‖ * D u x₀ v)) := by
  have hcΦ : Continuous (fun z : E => Φ ‖z‖) :=
    hf.comp_continuous continuous_norm fun _ => norm_nonneg _
  have hΦ : Tendsto (fun n => Φ ‖y n‖) atTop (𝓝 (Φ ‖v‖)) :=
    hcΦ.continuousAt.tendsto.comp hy
  have hd : Continuous (D u) := hu.continuous_fderiv (by norm_num)
  have hc : Continuous (fun p : E × E => D u p.1 p.2) :=
    (hd.comp continuous_fst).clm_apply continuous_snd
  have hv : Tendsto (fun n => D u (x n) (y n)) atTop (𝓝 (D u x₀ v)) :=
    hc.continuousAt.tendsto.comp (hx.prodMk_nhds hy)
  have hl := hΦ.mul (hv.add (h0.mul (remainder hu hx hy hh h0)))
  rw [zero_mul, add_zero] at hl
  refine hl.congr' <| Eventually.of_forall fun n => ?_
  simp only [step]
  have hn := (hh n).ne'
  field_simp
  ring

private theorem symmetric (hu : ContDiff ℝ 3 u) (hf : ContinuousOn Φ (Ici 0))
    (hx : Tendsto x atTop (𝓝 x₀)) (hy : Tendsto y atTop (𝓝 v))
    (hh : ∀ n, 0 < h n) (h0 : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun n => (step u Φ (x n) (h n) (y n) + step u Φ (x n) (h n) (-y n)) /
      h n ^ 2) atTop (𝓝 (Φ ‖v‖ * H u x₀ v v)) := by
  have hcΦ : Continuous (fun z : E => Φ ‖z‖) :=
    hf.comp_continuous continuous_norm fun _ => norm_nonneg _
  have hΦ : Tendsto (fun n => Φ ‖y n‖) atTop (𝓝 (Φ ‖v‖)) :=
    hcΦ.continuousAt.tendsto.comp hy
  have hl := hΦ.mul ((remainder hu hx hy hh h0).add (remainder hu hx hy.neg hh h0))
  have he : H u x₀ (-v) (-v) = H u x₀ v v := by
    rw [map_neg, map_neg]
    exact neg_neg _
  rw [he, add_halves] at hl
  refine hl.congr' <| Eventually.of_forall fun n => ?_
  simp only [step, norm_neg, map_neg]
  ring

structure Profile (Φ : ℝ → ℝ) (s θ : ℝ) : Prop where
  cont : ContinuousOn Φ (Ici 0)
  nonneg : ∀ t, 0 ≤ t → 0 ≤ Φ t
  cut : ∀ t, 2 ≤ t → Φ t = 0
  radius : s ∈ Ioo (0 : ℝ) 2
  strict : 0 < θ
  gap : ∀ t ∈ Icc (0 : ℝ) 2, t * Φ t + θ * (t - s)^2 ≤ s * Φ s

def peak (s : ℝ) (g : E) := (s / ‖g‖) • g

private theorem peak_norm {g : E} (hg : g ≠ 0) (hs : 0 < s) : ‖peak s g‖ = s := by
  have hp := norm_pos_iff.mpr hg
  rw [peak, norm_smul, Real.norm_of_nonneg (div_nonneg hs.le hp.le), div_mul_cancel₀ _ hp.ne']

private theorem peak_unique (P : Profile Φ s θ) {g : E} (hg : g ≠ 0)
    (hv : v ∈ closedBall (0 : E) 2)
    (hmax : Φ ‖peak s g‖ * ⟪g, peak s g⟫ ≤ Φ ‖v‖ * ⟪g, v⟫) : v = peak s g := by
  have hs := P.radius.1
  have hgn := norm_pos_iff.mpr hg
  have hn := peak_norm hg hs
  have hip : ⟪g, peak s g⟫ = s * ‖g‖ := by
    rw [peak, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  rw [hn, hip] at hmax
  have hg' := P.gap ‖v‖ ⟨norm_nonneg _, by simpa using hv⟩
  have hc := mul_le_mul_of_nonneg_left (real_inner_le_norm g v) (P.nonneg ‖v‖ (norm_nonneg v))
  have hz : θ * (‖v‖ - s)^2 ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ hgn
    linarith only [mul_le_mul_of_nonneg_left hg' hgn.le, hmax, hc]
  have he : ‖v‖ = s := by
    by_contra hne
    exact (not_lt.mpr hz) (mul_pos P.strict (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)))
  have hp : 0 < Φ s := by
    have h := P.gap 0 ⟨le_rfl, by norm_num⟩
    have h' := mul_pos P.strict (sq_pos_of_pos hs)
    apply pos_of_mul_pos_right _ hs.le
    linarith
  rw [he] at hmax
  have hgv : ⟪g, v⟫ = s * ‖g‖ := by
    apply le_antisymm
    · simpa [he, mul_comm] using real_inner_le_norm g v
    exact le_of_mul_le_mul_left hmax hp
  have hd : ‖peak s g - v‖^2 = 0 := by
    rw [norm_sub_sq_real, hn, he, peak, real_inner_smul_left, hgv]
    field_simp
    ring
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hd))).symm

variable [FiniteDimensional ℝ E]

private theorem peak_limit (P : Profile Φ s θ) {g : E} (hg : g ≠ 0)
    (F : ℕ → E → ℝ)
    (lim : ∀ (f : ℕ → ℕ), Tendsto f atTop atTop →
      ∀ (z : ℕ → E) w, Tendsto z atTop (𝓝 w) →
        Tendsto (fun n => F (f n) (z n)) atTop (𝓝 (Φ ‖w‖ * ⟪g, w⟫)))
    (hy : ∀ n, y n ∈ closedBall (0 : E) 2) (opt : ∀ n w, F n w ≤ F n (y n)) :
    Tendsto y atTop (𝓝 (peak s g)) := by
  let _ := FiniteDimensional.proper ℝ E
  refine tendsto_of_subseq_tendsto fun f hf => ?_
  obtain ⟨w, hw, l, hl, hw'⟩ := (isCompact_closedBall (0 : E) 2).tendsto_subseq
    (x := y ∘ f) (fun n => hy (f n))
  have ht := hf.comp hl.tendsto_atTop
  have hg' := lim _ ht (fun _ => peak s g) _ tendsto_const_nhds
  have hw'' := lim _ ht _ _ hw'
  have he := peak_unique P hg hw (le_of_tendsto_of_tendsto hg' hw''
    (Eventually.of_forall fun n => opt _ _))
  rw [he] at hw'
  exact ⟨l, hw'⟩

private theorem extrema (P : Profile Φ s θ) (hu : ContDiff ℝ 3 u) (x : E) (h : ℝ) :
    ∃ y z : E, y ∈ closedBall (0 : E) 2 ∧ z ∈ closedBall (0 : E) 2 ∧
      (∀ w, step u Φ x h w ≤ step u Φ x h y) ∧
      (∀ w, step u Φ x h z ≤ step u Φ x h w) ∧
      operator u Φ x h = step u Φ x h y + step u Φ x h z := by
  let _ := FiniteDimensional.proper ℝ E
  let S := closedBall (0 : E) 2
  have hcΦ : Continuous (fun z : E => Φ ‖z‖) :=
    P.cont.comp_continuous continuous_norm fun _ => norm_nonneg _
  have hc : Continuous (step u Φ x h) :=
    hcΦ.mul ((hu.continuous.comp (continuous_const.add (continuous_const.smul continuous_id))).sub
      continuous_const)
  have hs : (0 : E) ∈ S := by simp [S]
  have hK : IsCompact S := isCompact_closedBall _ _
  obtain ⟨y, hy, h1⟩ := hK.exists_isMaxOn ⟨0, hs⟩ hc.continuousOn
  obtain ⟨z, hz, h2⟩ := hK.exists_isMinOn ⟨0, hs⟩ hc.continuousOn
  have hboth (w : E) : step u Φ x h z ≤ step u Φ x h w ∧ step u Φ x h w ≤ step u Φ x h y := by
    by_cases hw : w ∈ S
    · exact ⟨h2 hw, h1 hw⟩
    have hr : 2 < ‖w‖ := by simpa [S] using hw
    have hz' : step u Φ x h w = step u Φ x h 0 := by simp [step, P.cut _ hr.le]
    rw [hz']
    exact ⟨h2 hs, h1 hs⟩
  refine ⟨y, z, hy, hz, fun w => (hboth w).2, fun w => (hboth w).1, ?_⟩
  have hmax : IsGreatest (range (step u Φ x h)) (step u Φ x h y) := by
    refine ⟨mem_range_self _, ?_⟩
    rintro _ ⟨w, rfl⟩
    exact (hboth w).2
  have hmin : IsLeast (range (step u Φ x h)) (step u Φ x h z) := by
    refine ⟨mem_range_self _, ?_⟩
    rintro _ ⟨w, rfl⟩
    exact (hboth w).1
  rw [operator, hmax.csSup_eq, hmin.csInf_eq]

/-- Theorem 6, (44). For arbitrary moving base points and positive
scales tending to zero in a local Euclidean chart, g represents the
nonzero gradient at the limit. The normalized infinity Laplacian is
the Hessian applied twice to g, divided by its squared norm. -/
theorem consistency (P : Profile Φ s θ) (hu : ContDiff ℝ 3 u)
    (hx : Tendsto x atTop (𝓝 x₀)) (hh : ∀ n, 0 < h n) (h0 : Tendsto h atTop (𝓝 0))
    {g : E} (hg : g ≠ 0) (grad : ∀ w, D u x₀ w = ⟪g, w⟫) :
    Tendsto (fun n => operator u Φ (x n) (h n) / h n ^ 2) atTop
      (𝓝 (s ^ 2 * Φ s * (H u x₀ g g / ‖g‖ ^ 2))) := by
  choose y z hy hz hmax hmin he using fun n => extrema P hu (x n) (h n)
  have ly : Tendsto y atTop (𝓝 (peak s g)) := by
    apply peak_limit P hg (fun n w => step u Φ (x n) (h n) w / h n) _ hy
      (fun n w => div_le_div_of_nonneg_right (hmax n w) (hh n).le)
    intro f hf w v hw
    rw [← grad]
    exact leading hu P.cont (hx.comp hf) hw (fun n => hh (f n)) (h0.comp hf)
  have lz : Tendsto (fun n => -z n) atTop (𝓝 (peak s g)) := by
    refine peak_limit P hg (fun n w => -(step u Φ (x n) (h n) (-w) / h n)) ?_ ?_ ?_
    · intro f hf w v hw
      have hl := (leading hu P.cont (hx.comp hf) hw.neg (fun n => hh (f n)) (h0.comp hf)).neg
      simpa only [norm_neg, grad, inner_neg_right, mul_neg, neg_neg, Function.comp_apply] using hl
    · intro n
      simpa using hz n
    intro n w
    simp only [neg_neg]
    exact neg_le_neg (div_le_div_of_nonneg_right (hmin n (-w)) (hh n).le)
  have hv : Φ ‖peak s g‖ * H u x₀ (peak s g) (peak s g) =
      s ^ 2 * Φ s * (H u x₀ g g / ‖g‖ ^ 2) := by
    rw [peak_norm hg P.radius.1, peak, map_smul, map_smul, smul_eq_mul]
    change Φ s * (s / ‖g‖ * (s / ‖g‖ * H u x₀ g g)) = _
    ring
  rw [← hv]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (symmetric hu P.cont hx lz hh h0)
    (symmetric hu P.cont hx ly hh h0) ?_ ?_
  · intro n
    simp only [he, neg_neg]
    exact div_le_div_of_nonneg_right (add_le_add_left (hmax n (-z n)) _) (sq_nonneg _)
  intro n
  simp only [he]
  exact div_le_div_of_nonneg_right (add_le_add_right (hmin n (-y n)) _) (sq_nonneg _)

/-- Formula (41) over a set of shortest displacement representatives
in the local lift of the flat torus. The choice beyond a neighborhood
of zero is immaterial once the bandwidth is small. -/
def localOperator (u : E → ℝ) (Φ : ℝ → ℝ) (S : Set E) (x : E) (h : ℝ) :=
  let values := (fun d : E => Φ (‖d‖ / h) * (u (x + d) - u x)) '' S
  sSup values + sInf values

omit [FiniteDimensional ℝ E] in
private theorem local_eq (P : Profile Φ s θ) (u : E → ℝ) (x : E)
    {S : Set E} {r h : ℝ} (hS : ball (0 : E) r ⊆ S) (hh : 0 < h) (hr : 2*h < r) :
    localOperator u Φ S x h = operator u Φ x h := by
  let f := fun d : E => Φ (‖d‖ / h) * (u (x + d) - u x)
  have fe (v : E) : f (h • v) = step u Φ x h v := by
    simp only [f, step, norm_smul, Real.norm_of_nonneg hh.le, mul_div_cancel_left₀ _ hh.ne']
  have hs : f '' S = range (step u Φ x h) := by
    ext z
    constructor
    · rintro ⟨d, _, rfl⟩
      refine ⟨h⁻¹ • d, ?_⟩
      rw [← fe, smul_inv_smul₀ hh.ne']
    rintro ⟨v, rfl⟩
    by_cases hv : ‖v‖ ≤ 2
    · refine ⟨h • v, hS ?_, fe _⟩
      rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hh.le]
      linarith only [hr, mul_le_mul_of_nonneg_left hv hh.le]
    refine ⟨0, hS (mem_ball_self (by linarith)), ?_⟩
    simp [f, step, P.cut ‖v‖ (le_of_not_ge hv)]
  change sSup (f '' S) + sInf (f '' S) = _
  rw [hs, operator]

-- claim: G7-t6@1
/-- Theorem 6, p. 15. In (41) use shortest displacement representatives S,
which contain a neighborhood of zero. Formula (44) holds along every
sequence of moving centers and shrinking positive bandwidths. The
gradient g is nonzero and the Hessian quotient is Δ∞u(x₀). -/
theorem torus (P : Profile Φ s θ) (hu : ContDiff ℝ 3 u)
    {S : Set E} (hS : S ∈ 𝓝 (0 : E))
    (hx : Tendsto x atTop (𝓝 x₀)) (hh : ∀ n, 0 < h n) (h0 : Tendsto h atTop (𝓝 0))
    {g : E} (hg : g ≠ 0) (grad : ∀ w, D u x₀ w = ⟪g, w⟫) :
    Tendsto (fun n => localOperator u Φ S (x n) (h n) / h n ^ 2) atTop
      (𝓝 (s ^ 2 * Φ s * (H u x₀ g g / ‖g‖ ^ 2))) := by
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hS
  refine (consistency P hu hx hh h0 hg grad).congr' ?_
  filter_upwards [h0.eventually (gt_mem_nhds (half_pos hr))] with n hn
  rw [local_eq P u _ hsub (hh n) (by linarith)]

#print axioms torus

end NonLocalLib.Application.G7Infinity
