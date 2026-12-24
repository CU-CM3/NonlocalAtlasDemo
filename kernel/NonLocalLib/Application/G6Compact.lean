module

public import NonLocalLib.Application.G6Centers
public import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.SetTheory.Cardinal.SchroederBernstein
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# G6 · Wasserstein stability of optimal center configurations

Theorem 1.8 of the 2015 manuscript. A support argument gives a strict
uniform gap between the optimal cost and the cost of any configuration
with a sufficiently distant center. This also proves attainment.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G6Compact
open MeasureTheory Metric Filter Topology Set NonLocalLib.Kernel.ClusterCost

variable {E I : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [Fintype I] [Nonempty I] {ν : Measure E} [IsProbabilityMeasure ν]

omit [MeasurableSpace E] [BorelSpace E] [Nonempty I] in
private theorem separation (a : I → E) (ha : Function.Injective a) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ i j, i ≠ j → 8 * ρ < dist (a i) (a j) := by
  have h : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i j, i ≠ j → 8 * r < dist (a i) (a j) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ hn => (hn hij).elim
    have hp := dist_pos.mpr (ha.ne hij)
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (show 0 < dist (a i) (a j) / 8 by linarith))] with r hr _
    linarith only [hr]
  exact (eventually_mem_nhdsWithin.and h).exists

omit [MeasurableSpace E] [BorelSpace E] in
private theorem uncovered (a z : I → E) (i : I) {A ρ : ℝ}
    (ha : ∀ j, ‖a j‖ ≤ A) (sep : ∀ j l, j ≠ l → 8 * ρ < dist (a j) (a l))
    (far : A + 4 * ρ < ‖z i‖) : ∃ j, 4 * ρ ≤ nearest z (a j) := by
  by_contra! h
  choose f hf using fun j => hit z (a j)
  have hinj : Function.Injective f := by
    intro j l hfl
    by_contra hj
    have hjl := hf j
    rw [hfl] at hjl
    linarith only [sep j l hj, dist_triangle_right (a j) (a l) (z (f l)),
      hjl, hf l, h j, h l]
  obtain ⟨j, hj⟩ := Finite.surjective_of_injective hinj i
  have hb := hf j
  rw [hj] at hb
  have he := dist_triangle_left (z i) (0 : E) (a j)
  rw [dist_zero_right, dist_zero_right] at he
  linarith only [far, ha j, h j, hb, he]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem replacement [DecidableEq I] (z : I → E) (i : I) (a : E) {A ρ T : ℝ}
    (ha : ‖a‖ ≤ A) (hr : 0 < ρ) (hole : 4 * ρ ≤ nearest z a)
    (far : 2 * T + A < ‖z i‖) (x : E) :
    nearest (Function.update z i a) x ^ 2 +
      (ball a ρ).indicator (fun _ => ρ ^ 2) x ≤
    nearest z x ^ 2 + {y : E | T < ‖y‖}.indicator (fun y => (‖y‖ + A)^2) x := by
  let w := Function.update z i a
  have hw : nearest w x ≤ dist x a :=
    infDist_le_dist_of_mem ⟨i, Function.update_self ..⟩
  have hp : 0 ≤ nearest w x := infDist_nonneg
  have hw' : nearest w x ≤ ‖x‖ + A :=
    hw.trans ((dist_le_norm_add_norm x a).trans (add_le_add_right ha _))
  have hb : 0 ≤ {y : E | T < ‖y‖}.indicator (fun y => (‖y‖ + A)^2) x :=
    indicator_nonneg (fun _ _ => sq_nonneg _) _
  obtain ⟨k, hk⟩ := hit z x
  by_cases hx : x ∈ ball a ρ
  · rw [indicator_of_mem hx]
    have hka : nearest z a ≤ dist a (z k) := infDist_le_dist_of_mem (mem_range_self _)
    have hlo : 3 * ρ ≤ nearest z x := by
      linarith only [hole, hka, hk, mem_ball.mp hx, dist_triangle_left a (z k) x]
    have hhi : nearest w x ≤ ρ := hw.trans (mem_ball.mp hx).le
    have h1 := pow_le_pow_left₀ hp hhi 2
    have h2 := pow_le_pow_left₀ (show 0 ≤ 3 * ρ by linarith) hlo 2
    change nearest w x ^ 2 + ρ ^ 2 ≤ _
    nlinarith only [h1, h2, hb, sq_nonneg ρ]
  rw [indicator_of_notMem hx, add_zero]
  by_cases hx' : x ∈ {y : E | T < ‖y‖}
  · rw [indicator_of_mem hx']
    exact (pow_le_pow_left₀ hp hw' 2).trans (le_add_of_nonneg_left (sq_nonneg _))
  rw [indicator_of_notMem hx', add_zero, hk]
  refine pow_le_pow_left₀ hp ?_ 2
  by_cases hki : k = i
  · subst k
    have hxt : ‖x‖ ≤ T := le_of_not_gt hx'
    have he := dist_triangle_left (z i) (0 : E) x
    rw [dist_zero_right, dist_zero_right] at he
    change nearest w x ≤ _
    linarith only [hw', he, far, hxt]
  exact infDist_le_dist_of_mem ⟨k, Function.update_of_ne hki a z⟩

private theorem small_tail (hx : MemLp id 2 ν) (A : ℝ) {D : ℝ} (hd : 0 < D) :
    ∃ T : ℝ, 0 ≤ T ∧ (∫ x, {y : E | T < ‖y‖}.indicator
      (fun y => (‖y‖ + A)^2) x ∂ν) < D := by
  let B := fun x : E => (‖x‖ + A)^2
  have hi : Integrable B ν := (hx.norm.add (memLp_const A)).integrable_sq
  let u := fun T : ℝ => {y : E | T < ‖y‖}.indicator B
  have lim : Tendsto (fun T => ∫ x, u T x ∂ν) atTop (𝓝 (∫ _, (0 : ℝ) ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence B ?_ ?_ hi ?_
    · exact Eventually.of_forall fun T =>
        (hi.indicator (measurableSet_lt measurable_const measurable_norm)).aestronglyMeasurable
    · refine Eventually.of_forall fun T => Eventually.of_forall fun x => ?_
      have hx' : 0 ≤ B x := sq_nonneg _
      by_cases h : T < ‖x‖
      · simp [u, h, Real.norm_of_nonneg hx']
      simp [u, h, hx']
    · refine Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ‖x‖] with T hT
      exact (indicator_of_notMem (show x ∉ {y : E | T < ‖y‖} from not_lt.mpr hT) B).symm
  rw [integral_zero] at lim
  exact ((eventually_ge_atTop (0 : ℝ)).and (lim.eventually (gt_mem_nhds hd))).exists

private theorem gap (hx : MemLp id 2 ν) (embed : I ↪ ν.support) :
    ∃ D R : ℝ, 0 < D ∧ 0 ≤ R ∧ ∀ z : I → E, z ∉ closedBall 0 R →
      ∃ w : I → E, cost ν w + D ≤ cost ν z := by
  classical
  let a : I → E := fun i => embed i
  obtain ⟨ρ, hr, sep⟩ := separation a (Subtype.val_injective.comp embed.injective)
  obtain ⟨b, _, hab⟩ := Finset.exists_max_image Finset.univ
    (fun i => ‖a i‖) Finset.univ_nonempty
  let A := ‖a b‖
  have hA : 0 ≤ A := norm_nonneg _
  have ha (i : I) : ‖a i‖ ≤ A := hab i (Finset.mem_univ _)
  let gain := fun i => ν.real (ball (a i) ρ) * ρ ^ 2
  obtain ⟨l, _, hl⟩ := Finset.exists_min_image Finset.univ gain Finset.univ_nonempty
  have hgl : 0 < gain l := by
    have hp := (Measure.mem_support_iff_forall _).mp (embed l).property
      (ball (a l) ρ) (ball_mem_nhds _ hr)
    exact mul_pos (ENNReal.toReal_pos hp.ne' (measure_ne_top _ _)) (sq_pos_of_pos hr)
  let D := gain l / 2
  have hd : 0 < D := half_pos hgl
  obtain ⟨T, ht, hb⟩ := small_tail hx A hd
  let R := 2 * T + A + 4 * ρ
  have hR : 0 ≤ R := by unfold R; positivity
  refine ⟨D, R, hd, hR, fun z hout => ?_⟩
  rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR] at hout
  obtain ⟨i, hi⟩ := not_forall.mp hout
  have hzi : R < ‖z i‖ := lt_of_not_ge hi
  unfold R at hzi
  obtain ⟨j, hj⟩ := uncovered a z i ha sep (by linarith)
  let w := Function.update z i (a j)
  refine ⟨w, ?_⟩
  have hi' (u : I → E) : Integrable (fun x => nearest u x ^ 2) ν :=
    (square_integrable hx u).integrable_sq
  have ig : Integrable ((ball (a j) ρ).indicator (fun _ => ρ^2)) ν :=
    (integrable_const _).indicator measurableSet_ball
  have ib : Integrable ({y : E | T < ‖y‖}.indicator (fun y => (‖y‖ + A)^2)) ν :=
    (hx.norm.add (memLp_const A)).integrable_sq.indicator
      (measurableSet_lt measurable_const measurable_norm)
  have hle := integral_mono ((hi' w).add ig) ((hi' z).add ib)
    (replacement z i (a j) (ha j) hr hj (by linarith))
  simp only [Pi.add_apply] at hle
  rw [integral_add (hi' w) ig, integral_add (hi' z) ib, integral_indicator measurableSet_ball,
    setIntegral_const, smul_eq_mul] at hle
  change cost ν w + gain j ≤ cost ν z + _ at hle
  have hgain : 2 * D ≤ gain j := by
    unfold D
    linarith only [hl j (Finset.mem_univ _)]
  linarith only [hle, hb, hgain]

omit [BorelSpace E] [Fintype I] [Nonempty I] [IsProbabilityMeasure ν] in
private theorem nonneg (z : I → E) : 0 ≤ cost ν z :=
  integral_nonneg fun _ => sq_nonneg _

private theorem continuous_cost (hx : MemLp id 2 ν) :
    Continuous (fun z : I → E => cost ν z) := by
  have h : LipschitzWith 1 (fun z : I → E => Real.sqrt (cost ν z)) := by
    refine LipschitzWith.of_dist_le_mul fun z w => ?_
    rw [Real.dist_eq]
    have h0 : (hx.sub hx).toLp _ = 0 := by
      ext1
      filter_upwards [(hx.sub hx).coeFn_toLp, Lp.coeFn_zero E 2 ν] with x h h'
      rw [h, h', Pi.sub_apply, sub_self]
      rfl
    simpa only [h0, norm_zero, zero_add, NNReal.coe_one, one_mul] using
      perturb hx hx (MeasurePreserving.id ν) (MeasurePreserving.id ν) z w
  have h' : Continuous (fun z : I → E => Real.sqrt (cost ν z) ^ 2) := h.continuous.pow 2
  simpa only [Real.sq_sqrt (nonneg _)] using h'

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A minimizer always exists. When the support has fewer than k points,
zero cost is attained by covering the support, allowing repetitions. -/
theorem attained (hx : MemLp id 2 ν) :
    ∃ w : I → E, ∀ b : I → E, cost ν w ≤ cost ν b := by
  classical
  let := FiniteDimensional.proper ℝ E
  rcases Function.Embedding.total I ν.support with hE | hI
  · obtain ⟨embed⟩ := hE
    obtain ⟨D, R, hd, _, hj⟩ := gap hx embed
    let s := range (cost ν : (I → E) → ℝ)
    have bdd : BddBelow s := by
      refine ⟨0, ?_⟩
      rintro _ ⟨u,rfl⟩
      exact nonneg u
    obtain ⟨_,⟨z,rfl⟩,hz⟩ := exists_lt_of_csInf_lt (show s.Nonempty from range_nonempty _)
      (show sInf s < sInf s + D from lt_add_of_pos_right _ hd)
    have hlo (b : I → E) (hb : b ∉ closedBall 0 R) : cost ν z < cost ν b := by
      obtain ⟨u, hu⟩ := hj b hb
      exact hz.trans_le ((add_le_add_left (csInf_le bdd (mem_range_self u)) D).trans hu)
    have hin : z ∈ closedBall 0 R := by
      by_contra hn
      exact (lt_irrefl _) (hlo z hn)
    obtain ⟨w, _, hw⟩ := (isCompact_closedBall (0 : I → E) R).exists_isMinOn ⟨z,hin⟩
      (continuous_cost hx).continuousOn
    refine ⟨w, fun b => ?_⟩
    by_cases hb : b ∈ closedBall 0 R
    · exact hw hb
    exact (hw hin).trans (hlo b hb).le
  · obtain ⟨index⟩ := hI
    have hs : ∀ᵐ x ∂ν, x ∈ ν.support := Measure.support_mem_ae
    obtain ⟨x, hx'⟩ := hs.exists
    let : Nonempty ν.support := ⟨⟨x,hx'⟩⟩
    let z := fun i => (Function.invFun index i).val
    have hz : cost ν z = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hs] with y hy
      have hym : y ∈ range z := by
        refine ⟨index ⟨y,hy⟩, ?_⟩
        simp only [z, Function.leftInverse_invFun index.injective ⟨y,hy⟩]
      simp [nearest, infDist_zero_of_mem hym]
    exact ⟨z, fun b => hz.trans_le (nonneg b)⟩

/-- All root mean square transport distances in the coupling definition
of W₂. The finite second moments in the theorem bound every such moment. -/
def transportCosts (μ ν : Measure E) : Set ℝ :=
  {r | ∃ π : Measure (E × E), IsProbabilityMeasure π ∧
    MeasurePreserving Prod.fst π μ ∧ MeasurePreserving Prod.snd π ν ∧
    r = (eLpNorm (Prod.fst - Prod.snd) 2 π).toReal}

def wasserstein (μ ν : Measure E) := sInf (transportCosts μ ν)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem coupled (μ : ℕ → Measure E) [∀ n, IsProbabilityMeasure (μ n)]
    (small : Tendsto (fun n => wasserstein (μ n) ν) atTop (𝓝 0)) :
    ∃ π : ℕ → Measure (E × E), (∀ n, IsProbabilityMeasure (π n)) ∧
      (∀ n, MeasurePreserving Prod.fst (π n) (μ n)) ∧
      (∀ n, MeasurePreserving Prod.snd (π n) ν) ∧
      Tendsto (fun n => (eLpNorm (Prod.fst - Prod.snd) 2 (π n)).toReal) atTop (𝓝 0) := by
  have he (n : ℕ) : (transportCosts (μ n) ν).Nonempty := by
    refine ⟨_, (μ n).prod ν, inferInstance, measurePreserving_fst, measurePreserving_snd, rfl⟩
  have hb (n : ℕ) : wasserstein (μ n) ν < wasserstein (μ n) ν + 1 / (n + 1 : ℝ) :=
    lt_add_of_pos_right _ (by positivity)
  have hh (n : ℕ) : ∃ π : Measure (E × E), IsProbabilityMeasure π ∧
      MeasurePreserving Prod.fst π (μ n) ∧ MeasurePreserving Prod.snd π ν ∧
      (eLpNorm (Prod.fst - Prod.snd) 2 π).toReal < wasserstein (μ n) ν + 1 / (n + 1 : ℝ) := by
    obtain ⟨_, ⟨π, hp, mx, my, rfl⟩, h⟩ := exists_lt_of_csInf_lt (he n) (hb n)
    exact ⟨π, hp, mx, my, h⟩
  choose π hp mx my h using hh
  refine ⟨π, hp, mx, my, ?_⟩
  have lim := small.add tendsto_one_div_add_atTop_nhds_zero_nat
  rw [zero_add] at lim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
    (fun _ => ENNReal.toReal_nonneg) fun n => (h n).le

private theorem compact (hx : MemLp id 2 ν) (embed : I ↪ ν.support)
    (z : ℕ → I → E) (w : I → E) (hw : ∀ b : I → E, cost ν w ≤ cost ν b)
    (lim : Tendsto (fun n => cost ν (z n)) atTop (𝓝 (cost ν w))) :
    IsCompact (closure (range z)) := by
  let _ := FiniteDimensional.proper ℝ E
  obtain ⟨D, R, hd, _, hgap⟩ := gap hx embed
  obtain ⟨n, hn⟩ := eventually_atTop.mp (lim.eventually
    (gt_mem_nhds (lt_add_of_pos_right _ hd)))
  apply (((finite_Iio n).image z).isCompact.union (isCompact_closedBall 0 R)).closure_of_subset
  rintro _ ⟨j, rfl⟩
  rcases Nat.lt_or_ge j n with hj | hj
  · exact Or.inl ⟨j,hj,rfl⟩
  right
  by_contra hout
  obtain ⟨b, hb⟩ := hgap (z j) hout
  have hlt : cost ν (z j) < cost ν w + D := hn j hj
  linarith only [hlt, hb, hw b]

-- claim: G6-t1-8@1
/-- Theorem 1.8. Both the limiting and approximating problems have minimizers.
For every sequence of minimizers, the minimum costs converge, its range has
compact closure, and each subsequential limit minimizes the limiting cost. -/
theorem stability (μ : ℕ → Measure E) [∀ n, IsProbabilityMeasure (μ n)]
    (hx : ∀ n, MemLp id 2 (μ n)) (hy : MemLp id 2 ν) (embed : I ↪ ν.support)
    (small : Tendsto (fun n => wasserstein (μ n) ν) atTop (𝓝 0)) :
    ∃ w : I → E, (∀ b : I → E, cost ν w ≤ cost ν b) ∧
      (∃ z : ℕ → I → E, ∀ n (b : I → E), cost (μ n) (z n) ≤ cost (μ n) b) ∧
      ∀ z : ℕ → I → E, (∀ n (b : I → E), cost (μ n) (z n) ≤ cost (μ n) b) →
        Tendsto (fun n => cost (μ n) (z n)) atTop (𝓝 (cost ν w)) ∧
        IsCompact (closure (range z)) ∧
        ∀ v, MapClusterPt v atTop z → ∀ b : I → E, cost ν v ≤ cost ν b := by
  obtain ⟨w, hw⟩ := attained (I := I) hy
  choose u hu using fun n => attained (I := I) (hx n)
  refine ⟨w, hw, ⟨u, hu⟩, fun z hz => ?_⟩
  obtain ⟨π, hp, mx, my, hp0⟩ := coupled μ small
  have hX (n : ℕ) : MemLp Prod.fst 2 (π n) := (hx n).comp_measurePreserving (mx n)
  have hY (n : ℕ) : MemLp Prod.snd 2 (π n) := hy.comp_measurePreserving (my n)
  have hd : Tendsto (fun n => ‖((hX n).sub (hY n)).toLp _‖) atTop (𝓝 0) := by
    simpa only [Lp.norm_toLp] using hp0
  obtain ⟨lim, optimal⟩ := G6Centers.stability μ ν π mx my hX hY hd z w hz hw
  refine ⟨lim, compact hy embed z w hw ?_, ?_⟩
  · have hlim : Tendsto (fun n => Real.sqrt (cost ν (z n))) atTop
        (𝓝 (Real.sqrt (cost ν w))) := by
      apply (Real.continuous_sqrt.continuousAt.tendsto.comp lim).congr_dist
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd
        (fun _ => dist_nonneg) fun n => ?_
      rw [Real.dist_eq]
      simpa only [Function.comp_apply, dist_self, add_zero] using
        perturb (hX n) (hY n) (mx n) (my n) (z n) (z n)
    simpa only [Real.sq_sqrt (nonneg _)] using hlim.pow 2
  intro v hv
  obtain ⟨φ, hφ, hlim⟩ := hv.tendsto_subseq
  exact optimal φ hφ v hlim

#print axioms stability

end NonLocalLib.Application.G6Compact
