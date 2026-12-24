module

public import NonLocalLib.Application.P18Unique
public import NonLocalLib.Application.P19Unique
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section
open MeasureTheory Filter Topology Set NonLocalLib.Kernel.Trajectory
open scoped NNReal RealInnerProductSpace

/-!
# P18 and P19 · Fixed-horizon dynamics of nonlinear bond potentials

For a Lipschitz right hand side we construct a solution on the entire
prescribed time interval. Exponential reweighting makes the integral map a
contraction without imposing a time-step constraint. The bond energy and
its first variation are treated separately below.
-/

namespace NonLocalLib.Application.P18P19.BondFlow

section Evolution

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- A global-in-time Picard map on a finite time interval. Extend input
curves and the load by clamping time at the endpoints. -/
theorem picard {T : ℝ} (hT : 0 ≤ T) (b : ℝ → Y) (hb : ContinuousOn b (Icc 0 T))
    {K : ℝ≥0} {G : Y → Y} (lip : LipschitzWith K G) (y₀ : Y) :
    ∃ y : ℝ → Y, y 0 = y₀ ∧ ∀ t ∈ Icc 0 T, HasDerivAt y (b t + G (y t)) t := by
  let P := projIcc 0 T hT
  have hp : Continuous P := continuous_projIcc
  let c := 2 * (K : ℝ) + 1
  let a (t : ℝ) := Real.exp (c * t)
  have ha : Continuous a := (continuous_const.mul continuous_id).rexp
  have pos (t) : 0 < a t := Real.exp_pos _
  let X := C(Icc (0 : ℝ) T, Y)
  let rhs (x : X) (t : ℝ) := b (P t) + G (a (P t) • x (P t))
  have cr (x : X) : Continuous (rhs x) :=
    ((continuousOn_iff_continuous_domRestrict.mp hb).comp hp).add
      (lip.continuous.comp ((ha.comp (continuous_subtypeVal.comp hp)).smul
        (x.continuous.comp hp)))
  let solve (x : X) (t : ℝ) := y₀ + ∫ s in (0 : ℝ)..t, rhs x s
  have deriv (x : X) (t : ℝ) : HasDerivAt (solve x) (rhs x t) t :=
    (intervalIntegral.integral_hasDerivAt_right ((cr x).intervalIntegrable 0 t)
      (cr x).stronglyMeasurable.stronglyMeasurableAtFilter (cr x).continuousAt).const_add y₀
  have cs (x : X) : Continuous (solve x) :=
    continuous_iff_continuousAt.mpr fun t => (deriv x t).continuousAt
  let F (x : X) : X :=
    ⟨fun t => (a t)⁻¹ • solve x t, ((ha.inv₀ fun t => (pos t).ne').smul
      (cs x)).comp continuous_subtypeVal⟩
  have contract : ContractingWith (1 / 2 : ℝ≥0) F := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro t
    let g (s : ℝ) := a s * c * (‖x - y‖ / 2)
    have cg : Continuous g := (ha.mul continuous_const).mul continuous_const
    have rhsBound : ∀ᵐ s : ℝ, s ∈ Ioc 0 (t : ℝ) → ‖rhs x s - rhs y s‖ ≤ g s := by
      refine .of_forall fun s hs => ?_
      have st : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans t.property.2⟩
      have h := lip.dist_le_mul (a s • x (P s)) (a s • y (P s))
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul_of_nonneg (pos s).le] at h
      have aux : ‖x (P s) - y (P s)‖ ≤ ‖x - y‖ := ContinuousMap.norm_coe_le_norm (x - y) _
      have eq : (P s : ℝ) = s := by simp [P, projIcc_of_mem hT st]
      unfold rhs
      rw [add_sub_add_left_eq_sub, eq]
      refine h.trans ((mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left aux (pos s).le) K.coe_nonneg).trans ?_)
      unfold g c
      linarith only [mul_nonneg (pos s).le (norm_nonneg (x - y))]
    have anti (s : ℝ) : HasDerivAt (fun z => a z * (‖x - y‖ / 2)) (g s) s := by
      simpa [a, g] using (((hasDerivAt_id' s).const_mul c).exp.mul_const (‖x - y‖ / 2))
    have bnd := intervalIntegral.norm_integral_le_of_norm_le t.property.1 rhsBound
      (cg.intervalIntegrable _ _)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => anti r)
      (cg.intervalIntegrable _ _)] at bnd
    change ‖(a t)⁻¹ • solve x t - (a t)⁻¹ • solve y t‖ ≤ _
    rw [← smul_sub, norm_smul_of_nonneg (inv_pos.mpr (pos t)).le, inv_mul_le_iff₀ (pos t)]
    unfold solve
    rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
      ((cr x).intervalIntegrable _ _) ((cr y).intervalIntegrable _ _)]
    refine bnd.trans ?_
    norm_num
    linarith only [mul_nonneg (pos 0).le (norm_nonneg (x - y))]
  let x := contract.fixedPoint F
  have fix : F x = x := contract.fixedPoint_isFixedPt
  refine ⟨solve x, by simp [solve], fun t ht => ?_⟩
  have val : (a t)⁻¹ • solve x t = x ⟨t, ht⟩ :=
    congrArg (fun f : X => f ⟨t, ht⟩) fix
  have identity : rhs x t = b t + G (solve x t) := by
    simp only [rhs, P, projIcc_of_mem hT ht, ← val, smul_inv_smul₀ (pos t).ne']
  exact identity ▸ deriv x t

end Evolution

section Equation

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {ρ T : ℝ}

/-- C² displacement on [0,T], encoded by velocity and a continuous
acceleration, with one-sided derivatives at either endpoint. -/
def Classical (ρ T : ℝ) (b : ℝ → H) (G : H → H) (u₀ v₀ : H) (u v : ℝ → H) : Prop :=
  u 0 = u₀ ∧ v 0 = v₀ ∧
    (∀ t ∈ Icc 0 T, HasDerivWithinAt u (v t) (Icc 0 T) t) ∧
    (∀ t ∈ Icc 0 T, HasDerivWithinAt v (ρ⁻¹ • (b t - G (u t))) (Icc 0 T) t) ∧
    ContinuousOn (fun t => ρ⁻¹ • (b t - G (u t))) (Icc 0 T)

/-- Existence on the whole interval and uniqueness on that interval. -/
def WellPosed (ρ T : ℝ) (b : ℝ → H) (G : H → H) (u₀ v₀ : H) : Prop :=
  ∃ u v, Classical ρ T b G u₀ v₀ u v ∧ ∀ w z, Classical ρ T b G u₀ v₀ w z →
    EqOn u w (Icc 0 T) ∧ EqOn v z (Icc 0 T)

theorem dynamics (ρ : ℝ) (hT : 0 ≤ T) {b : ℝ → H} (hb : ContinuousOn b (Icc 0 T))
    {G : H → H} {K : ℝ≥0} (hg : LipschitzWith K G) (u₀ v₀ : H) :
    WellPosed ρ T b G u₀ v₀ := by
  let M := ‖ρ⁻¹‖₊ * K
  let L := fun x => ρ⁻¹ • G x
  have hl : LipschitzWith M L := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    unfold L M
    rw [dist_eq_norm, ← smul_sub, norm_smul, dist_eq_norm, NNReal.coe_mul, coe_nnNorm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hg.norm_sub_le _ _) (norm_nonneg _)
  let P := fun x : H × H => (x.2, -L x.1)
  have phase : LipschitzWith (max 1 M) P := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Prod.dist_eq]
    refine max_le ?_ ?_
    · exact (show dist x.2 y.2 ≤ dist x y by rw [Prod.dist_eq]; exact le_max_right _ _).trans
        (le_mul_of_one_le_left dist_nonneg (by simp))
    · exact (hl.neg.dist_le_mul _ _).trans (mul_le_mul (by simp)
        (by rw [Prod.dist_eq]; exact le_max_left _ _) dist_nonneg (by positivity))
  obtain ⟨y, init, diff⟩ := picard hT (fun t => (0, ρ⁻¹ • b t))
    (continuousOn_const.prodMk (continuousOn_const.smul hb)) phase (u₀, v₀)
  let u (t) := (y t).1
  let v (t) := (y t).2
  have hu (t) (ht : t ∈ Icc 0 T) : HasDerivWithinAt u (v t) (Icc 0 T) t := by
    have h : HasDerivAt u (0 + v t) t :=
      (ContinuousLinearMap.fst ℝ H H).hasFDerivAt.comp_hasDerivAt t (diff t ht)
    rw [zero_add] at h
    exact h.hasDerivWithinAt
  have hv (t) (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt v (ρ⁻¹ • (b t - G (u t))) (Icc 0 T) t := by
    have h : HasDerivAt v (ρ⁻¹ • b t + -L (u t)) t :=
      (ContinuousLinearMap.snd ℝ H H).hasFDerivAt.comp_hasDerivAt t (diff t ht)
    rw [smul_sub, sub_eq_add_neg]
    exact h.hasDerivWithinAt
  have cu : ContinuousOn u (Icc 0 T) := fun t ht => (hu t ht).continuousWithinAt
  have initU : u 0 = u₀ := congrArg Prod.fst init
  have initV : v 0 = v₀ := congrArg Prod.snd init
  refine ⟨u, v, ⟨initU, initV, hu, hv, continuousOn_const.smul
    (hb.sub (hg.continuous.comp_continuousOn cu))⟩, ?_⟩
  rintro w z ⟨iw, iz, hw, hz, _⟩
  have accel (t : ℝ) : LipschitzWith M (fun x => ρ⁻¹ • (b t - G x)) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [smul_sub, smul_sub, dist_sub_left]
    exact hl.dist_le_mul _ _
  have equal (t : ℝ) (ht : t ∈ Icc 0 T) : (u t, v t) = (w t, z t) := by
    have h := phase_stability accel hu hv hw hz t ht
    rw [initU, initV, iw, iz, dist_self, zero_mul] at h
    exact dist_eq_zero.mp (le_antisymm h dist_nonneg)
  exact ⟨fun t ht => congrArg Prod.fst (equal t ht), fun t ht => congrArg Prod.snd (equal t ht)⟩

end Equation

/-- The scalar profile is the energy as a function of the normalized
bond extension. The force grows at most linearly. A Lipschitz bound on
the force will be needed only for the existence and uniqueness result. -/
structure Profile where
  value : ℝ → ℝ
  d : ℝ → ℝ
  M : ℝ
  pos : 0 ≤ M
  zero : value 0 = 0
  nonneg : ∀ r, 0 ≤ value r
  derivative : ∀ r, HasDerivAt value (d r) r
  measurable : Measurable d
  growth : ∀ r, |d r| ≤ M * |r|

namespace Profile

variable (p : Profile)

/-- The constitutive profile f(r²) used in both articles. -/
def ofSquare (f f' : ℝ → ℝ) (M : ℝ) (hM : 0 ≤ M) (h0 : f 0 = 0)
    (hp : ∀ x ≥ 0, 0 ≤ f x) (hd : ∀ x ≥ 0, HasDerivAt f (f' x) x)
    (hm : Measurable f') (bound : ∀ x ≥ 0, |f' x| ≤ M) : Profile where
  value r := f (r ^ 2)
  d r := f' (r ^ 2) * (2 * r)
  M := 2 * M
  pos := by positivity
  zero := by simp [h0]
  nonneg r := hp _ (sq_nonneg _)
  derivative r := by
    have h : HasDerivAt (fun x : ℝ => x ^ 2) (2 * r) r := by
      simpa only [Pi.pow_def, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one] using
        (hasDerivAt_id' r).pow 2
    exact (show HasDerivAt (fun x => f (x ^ 2)) (f' (r ^ 2) * (2 * r)) r from
      HasDerivAt.comp (h := fun x : ℝ => x ^ 2) r (hd _ (sq_nonneg r)) h)
  measurable := (hm.comp (measurable_id.pow_const (2 : ℕ))).mul
    (measurable_const.mul measurable_id)
  growth r := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (mul_le_mul_of_nonneg_right (bound _ (sq_nonneg r)) (by positivity)).trans_eq (by ring)

theorem forceZero : p.d 0 = 0 := by
  have h := p.growth 0
  simpa using h

private theorem cont : Continuous p.value :=
  continuous_iff_continuousAt.mpr fun r => (p.derivative r).continuousAt

private theorem slopeBound (a b : ℝ) : |dslope p.value a b| ≤ p.M * (|a| + |b - a|) := by
  obtain ⟨c, hc, eq⟩ : ∃ c, |c - a| ≤ |b - a| ∧ dslope p.value a b = p.d c := by
    rcases lt_trichotomy a b with h | h | h
    · obtain ⟨c, hc, eq⟩ := exists_hasDerivAt_eq_slope p.value p.d h p.cont.continuousOn
        (fun x _ => p.derivative x)
      rw [dslope_of_ne _ h.ne', slope_def_field]
      refine ⟨c, ?_, eq.symm⟩
      rw [abs_of_pos (sub_pos.mpr hc.1), abs_of_pos (sub_pos.mpr h)]
      linarith only [hc.2]
    · subst b
      exact ⟨a, le_rfl, (dslope_same _ _).trans (p.derivative a).deriv⟩
    · obtain ⟨c, hc, eq⟩ := exists_hasDerivAt_eq_slope p.value p.d h p.cont.continuousOn
        (fun x _ => p.derivative x)
      rw [dslope_of_ne _ h.ne, slope_comm, slope_def_field]
      refine ⟨c, ?_, eq.symm⟩
      rw [abs_of_neg (sub_neg.mpr hc.2), abs_of_neg (sub_neg.mpr h)]
      linarith only [hc.1]
  rw [eq]
  refine (p.growth c).trans (mul_le_mul_of_nonneg_left ?_ p.pos)
  exact (show |c| ≤ |a| + |c - a| by simpa using abs_add_le a (c - a)).trans
    (add_le_add_right hc _)

private theorem quadratic (r : ℝ) : ‖p.value r‖ ≤ p.M * r ^ 2 := by
  have eq := sub_smul_dslope p.value 0 r
  rw [p.zero, sub_zero, sub_zero, smul_eq_mul] at eq
  have b := p.slopeBound 0 r
  rw [abs_zero, zero_add, sub_zero] at b
  rw [eq.symm, Real.norm_eq_abs, abs_mul]
  refine (mul_le_mul_of_nonneg_left b (abs_nonneg _)).trans_eq ?_
  rw [mul_left_comm, ← sq, sq_abs]

private def err (a b : ℝ) := dslope p.value a b - p.d a

private theorem errBound (a b : ℝ) :
    |p.err a b| ≤ 2 * p.M * |a| + p.M * |b - a| := by
  unfold err
  apply (abs_sub _ _).trans
  linarith only [p.slopeBound a b, p.growth a]

private theorem errZero (a : ℝ) : p.err a a = 0 := by
  rw [err, dslope_same, (p.derivative a).deriv, sub_self]

private theorem errCont (a : ℝ) : ContinuousAt (p.err a) a :=
  (continuousAt_dslope_same.mpr (p.derivative a).differentiableAt).sub continuousAt_const

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

local notation "Z" => Lp ℝ 2 μ

private theorem errMeas (x y : Z) : Measurable (fun z => p.err (x z) (y z)) := by
  have mx := (Lp.stronglyMeasurable x).measurable
  have my := (Lp.stronglyMeasurable y).measurable
  have m : Measurable (fun z => if y z = x z then 0 else
      (p.value (y z) - p.value (x z)) / (y z - x z) - p.d (x z)) :=
    Measurable.ite (measurableSet_eq_fun my mx) measurable_const
      ((((p.cont.measurable.comp my).sub (p.cont.measurable.comp mx)).div
        (my.sub mx)).sub (p.measurable.comp mx))
  convert m using 1
  funext z
  by_cases h : y z = x z
  · rw [ite_eq_left h, h, p.errZero]
  · rw [ite_eq_right h, err, dslope_of_ne _ h, slope_def_field]

private theorem errLp (x y : Z) : MemLp (fun z => p.err (x z) (y z)) 2 μ := by
  apply (((Lp.memLp x).norm.const_mul (2 * p.M)).add
    (((Lp.memLp y).sub (Lp.memLp x)).norm.const_mul p.M)).mono'
    (p.errMeas x y).aestronglyMeasurable
  exact .of_forall fun z => by
    simpa only [Real.norm_eq_abs, Pi.add_apply, Pi.sub_apply] using p.errBound (x z) (y z)

private def errField (x y : Z) := (p.errLp x y).toLp _

private theorem errSq (x y : Z) :
    ‖p.errField x y‖ ^ 2 = ∫ z, p.err (x z) (y z) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(p.errLp x y).coeFn_toLp] with z hz
  rw [errField, hz, Real.inner_apply, sq]

private theorem errLimit (x : Z) : Tendsto (fun y => ‖p.errField x y‖) (𝓝 x) (𝓝 0) := by
  let r (a b : ℝ) := max 0 ((p.err a b) ^ 2 - 2 * p.M ^ 2 * (b - a) ^ 2)
  have bound (a b : ℝ) : ‖r a b‖ ≤ 8 * p.M ^ 2 * a ^ 2 := by
    rw [Real.norm_of_nonneg (le_max_left _ _ : 0 ≤ r a b)]
    apply max_le (by positivity)
    have h := pow_le_pow_left₀ (abs_nonneg _) (p.errBound a b) 2
    rw [sq_abs] at h
    have j := sq_nonneg (2 * p.M * |a| - p.M * |b - a|)
    nlinarith only [h, j, congrArg (fun t => p.M ^ 2 * t) (sq_abs a),
      congrArg (fun t => p.M ^ 2 * t) (sq_abs (b - a))]
  have meas (y : Z) : Measurable fun z => r (x z) (y z) :=
    measurable_const.max (((p.errMeas x y).pow_const (2 : ℕ)).sub
      (measurable_const.mul (((Lp.stronglyMeasurable y).measurable.sub
        (Lp.stronglyMeasurable x).measurable).pow_const (2 : ℕ))))
  have dct : Tendsto (fun y : Z => ∫ z, r (x z) (y z) ∂μ) (𝓝 x) (𝓝 0) := by
    apply tendsto_of_subseq_tendsto
    intro y hy
    obtain ⟨ns, _, hns⟩ := (tendstoInMeasure_of_tendsto_Lp hy).exists_seq_tendsto_ae
    refine ⟨ns, ?_⟩
    rw [← integral_zero (α := X) (μ := μ) (G := ℝ)]
    refine tendsto_integral_filter_of_dominated_convergence (fun z => 8 * p.M ^ 2 * x z ^ 2)
      (.of_forall fun n => (meas _).aestronglyMeasurable) (.of_forall fun n =>
        .of_forall fun z => bound _ _) ((Lp.memLp x).integrable_sq.const_mul _) ?_
    filter_upwards [hns] with z hz
    have lim := (p.errCont (x z)).tendsto.comp hz
    have hsq := ((hz.sub (tendsto_const_nhds (x := x z))).pow 2).const_mul (2 * p.M ^ 2)
    simpa [r, Function.comp_def, p.errZero] using
      (tendsto_const_nhds (x := (0 : ℝ))).max ((lim.pow 2).sub hsq)
  have hs : Tendsto (fun y : Z => ‖p.errField x y‖ ^ 2) (𝓝 x) (𝓝 0) := by
    have hlim : Tendsto (fun y : Z => 2 * p.M ^ 2 * ‖y - x‖ ^ 2) (𝓝 x) (𝓝 0) := by
      simpa using (((tendsto_id (x := 𝓝 x)).sub
        (tendsto_const_nhds (x := x))).norm.pow 2).const_mul (2 * p.M ^ 2)
    have sumlim := dct.add hlim
    rw [zero_add] at sumlim
    refine squeeze_zero (fun y => sq_nonneg _) (fun y => ?_) sumlim
    rw [p.errSq]
    have j : Integrable (fun z => r (x z) (y z)) μ :=
      ((Lp.memLp x).integrable_sq.const_mul (8 * p.M ^ 2)).mono'
        (meas y).aestronglyMeasurable (.of_forall fun _ => bound _ _)
    have b : ‖y - x‖ ^ 2 = ∫ z, (y z - x z) ^ 2 ∂μ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub y x] with z hz
      rw [hz, Real.inner_apply, Pi.sub_apply, sq]
    have k : Integrable (fun z => (y z - x z) ^ 2) μ :=
      ((Lp.memLp y).sub (Lp.memLp x)).integrable_sq
    rw [b, ← integral_const_mul, ← integral_add j (k.const_mul _)]
    apply integral_mono (p.errLp x y).integrable_sq (j.add (k.const_mul _))
    intro z
    exact sub_le_iff_le_add.mp (le_max_right _ _)
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hs.sqrt

theorem forceLp (x : Z) : MemLp (fun z => p.d (x z)) 2 μ :=
  ((Lp.memLp x).norm.const_mul p.M).mono'
    (p.measurable.comp (Lp.stronglyMeasurable x).measurable).aestronglyMeasurable
    (.of_forall fun z => by simpa [Real.norm_eq_abs] using p.growth (x z))

def forceField (x : Z) := (p.forceLp x).toLp _

private theorem finite (x : Z) : Integrable (fun z => p.value (x z)) μ :=
  ((Lp.memLp x).integrable_sq.const_mul p.M).mono'
    (p.cont.measurable.comp (Lp.stronglyMeasurable x).measurable).aestronglyMeasurable
    (.of_forall fun z => p.quadratic (x z))

private def potential (x : Z) : ℝ := ∫ z, p.value (x z) ∂μ

/-- Differentiation under the bond integral. A linear growth bound
on the continuous scalar force suffices for this step. -/
private theorem firstVariation (x : Z) : HasFDerivAt p.potential (innerSL ℝ (p.forceField x)) x := by
  have eq (y : Z) : p.potential y - p.potential x - innerSL ℝ (p.forceField x) (y - x) =
      ⟪p.errField x y, y - x⟫ := by
    change (∫ z, p.value (y z) ∂μ) - (∫ z, p.value (x z) ∂μ) - ⟪p.forceField x, y - x⟫ = _
    rw [L2.inner_def, L2.inner_def, ← integral_sub (p.finite y) (p.finite x),
      ← integral_sub (show Integrable (fun z => p.value (y z) - p.value (x z)) μ from
        (p.finite y).sub (p.finite x)) (L2.integrable_inner (𝕜 := ℝ) (p.forceField x) (y - x))]
    apply integral_congr_ae
    filter_upwards [(p.errLp x y).coeFn_toLp, (p.forceLp x).coeFn_toLp,
      Lp.coeFn_sub y x] with z he hf hy
    simp only [forceField, errField, he, hf, hy, Real.inner_apply, Pi.sub_apply]
    rw [err, ← sub_smul_dslope p.value (x z) (y z), smul_eq_mul]
    ring
  rw [hasFDerivAt_iff_tendsto]
  refine squeeze_zero (fun y => by positivity) (fun y => ?_) (p.errLimit x)
  rw [eq]
  by_cases h : y = x
  · simp [h]
  rw [inv_mul_le_iff₀ (norm_sub_pos_iff.mpr h), mul_comm]
  exact norm_inner_le_norm _ _

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Integrate the stored profile against the weighted bond measure. -/
def energy (D : H →L[ℝ] Z) (u : H) : ℝ := ∫ z, p.value (D u z) ∂μ

/-- The first variation keeps both endpoints of the bond through D*. -/
def gradient (D : H →L[ℝ] Z) (u : H) : H :=
  D.adjoint (p.forceField (D u))

theorem pairing (D : H →L[ℝ] Z) (u v : H) :
    ⟪p.gradient D u, v⟫ = ∫ z, p.d (D u z) * D v z ∂μ := by
  rw [gradient, ContinuousLinearMap.adjoint_inner_left, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(p.forceLp (D u)).coeFn_toLp] with z hz
  rw [forceField, hz, Real.inner_apply]

theorem energyDiff (D : H →L[ℝ] Z) (u : H) :
    HasFDerivAt (p.energy D) (innerSL ℝ (p.gradient D u)) u := by
  have eq : innerSL ℝ (p.gradient D u) = (innerSL ℝ (p.forceField (D u))).comp D := by
    ext v
    exact ContinuousLinearMap.adjoint_inner_left D v (p.forceField (D u))
  rw [eq]
  exact (p.firstVariation (D u)).comp u D.hasFDerivAt

theorem gradientLip (D : H →L[ℝ] Z) {K : ℝ≥0} (hg : LipschitzWith K p.d) :
    LipschitzWith (‖D.adjoint‖₊ * (K * ‖D‖₊)) (p.gradient D) := by
  have eq : p.forceField (μ := μ) = hg.compLp p.forceZero := by
    funext w
    apply Lp.ext
    exact ((p.forceLp w).coeFn_toLp).trans (hg.coeFn_compLp p.forceZero w).symm
  unfold gradient
  rw [eq]
  exact D.adjoint.lipschitzWith.comp ((hg.lipschitzWith_compLp p.forceZero).comp D.lipschitzWith)

theorem wellPosed (D : H →L[ℝ] Z) {K : ℝ≥0} (hg : LipschitzWith K p.d)
    {T : ℝ} (ρ : ℝ) (hT : 0 ≤ T) {b : ℝ → H} (hb : ContinuousOn b (Icc 0 T))
    (u₀ v₀ : H) : WellPosed ρ T b (p.gradient D) u₀ v₀ :=
  dynamics ρ hT hb (p.gradientLip D hg) u₀ v₀

theorem trajectory (D : H →L[ℝ] Z) {T ρ : ℝ} (hρ : 0 < ρ) {b u v : ℝ → H} {u₀ v₀ : H}
    (sol : Classical ρ T b (p.gradient D) u₀ v₀ u v) :
    Motion ρ T b (p.energy D) u v (fun t => ρ⁻¹ • (b t - p.gradient D (u t)))
      (fun t => p.gradient D (u t)) := by
  refine ⟨sol.2.2.1, sol.2.2.2.1, fun _ _ => p.energyDiff D _, fun _ _ => ?_,
    fun _ _ => integral_nonneg fun z => p.nonneg _⟩
  rw [smul_inv_smul₀ hρ.ne', add_sub_cancel]

end Profile

section Bonds

variable {X V : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {D : Set X}

/-- The measure m includes the influence function and positive horizon
normalization. The integrability condition is its inverse-length moment. -/
structure Interaction (X V : Type*) [NormedAddCommGroup X] [MeasurableSpace X]
    [NormedAddCommGroup V] [MeasurableSpace V] where
  m : Measure X
  sfinite : SFinite m
  finite : Integrable (fun z => ‖z‖⁻¹) m
  e : X → V
  direction : Measurable e
  unit : ∀ z, ‖e z‖ ≤ 1

namespace Interaction

variable (k : Interaction X V)

local notation "H" => Lp V 2 (volume.restrict D)

def field (u : H) : X → V := D.indicator u

def strain (u : H) (q : X × X) : ℝ :=
  ⟪k.e q.1, field u (q.2 + q.1) - field u q.2⟫ / Real.sqrt ‖q.1‖

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem square (hD : MeasurableSet D) (u : H) :
    Integrable (fun x => ‖field u x‖ ^ 2) ∧ (∫ x, ‖field u x‖ ^ 2) = ‖u‖ ^ 2 := by
  have eq : (fun x => ‖field u x‖ ^ 2) = D.indicator (fun x => ‖u x‖ ^ 2) := by
    funext x
    by_cases h : x ∈ D <;> simp [field, h]
  rw [eq, integral_indicator hD, ← real_inner_self_eq_norm_sq u, L2.inner_def]
  refine ⟨(integrable_indicator_iff hD).mpr ?_, integral_congr_ae (.of_forall fun x =>
    (real_inner_self_eq_norm_sq _).symm)⟩
  exact (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)

private theorem measurable (hD : MeasurableSet D) (u : H) :
    Measurable (k.strain u) := by
  have h : Measurable (field u) := (Lp.stronglyMeasurable u).measurable.indicator hD
  exact (((k.direction.comp measurable_fst).stronglyMeasurable.inner
    ((h.comp (measurable_snd.add measurable_fst)).sub (h.comp measurable_snd)).stronglyMeasurable).measurable).div
      measurable_fst.norm.sqrt

omit [FiniteDimensional ℝ V] [BorelSpace V] in
private theorem pointwise (u : H) (z x : X) :
    k.strain u (z,x) ^ 2 ≤ ‖z‖⁻¹ * (2 * (‖field u (x + z)‖ ^ 2 + ‖field u x‖ ^ 2)) := by
  let a := field u (x + z)
  let b := field u x
  have h : |⟪k.e z, a - b⟫| ≤ ‖a‖ + ‖b‖ := by
    rw [← Real.norm_eq_abs]
    exact (norm_inner_le_norm _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (k.unit _)).trans (norm_sub_le _ _))
  have j := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at j
  change (⟪k.e z, a - b⟫ / Real.sqrt ‖z‖) ^ 2 ≤ _
  rw [div_pow, Real.sq_sqrt (norm_nonneg _), div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change _ ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2)
  linarith only [j, sq_nonneg (‖a‖ - ‖b‖)]

def measure (S : Set X) := k.m.prod (volume.restrict S)

theorem estimate (hD : MeasurableSet D) (S : Set X) (u : H) :
    MemLp (k.strain u) 2 (k.measure S) ∧
      (∫ q, k.strain u q ^ 2 ∂k.measure S) ≤ (4 * ∫ z, ‖z‖⁻¹ ∂k.m) * ‖u‖ ^ 2 := by
  let f (z x : X) := ‖z‖⁻¹ * (2 * (‖field u (x + z)‖ ^ 2 + ‖field u x‖ ^ 2))
  obtain ⟨i, eq⟩ := square hD u
  have row (z : X) : Integrable (f z) ∧ (∫ x, f z x) = ‖z‖⁻¹ * (4 * ‖u‖ ^ 2) := by
    have ii : Integrable (fun x => ‖field u (x + z)‖ ^ 2) :=
      i.comp_add_right z
    refine ⟨((ii.add i).const_mul 2).const_mul _, ?_⟩
    unfold f
    rw [integral_const_mul, integral_const_mul, integral_add ii i,
      integral_add_right_eq_self (fun x => ‖field u x‖ ^ 2) z, eq]
    ring
  let g (q : X × X) := k.strain u q ^ 2
  have gm : Measurable g := (k.measurable hD u).pow_const (2 : ℕ)
  have small (z : X) : IntegrableOn (fun x => g (z,x)) S ∧
      (∫ x in S, g (z,x)) ≤ ‖z‖⁻¹ * (4 * ‖u‖ ^ 2) := by
    have a : IntegrableOn (fun x => g (z,x)) S := by
      apply (row z).1.integrableOn.mono' (gm.comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      refine .of_forall fun x => ?_
      change ‖k.strain u (z,x) ^ 2‖ ≤ _
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact k.pointwise u z x
    refine ⟨a, ?_⟩
    rw [← (row z).2]
    exact (integral_mono a (row z).1.integrableOn (k.pointwise u z)).trans
      (setIntegral_le_integral (row z).1 (.of_forall fun x => by unfold f; positivity))
  have outer : Integrable (fun z => ∫ x in S, g (z,x)) k.m := by
    apply (k.finite.mul_const (4 * ‖u‖ ^ 2)).mono'
      gm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    refine .of_forall fun z => ?_
    rw [Real.norm_of_nonneg (integral_nonneg fun x => sq_nonneg _)]
    exact (small z).2
  have gi : Integrable g (k.measure S) := by
    apply (integrable_prod_iff gm.aestronglyMeasurable).mpr
    refine ⟨.of_forall fun z => (small z).1, ?_⟩
    simpa only [g, Real.norm_of_nonneg (sq_nonneg _)] using outer
  refine ⟨(memLp_two_iff_integrable_sq (k.measurable hD u).aestronglyMeasurable).mpr gi, ?_⟩
  change (∫ q, g q ∂k.m.prod (volume.restrict S)) ≤ _
  let := k.sfinite
  rw [integral_prod g gi]
  refine (integral_mono outer (k.finite.mul_const (4 * ‖u‖ ^ 2)) (fun z => (small z).2)).trans_eq ?_
  rw [integral_mul_const]
  ring

private theorem strainAdd (hD : MeasurableSet D) (S : Set X) (u v : H) :
    k.strain (u + v) =ᵐ[k.measure S] k.strain u + k.strain v := by
  have ext : field (u + v) =ᵐ[volume] field u + field v := by
    have h := (ae_eq_restrict_iff_indicator_ae_eq hD).mp (Lp.coeFn_add u v)
    filter_upwards [h] with x hx
    unfold field
    rw [hx]
    by_cases hm : x ∈ D <;> simp [hm]
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (k.measurable hD _)
    ((k.measurable hD _).add (k.measurable hD _)))).mpr ?_
  refine .of_forall fun z => ae_restrict_of_ae ?_
  filter_upwards [ext, (measurePreserving_add_right volume z).quasiMeasurePreserving.ae ext]
    with x hx hz
  simp only [strain, hz, hx, Pi.add_apply, add_sub_add_comm, inner_add_right, add_div]

private theorem strainSmul (hD : MeasurableSet D) (S : Set X) (u : H) (c : ℝ) :
    k.strain (c • u) =ᵐ[k.measure S] c • k.strain u := by
  have ext : field (c • u) =ᵐ[volume] c • field u := by
    have h := (ae_eq_restrict_iff_indicator_ae_eq hD).mp (Lp.coeFn_smul c u)
    filter_upwards [h] with x hx
    unfold field
    rw [hx]
    by_cases hm : x ∈ D <;> simp [hm]
  refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (k.measurable hD _)
    (measurable_const.mul (k.measurable hD _)))).mpr ?_
  refine .of_forall fun z => ae_restrict_of_ae ?_
  filter_upwards [ext, (measurePreserving_add_right volume z).quasiMeasurePreserving.ae ext]
    with x hx hz
  simp only [strain, hz, hx, Pi.smul_apply, ← smul_sub, real_inner_smul_right, Pi.mul_apply,
    mul_div_assoc]

def linear (hD : MeasurableSet D) (S : Set X) : H →ₗ[ℝ] Lp ℝ 2 (k.measure S) :=
  let f := fun u : H => (k.estimate hD S u).1.toLp _
  have repr (u) : ⇑(f u) =ᵐ[k.measure S] k.strain u := (k.estimate hD S u).1.coeFn_toLp
  { toFun := f
    map_add' := by
      intro u v
      apply Lp.ext
      filter_upwards [repr (u + v), repr u, repr v, Lp.coeFn_add (f u) (f v),
        k.strainAdd hD S u v] with x hx hu hv hs h
      simp only [hx, hs, h, Pi.add_apply, hu, hv]
    map_smul' := by
      intro c u
      apply Lp.ext
      filter_upwards [repr (c • u), repr u, Lp.coeFn_smul c (f u),
        k.strainSmul hD S u c] with x hx hu hs h
      simp only [RingHom.id_apply, hx, hs, h, Pi.smul_apply, hu] }

theorem bounded (hD : MeasurableSet D) (S : Set X) (u : H) :
    ‖k.linear hD S u‖ ≤ Real.sqrt (4 * ∫ z, ‖z‖⁻¹ ∂k.m) * ‖u‖ := by
  have eq : ‖k.linear hD S u‖ ^ 2 = ∫ q, k.strain u q ^ 2 ∂k.measure S := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    have rep : ⇑(k.linear hD S u) =ᵐ[k.measure S] k.strain u := (k.estimate hD S u).1.coeFn_toLp
    filter_upwards [rep] with q hq
    rw [hq, Real.inner_apply, sq]
  have hn : 0 ≤ 4 * ∫ z, ‖z‖⁻¹ ∂k.m := mul_nonneg (by norm_num)
    (integral_nonneg fun z => by positivity)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [eq, mul_pow, Real.sq_sqrt hn]
  exact (k.estimate hD S u).2

/-- The normalized scalar or longitudinal strain, on the body with
zero exterior values. S selects the base points for the energy. -/
def operator (hD : MeasurableSet D) (S : Set X) : H →L[ℝ] Lp ℝ 2 (k.measure S) :=
  (k.linear hD S).mkContinuous _ (k.bounded hD S)

theorem operator_coe (hD : MeasurableSet D) (S : Set X) (u : H) :
    ⇑(k.operator hD S u) =ᵐ[k.measure S] k.strain u := (k.estimate hD S u).1.coeFn_toLp

theorem energy (hD : MeasurableSet D) (S : Set X) (p : Profile) (u : H) :
    p.energy (k.operator hD S) u = ∫ q, p.value (k.strain u q) ∂k.measure S := by
  unfold Profile.energy
  apply integral_congr_ae
  filter_upwards [k.operator_coe hD S u] with q h
  rw [h]

theorem force (hD : MeasurableSet D) (S : Set X) (p : Profile) (u v : H) :
    ⟪p.gradient (k.operator hD S) u, v⟫ =
      ∫ q, p.d (k.strain u q) * k.strain v q ∂k.measure S := by
  rw [p.pairing]
  apply integral_congr_ae
  filter_upwards [k.operator_coe hD S u, k.operator_coe hD S v] with q hu hv
  rw [hu, hv]

end Interaction

end Bonds

end NonLocalLib.Application.P18P19.BondFlow

end
