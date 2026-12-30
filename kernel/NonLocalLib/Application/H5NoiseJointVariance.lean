module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Integration
public import NonLocalLib.Application.H5ClockPair
public import NonLocalLib.Application.H5NoiseRefinedTime
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H5, the quadratic discrepancy of driven increments
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

variable {U : Type*} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
    {Y : U → ℝ} {V : Type*} [MeasurableSpace V] {ν : Measure V} {f : V → ℝ}
    {t h q : ℝ}

theorem center_remainder (hh : 0 ≤ h) (hq : 0 ≤ q)
    (hi : Integrable (fun v => (f v)^2) ν) :
    Tendsto (fun t : ℝ =>
      -2 * (t⁻¹)^2 * (Complex.exp (centeredExponent h q ν f t) - 1 -
        centeredExponent h q ν f t).re) (𝓝[>] 0) (𝓝 0) := by
  let C := 3*h*(q+(∫ v, (f v)^2 ∂ν))
  have hc (t) : ‖centeredExponent h q ν f t‖ ≤ C*t^2 :=
    centered_bound hh hq hi le_rfl t
  have ht (c : ℝ) : Tendsto (fun t : ℝ => c*t^2) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Continuous (fun t : ℝ => c*t^2) := by fun_prop
    simpa using h0.continuousWithinAt (x:=0) (s:=Ioi 0) |>.tendsto
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) ?_ (ht (2*C^2))
  filter_upwards [(ht C).eventually_le_const zero_lt_one,self_mem_nhdsWithin] with t hs hp
  have hb := (Complex.abs_re_le_norm _).trans
    (Complex.norm_exp_sub_one_sub_id_le ((hc t).trans hs))
  have ht' : 0 < t := hp
  rw [sub_zero, Real.norm_eq_abs, abs_mul, abs_mul, abs_neg,
    abs_of_pos (by norm_num : (0:ℝ)<2), abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (hb.trans (pow_le_pow_left₀ (norm_nonneg _) (hc t) 2))
    (by positivity : 0 ≤ (2:ℝ)*(t⁻¹)^2)).trans_eq ?_
  field_simp

theorem Projection.second (hp : Projection μ Y ν f h q) (hy : Measurable Y)
    (hf : Measurable f) :
    (∫ w, (Y w)^2 ∂μ) = h * (q + ∫ v, (f v)^2 ∂ν) := by
  have hy' := ((hp.quiet le_rfl).moment hy
    (by have := hp.time; have := hp.gauss; positivity)).1
  have hs : Integrable (fun w => (Y w)^2) μ := by
    simpa using (memLp_two_iff_integrable_sq_norm hy.aestronglyMeasurable).mp hy'
  have hu := (center_remainder hp.time hp.gauss hp.finite).add
    (((integrated_chord hf hp.finite).const_add q).const_mul h)
  rw [zero_add] at hu
  refine tendsto_nhds_unique (integrated_chord hy hs) (hu.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  rw [chord_identity hy, hp.exponent, jump_chord hf hp.finite]
  simp only [Complex.sub_re, Complex.one_re]
  have hr : (centeredExponent h q ν f t).re =
      h * ((jumpExponent ν f t).re - q*t^2/2) := by
    simp only [centeredExponent, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.sub_re]
  rw [hr]
  field_simp
  ring

#print axioms center_remainder
#print axioms Projection.second

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    {μ : Measure U} [IsProbabilityMeasure μ] {ν : Measure V}
    {n p : ℕ} {π : E →L[ℝ] H} {e : Axes H n}
    {k : E → U → E} {v : E → E} {σ : E → Fin p → E} {q : E → V → E}
    {h C : ℝ}
variable {Y : U → E} {b : E} {s : Fin p → E} {f : V → E}

theorem IncrementLaw.ito (hy : IncrementLaw μ ν Y b s f h) (hm : Measurable Y)
    (hh : 0 ≤ h) (hf : Measurable f) (hi : Integrable (fun a => ‖f a‖^2) ν)
    (π : E →L[ℝ] H) (e : Axes H n) :
    MemLp (fun w => π (Y w) - h • π b) 2 μ ∧
    (∫ w, π (Y w) - h • π b ∂μ) = 0 ∧
    (∫ w, ‖π (Y w) - h • π b‖^2 ∂μ) =
      h * ((∑ j, ‖π (s j)‖^2) + (∫ a, ‖π (f a)‖^2 ∂ν)) := by
  have hc := hy.pulses hm hh hf hi π e le_rfl
  have hg : StronglyMeasurable (fun w => π (Y w) - h • π b) :=
    (π.continuous.comp_stronglyMeasurable hm.stronglyMeasurable).sub stronglyMeasurable_const
  refine ⟨(hc.squares hg).1, hc.mean hg, ?_⟩
  let ξ := fun i => (e.atIndex i).comp π
  let g := fun i w => ξ i (Y w) - h*ξ i b
  have mg (i) : Measurable (g i) := ((ξ i).continuous.measurable.comp hm).sub_const _
  have hp (i) := hy.scalar hm hh (ξ i) (mapped_square hf hi _)
  have hi' (i) : Integrable (fun w => (g i w)^2) μ := by
    have hv := (((hp i).quiet le_rfl).moment (mg i)
      (by unfold varForm; positivity)).1
    simpa [g] using (memLp_two_iff_integrable_sq_norm (mg i).aestronglyMeasurable).mp hv
  simp_rw [e.parseval (π (Y _) - h • π b)]
  simp only [map_sub, map_smul, smul_eq_mul]
  change (∫ w, ∑ i, (g i w)^2 ∂μ) = _
  rw [integral_finsetSum Finset.univ (fun i _ => hi' i), ← e.gaussian π s,
    ← e.jumps π hf hi, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ =>
    (hp i).second (mg i) ((ξ i).continuous.measurable.comp hf)

#print axioms IncrementLaw.ito

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open ProbabilityTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    {μ : Measure U} [IsProbabilityMeasure μ] {ν : Measure V}
    {n p : ℕ} {π : E →L[ℝ] H} {e : Axes H n}
    {k : E → U → E} {v : E → E} {σ : E → Fin p → E} {q : E → V → E}
    {h C : ℝ}
variable {Y : U → E} {b : E} {s : Fin p → E} {f : V → E}

variable {r : ℝ≥0} {G : U → Fin p → ℝ}

/-- The coordinates are independent increments of standard Brownian
motions on one interval. This includes the zero-length interval. -/
structure GaussianBlock (μ : Measure U) (G : U → Fin p → ℝ) (r : ℝ≥0) : Prop where
  measured : Measurable G
  independent : iIndepFun (fun i u => G u i) μ
  law : ∀ i, μ.map (fun u => G u i) = gaussianReal 0 r

omit [IsProbabilityMeasure μ] in
theorem GaussianBlock.frequency (hg : GaussianBlock μ G r) (a : Fin p → ℝ) :
    (∫ u, Complex.exp (∑ i, (a i : ℂ)*(G u i : ℂ)*Complex.I) ∂μ) =
      Complex.exp (-((r:ℝ):ℂ) * (∑ i, (a i : ℂ)^2)/2) := by
  let g := fun i (x : ℝ) => Complex.exp ((a i:ℂ)*(x:ℂ)*Complex.I)
  have hm (i) : Measurable (g i) := by unfold g; fun_prop
  have hf (i) : Measurable (fun u => G u i) := (measurable_pi_apply _).comp hg.measured
  have hp (i) :
      (∫ u, (g i ∘ fun u => G u i) u ∂μ) =
        Complex.exp (-((r:ℝ):ℂ) * (a i:ℂ)^2/2) := by
    simp only [Function.comp_apply]
    rw [← integral_map (hf i).aemeasurable (hm i).aestronglyMeasurable, hg.law i]
    unfold g
    rw [← charFun_apply_real,charFun_gaussianReal]
    simp [neg_div]
  have hi := hg.independent.comp g hm
  simp_rw [Complex.exp_sum]
  refine (iIndepFun.integral_fun_prod_eq_prod_integral hi
    (fun i => ((hm i).comp (hf i)).aestronglyMeasurable)).trans ?_
  simp only [hp,← Complex.exp_sum, ← Finset.sum_div, ← Finset.mul_sum]

def gaussianMove (s : Fin p → E) (w : Fin p → ℝ) := ∑ i, w i • s i

omit [SecondCountableTopology E] in
theorem measurable_gaussianMove (s : Fin p → E) : Measurable (gaussianMove s) := by
  exact (show Continuous (gaussianMove s) by unfold gaussianMove; fun_prop).measurable

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [IsProbabilityMeasure μ] in
theorem GaussianBlock.projected (hg : GaussianBlock μ G r) (s : Fin p → E)
    (ξ : StrongDual ℝ E) :
    (∫ u, Complex.exp (freq ξ (gaussianMove s (G u))) ∂μ) =
      Complex.exp (-((r:ℝ):ℂ) * ((varForm s ξ/2:ℝ):ℂ)) := by
  have h (w) : freq ξ (gaussianMove s w) =
      ∑ i, (ξ (s i):ℂ) * (w i : ℂ) * Complex.I := by
    rw [freq_eq,gaussianMove,map_sum,Complex.ofReal_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,Complex.ofReal_mul,mul_comm (w i:ℂ)]
  simp_rw [h]
  rw [hg.frequency (fun i => ξ (s i))]
  simp only [varForm,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_pow,
    Complex.ofReal_ofNat,mul_div_assoc]

#print axioms GaussianBlock.frequency
#print axioms measurable_gaussianMove
#print axioms GaussianBlock.projected

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {D : Set (Phase X)} {L : Family X} {f : Payoff X} {C s t : ℝ}

open ProbabilityTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω U : Type*} [mΩ : MeasurableSpace Ω] [mU : MeasurableSpace U]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Frozen X} {π : (X × ℝ) →L[ℝ] H} {r a : ℝ≥0} {m i : ℕ}
    {z : X × ℝ} {P : Measure (Path X)} {B R δ ε c : ℝ}
variable {M J : X × ℝ → Measure (X × ℝ)} {du : Measure ℝ≥0}
variable {V : Type*} [MeasurableSpace V] {ν : Measure V}
    {n p : ℕ} {e : Axes H n}
    {v : X × ℝ → X × ℝ} {σ : X × ℝ → Fin p → X × ℝ}
    {q : X × ℝ → V → X × ℝ}
variable {k : (X × ℝ) → U → X × ℝ} {μ₀ : Measure U} [IsProbabilityMeasure μ₀]
    {b : X × ℝ → X × ℝ} {h : ℝ}

def centeredBlock (π : X × ℝ →L[ℝ] H) (v : X × ℝ → X × ℝ)
    (k : X × ℝ → U → X × ℝ) (h : ℝ) (p : (X × ℝ) × U) : H :=
  π (k p.1 p.2) - h • π (v p.1)

def jointBlock (π : X × ℝ →L[ℝ] H) (v : X × ℝ → X × ℝ)
    (k : X × ℝ → U → X × ℝ) (h : ℝ) (p : ((X × ℝ) × (X × ℝ)) × U) : H :=
  centeredBlock π v k h (p.1.1,p.2) - centeredBlock π v k h (p.1.2,p.2)

omit [CompleteSpace H] [IsProbabilityMeasure μ₀] in
theorem CommonNoise.regular_block (hk : CommonNoise μ₀ ν k v σ q h)
    (hv : Continuous (fun z => π (v z))) :
    StronglyMeasurable (centeredBlock π v k h) := by
  exact (π.continuous.comp_stronglyMeasurable hk.jointly.stronglyMeasurable).sub
    ((hv.comp_stronglyMeasurable measurable_fst.stronglyMeasurable).const_smul h)

omit [CompleteSpace H] [IsProbabilityMeasure μ₀] in
theorem CommonNoise.regular_pair (hk : CommonNoise μ₀ ν k v σ q h)
    (hv : Continuous (fun z => π (v z))) :
    StronglyMeasurable (jointBlock π v k h) := by
  have h0 := hk.regular_block hv
  exact (h0.comp_measurable (measurable_fst.fst.prodMk measurable_snd)).sub
    (h0.comp_measurable (measurable_fst.snd.prodMk measurable_snd))

theorem CommonNoise.pair_second (hk : CommonNoise μ₀ ν k v σ q h)
    (hl : LipschitzNoise ν π b σ q C) (e : Axes H n) (hh : 0 ≤ h)
    (x y : X × ℝ) :
    MemLp (fun w => jointBlock π v k h ((x,y),w)) 2 μ₀ ∧
    (∫ w, jointBlock π v k h ((x,y),w) ∂μ₀) = 0 ∧
    (∫ w, ‖jointBlock π v k h ((x,y),w)‖^2 ∂μ₀) = h * noiseCost π ν σ q x y := by
  have h0 := (hk.coupled x y).ito ((hk.eval x).sub (hk.eval y)) hh
    ((hl.measurable x).sub (hl.measurable y)) (hl.difference x y) π e
  have eq (w) : jointBlock π v k h ((x,y),w) =
      π ((k x - k y) w) - h • π (v x - v y) := by
    simp only [jointBlock, centeredBlock, Pi.sub_apply, map_sub, smul_sub]
    abel
  simp_rw [eq]
  exact h0

#print axioms CommonNoise.regular_block
#print axioms CommonNoise.regular_pair
#print axioms CommonNoise.pair_second

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {D : Set (Phase X)} {L : Family X} {f : Payoff X} {C s t : ℝ}

open ProbabilityTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω U : Type*} [mΩ : MeasurableSpace Ω] [mU : MeasurableSpace U]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Frozen X} {π : (X × ℝ) →L[ℝ] H} {r a : ℝ≥0} {m i : ℕ}
    {z : X × ℝ} {P : Measure (Path X)} {B R δ ε c : ℝ}
variable {M J : X × ℝ → Measure (X × ℝ)} {du : Measure ℝ≥0}
variable {V : Type*} [MeasurableSpace V] {ν : Measure V}
    {n p : ℕ} {e : Axes H n}
    {v : X × ℝ → X × ℝ} {σ : X × ℝ → Fin p → X × ℝ}
    {q : X × ℝ → V → X × ℝ}
variable {k : (X × ℝ) → U → X × ℝ} {μ₀ : Measure U} [IsProbabilityMeasure μ₀]
    {b : X × ℝ → X × ℝ} {h : ℝ}

def singleCost (π : X × ℝ →L[ℝ] H) (ν : Measure V)
    (σ : X × ℝ → Fin p → X × ℝ) (q : X × ℝ → V → X × ℝ)
    (x : X × ℝ) := (∑ j, ‖π (σ x j)‖^2) + ∫ a, ‖π (q x a)‖^2 ∂ν

theorem CommonNoise.single_second (hk : CommonNoise μ₀ ν k v σ q h)
    (hl : LipschitzNoise ν π b σ q C) (e : Axes H n) (hh : 0 ≤ h)
    (x : X × ℝ) :
    MemLp (fun w => centeredBlock π v k h (x,w)) 2 μ₀ ∧
    (∫ w, centeredBlock π v k h (x,w) ∂μ₀) = 0 ∧
    (∫ w, ‖centeredBlock π v k h (x,w)‖^2 ∂μ₀) = h * singleCost π ν σ q x :=
  (hk.single x).ito (hk.eval x) hh (hl.measurable x) (hl.square x) π e

omit [CompleteSpace H] [IsProbabilityMeasure μ₀] in
theorem mean_square_norm {Z : U → H} (hz : MemLp Z 2 μ₀) :
    ‖hz.toLp Z‖^2 = ∫ u, ‖Z u‖^2 ∂μ₀ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hz.coeFn_toLp] with u hu
  rw [hu, real_inner_self_eq_norm_sq]

omit [CompleteSpace H] [IsProbabilityMeasure μ₀] in
theorem mean_square_sub {Z W : U → H} (hz : MemLp Z 2 μ₀) (hw : MemLp W 2 μ₀) :
    ‖hz.toLp Z - hw.toLp W‖^2 = ∫ u, ‖Z u - W u‖^2 ∂μ₀ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (hz.toLp Z) (hw.toLp W),hz.coeFn_toLp,hw.coeFn_toLp] with u h' ha hb
  rw [h', Pi.sub_apply, ha, hb, real_inner_self_eq_norm_sq]

/-- Only one law at duration one is needed. In particular no extra
measurability in the state variable has been put on the mark integral. -/
theorem CommonNoise.continuous_costs (hk : CommonNoise μ₀ ν k v σ q 1)
    (hl : LipschitzNoise ν π b σ q C) (e : Axes H n) :
    Continuous (singleCost π ν σ q) ∧ Continuous (Function.uncurry (noiseCost π ν σ q)) := by
  let f := fun x w => centeredBlock π v k 1 (x,w)
  have hs := hk.single_second hl e zero_le_one
  let A := fun x => (hs x).1.toLp (f x)
  have h1 (x) : singleCost π ν σ q x = ‖A x‖^2 := by
    simpa only [one_mul] using (mean_square_norm (hs x).1).trans (hs x).2.2 |>.symm
  have h2 (x y) : noiseCost π ν σ q x y = ‖A x - A y‖^2 := by
    have hm := (hk.pair_second hl e zero_le_one x y).2.2
    rw [one_mul] at hm
    exact ((mean_square_sub (hs x).1 (hs y).1).trans hm).symm
  have ha : LipschitzWith ⟨Real.sqrt C, Real.sqrt_nonneg _⟩ A := by
    apply lipschitzWith_iff_norm_sub_le.mpr
    intro x y
    apply le_of_sq_le_sq _ (by change 0 ≤ Real.sqrt C * ‖x-y‖; positivity)
    change ‖A x - A y‖^2 ≤ (Real.sqrt C * ‖x-y‖)^2
    rw [← h2, mul_pow, Real.sq_sqrt hl.positive]
    exact hl.energy x y
  constructor
  · rw [show singleCost π ν σ q = fun x => ‖A x‖^2 from funext h1]
    exact ha.continuous.norm.pow _
  · have hr : Function.uncurry (noiseCost π ν σ q) =
        fun p : (X × ℝ) × (X × ℝ) => ‖A p.1 - A p.2‖^2 := funext fun p => h2 _ _
    rw [hr]
    exact ((ha.continuous.comp continuous_fst).sub
      (ha.continuous.comp continuous_snd)).norm.pow _

#print axioms CommonNoise.single_second
#print axioms mean_square_norm
#print axioms mean_square_sub
#print axioms CommonNoise.continuous_costs

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {D : Set (Phase X)} {L : Family X} {f : Payoff X} {C s t : ℝ}

open ProbabilityTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω U : Type*} [mΩ : MeasurableSpace Ω] [mU : MeasurableSpace U]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Frozen X} {π : (X × ℝ) →L[ℝ] H} {r a : ℝ≥0} {m i : ℕ}
    {z : X × ℝ} {P : Measure (Path X)} {B R δ ε c : ℝ}
variable {M J : X × ℝ → Measure (X × ℝ)} {du : Measure ℝ≥0}
variable {V : Type*} [MeasurableSpace V] {ν : Measure V}
    {n p : ℕ} {e : Axes H n}
    {v : X × ℝ → X × ℝ} {σ : X × ℝ → Fin p → X × ℝ}
    {q : X × ℝ → V → X × ℝ}
variable {b : X × ℝ → X × ℝ} {D : ItoPartition μ U ν v σ q a P r m}

omit [CompleteSpace H] [BorelSpace X] [ProperSpace X] in
theorem cost_bound (hs : LipschitzNoise ν π b σ q C) {x y : X × ℝ}
    (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖noiseCost π ν σ q x y‖ ≤ C*(2*R)^2 := by
  rw [Real.norm_of_nonneg (noiseCost_nonneg _ _)]
  exact (hs.energy _ _).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (by linarith [norm_sub_le x y]) 2) hs.positive)

omit [CompleteSpace H] [MeasurableSpace X] [BorelSpace X] in
theorem cost_bound_single (hc : Continuous (singleCost π ν σ q)) (R : ℝ) :
    ∃ B, ∀ x, ‖x‖ ≤ R → ‖singleCost π ν σ q x‖ ≤ B := by
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : X × ℝ) R).exists_bound_of_continuousOn
    hc.continuousOn
  exact ⟨B,fun x hx => hB x (by simpa using hx)⟩

omit [CompleteSpace H] in
theorem integrated_single {x : Ω → X × ℝ} (hx : Measurable x)
    (hR : ∀ ω, ‖x ω‖ ≤ R) (hc : Continuous (singleCost π ν σ q)) :
    Integrable (fun ω => singleCost π ν σ q (x ω)) μ := by
  obtain ⟨B,hB⟩ := cost_bound_single hc R
  exact (integrable_const B).mono' (hc.measurable.comp hx).aestronglyMeasurable
    (Eventually.of_forall fun ω => hB _ (hR ω))

omit [CompleteSpace H] [IsProbabilityMeasure μ] in
theorem integrated_pair [IsFiniteMeasure μ] {x y : Ω → X × ℝ}
    (hx : Measurable x) (hy : Measurable y) (hR : ∀ ω, ‖x ω‖ ≤ R) (hS : ∀ ω, ‖y ω‖ ≤ R)
    (hl : LipschitzNoise ν π b σ q C)
    (hc : Continuous (Function.uncurry (noiseCost π ν σ q))) :
    Integrable (fun ω => noiseCost π ν σ q (x ω) (y ω)) μ :=
  (integrable_const (C*(2*R)^2)).mono'
    (hc.measurable.comp (hx.prodMk hy)).aestronglyMeasurable
    (Eventually.of_forall fun ω => cost_bound hl (hR ω) (hS ω))

#print axioms cost_bound
#print axioms cost_bound_single
#print axioms integrated_single
#print axioms integrated_pair

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {D : Set (Phase X)} {L : Family X} {f : Payoff X} {C s t : ℝ}

open ProbabilityTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω U : Type*} [mΩ : MeasurableSpace Ω] [mU : MeasurableSpace U]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Frozen X} {π : (X × ℝ) →L[ℝ] H} {r a : ℝ≥0} {m i : ℕ}
    {z : X × ℝ} {P : Measure (Path X)} {B R δ ε c : ℝ}
variable {M J : X × ℝ → Measure (X × ℝ)} {du : Measure ℝ≥0}
variable {V : Type*} [MeasurableSpace V] {ν : Measure V}
    {n p : ℕ} {e : Axes H n}
    {v : X × ℝ → X × ℝ} {σ : X × ℝ → Fin p → X × ℝ}
    {q : X × ℝ → V → X × ℝ}
variable {b : X × ℝ → X × ℝ} {D : ItoPartition μ U ν v σ q a P r m}

/-- Predictable values at the left endpoints. The radius is deterministic. -/
structure LocalSteps (ℱ : Filtration ℕ mΩ) (R : ℝ) (m : ℕ) (X : Type*)
    [NormedAddCommGroup X] [MeasurableSpace X] where
  x : ℕ → Ω → X × ℝ
  past : ∀ i < m, Measurable[ℱ i] (x i)
  bounded : ∀ i < m, ∀ ω, ‖x i ω‖ ≤ R

def ItoPartition.frozenSteps (D : ItoPartition μ U ν v σ q a P r m) (hR : 0 < R) :
    LocalSteps D.ℱ R m X where
  x i ω := radial R (D.u i ω)
  past i hi := (radial_continuous hR).measurable.comp (D.states i hi.le)
  bounded _ _ _ := radial_bound hR _

def stepIntegral (D : ItoPartition μ U ν v σ q a P r m)
    (π : X × ℝ →L[ℝ] H) (A : LocalSteps D.ℱ R m X) :=
  cellSum A.x D.w (fun j => centeredBlock π v (D.k j) ((r:ℝ)/m)) m

omit [CompleteSpace H] [IsProbabilityMeasure μ] [ProperSpace X] in
theorem stepIntegral_left (D : ItoPartition μ U ν v σ q a P r m) (hR : 0 < R) :
    stepIntegral D π (D.frozenSteps hR) = centeredStep D π R := rfl

variable (D) (A : LocalSteps D.ℱ R m X)

theorem simple_cells (hl : LipschitzNoise ν π b σ q C) (e : Axes H n)
    (hv : Continuous (fun z => π (v z))) (hc : Continuous (singleCost π ν σ q)) :
    CenteredCells μ D.ℱ A.x D.w
      (fun j => centeredBlock π v (D.k j) ((r:ℝ)/m)) m := by
  have hr : 0 ≤ (r:ℝ)/m := by positivity
  refine ⟨A.past,D.blocks,fun i hi => D.fresh i hi,
    fun i hi => (D.noise i hi).regular_block hv,?_,?_,?_⟩
  · intro i hi x
    have := D.law hi
    exact ((D.noise i hi).single_second hl e hr x).1
  · intro i hi x
    have := D.law hi
    exact ((D.noise i hi).single_second hl e hr x).2.1
  · intro i hi
    have := D.law hi
    have hh := integrated_single (μ:=μ) ((A.past i hi).mono (D.ℱ.le _) le_rfl)
      (A.bounded i hi) hc
    refine (hh.const_mul ((r:ℝ)/m)).congr ?_
    exact Eventually.of_forall fun ω => ((D.noise i hi).single_second hl e hr (A.x i ω)).2.2.symm

#print axioms stepIntegral_left
#print axioms simple_cells

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {D : Set (Phase X)} {L : Family X} {f : Payoff X} {C s t : ℝ}

open ProbabilityTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω U : Type*} [mΩ : MeasurableSpace Ω] [mU : MeasurableSpace U]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Frozen X} {π : (X × ℝ) →L[ℝ] H} {r a : ℝ≥0} {m i : ℕ}
    {z : X × ℝ} {P : Measure (Path X)} {B R δ ε c : ℝ}
variable {M J : X × ℝ → Measure (X × ℝ)} {du : Measure ℝ≥0}
variable {V : Type*} [MeasurableSpace V] {ν : Measure V}
    {n p : ℕ} {e : Axes H n}
    {v : X × ℝ → X × ℝ} {σ : X × ℝ → Fin p → X × ℝ}
    {q : X × ℝ → V → X × ℝ}
variable {b : X × ℝ → X × ℝ} {D : ItoPartition μ U ν v σ q a P r m}

variable (D) (A B : LocalSteps D.ℱ R m X)

def stepPair (A B : LocalSteps D.ℱ R m X) (i : ℕ) (ω : Ω) := (A.x i ω,B.x i ω)

theorem pair_cells (hl : LipschitzNoise ν π b σ q C) (e : Axes H n)
    (hv : Continuous (fun z => π (v z)))
    (hc : Continuous (Function.uncurry (noiseCost π ν σ q))) :
    CenteredCells μ D.ℱ (stepPair D A B) D.w
      (fun j => jointBlock π v (D.k j) ((r:ℝ)/m)) m := by
  have hr : 0 ≤ (r:ℝ)/m := by positivity
  refine ⟨fun i hi => (A.past i hi).prodMk (B.past i hi), D.blocks,fun i hi => D.fresh i hi,
    fun i hi => (D.noise i hi).regular_pair hv,?_,?_,?_⟩
  · intro i hi x
    have := D.law hi
    exact ((D.noise i hi).pair_second hl e hr x.1 x.2).1
  · intro i hi x
    have := D.law hi
    exact ((D.noise i hi).pair_second hl e hr x.1 x.2).2.1
  · intro i hi
    have := D.law hi
    have hh := integrated_pair (μ:=μ) ((A.past i hi).mono (D.ℱ.le _) le_rfl)
      ((B.past i hi).mono (D.ℱ.le _) le_rfl)
      (A.bounded i hi) (B.bounded i hi) hl hc
    refine (hh.const_mul ((r:ℝ)/m)).congr ?_
    exact Eventually.of_forall fun ω =>
      ((D.noise i hi).pair_second hl e hr (A.x i ω) (B.x i ω)).2.2.symm

theorem step_pair_energy [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (hl : LipschitzNoise ν π b σ q C) (e : Axes H n)
    (hv : Continuous (fun z => π (v z)))
    (hc : Continuous (Function.uncurry (noiseCost π ν σ q))) (hi : i ≤ m) :
    (∫ ω, ‖stepIntegral D π A i ω - stepIntegral D π B i ω‖^2 ∂μ) =
      ∑ j ∈ Finset.range i, ∫ ω, ((r:ℝ)/m) *
        noiseCost π ν σ q (A.x j ω) (B.x j ω) ∂μ := by
  have h := (pair_cells D A B hl e hv hc).isometry hi
  have he (ω) : stepIntegral D π A i ω - stepIntegral D π B i ω =
      cellSum (stepPair D A B) D.w (fun j => jointBlock π v (D.k j) ((r:ℝ)/m)) m i ω := by
    simp only [stepIntegral, cellSum, ← Finset.sum_sub_distrib, stepPair, jointBlock]
  simp_rw [he]
  refine h.trans (Finset.sum_congr rfl fun j hj => ?_)
  have hj' := lt_of_lt_of_le (Finset.mem_range.mp hj) hi
  have := D.law hj'
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  exact ((D.noise j hj').pair_second hl e (by positivity) (A.x j ω) (B.x j ω)).2.2

#print axioms pair_cells
#print axioms step_pair_energy

end NonLocalLib.Application.H5Path
