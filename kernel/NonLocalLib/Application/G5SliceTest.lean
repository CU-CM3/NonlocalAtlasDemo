module

public import NonLocalLib.Application.G5Divergence
public import NonLocalLib.Application.G6WeakTesting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# G5, testing first differences in one direction

Test the difference quotients against interior functions. Uniform continuity on a compact neighborhood of the support removes the weight comparison loss.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G5.Variation
open MeasureTheory Filter Topology Set Metric Module
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open NonLocalLib.Kernel.BondScale (increment Regular tests tests_finite)
open NonLocalLib.Application.G6.Physical
open scoped ENNReal NNReal Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsFiniteMeasure μ] {D S K A : Set E} {ρ : E → ℝ}
    {a b c : ℝ} {η : ℝ → ℝ} {ε : ℕ → ℝ}
    {V : Finset E} {R δ L B M r κ : ℝ} {x h k : E} {u v : E → ℝ}

local notation "vol" => (volume : Measure E)
open scoped ContDiff RealInnerProductSpace
variable {ν : Measure E} {z : E} {g : E → E} {f φ : E → ℝ}

theorem parts_one (hf : Test D f) (hu : SummableField u)
    (hs : ∀ x, f x ≠ 0 → x ∈ D ∧ x + r • z ∈ D) :
    (∫ x, quotient D u r z x * f x) = ∫ x, backward f r z x * u x := by
  have hi : Integrable (fun x => u (x+r • z)) vol :=
    hu.finite.comp_add_right _
  obtain ⟨K,hK⟩ := hf.compact.exists_bound_of_continuous hf.regular.continuous
  have hj : Integrable (fun x => f (x-r • z) * u x) vol :=
    hu.finite.bdd_mul (hf.regular.continuous.comp
      (continuous_id.sub continuous_const)).aestronglyMeasurable
        (Eventually.of_forall fun x => hK (x-r • z))
  have he (x : E) : quotient D u r z x * f x =
      (f x * u (x+r • z) - f x * u x)/r := by
    by_cases hx : f x = 0
    · simp [hx]
    rw [quotient,increment,ite_eq_left (hs x hx)]
    ring
  have he' (x : E) : backward f r z x * u x = (f (x-r • z) * u x - f x * u x)/r := by
    unfold backward
    ring
  simp_rw [he,he']
  rw [integral_div,integral_div,integral_sub (smooth_mul hf hi) (smooth_mul hf hu.finite),
    integral_sub hj (smooth_mul hf hu.finite)]
  have ht := integral_sub_right_eq_self (μ:=volume) (fun x => f x * u (x+r • z)) (r • z)
  simpa only [sub_add_cancel] using
    (congrArg (fun a => (a-(∫ x, f x * u x))/r) ht.symm)

theorem pair_one {w : ℕ → E → ℝ} (hf : Test D f) (hd : IsOpen D)
    (hp : ∀ n, 0 < ε n) (he : Tendsto ε atTop (𝓝 0)) (hu : SummableField u)
    (hw : ∀ n, SummableField (w n))
    (hc : Tendsto (fun n => ∫ x, |w n x-u x|) atTop (𝓝 0)) (z : E) :
    Tendsto (fun n => ∫ x, quotient D (w n) (ε n) z x * f x)
      atTop (𝓝 (-action u z f)) := by
  let F := fun n => backward f (ε n) z
  obtain ⟨C,hC⟩ := hf.back_bound z
  have hm (n : ℕ) : AEStronglyMeasurable (F n) vol :=
    (hf.back_mem _ _).aestronglyMeasurable
  have hh (n : ℕ) (v : E → ℝ) (hv : Integrable v vol) :
      Integrable (fun x => F n x * v x) vol :=
    hv.bdd_mul (hm n) (Eventually.of_forall (hC _ (hp n)))
  have ht : Tendsto (fun n => ∫ x, F n x * u x) atTop (𝓝 (∫ x, -(diff f z x * u x))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => C * ‖u x‖)
      (fun n => (hh n _ hu.finite).aestronglyMeasurable) (hu.finite.norm.const_mul C)
      (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hC _ (hp n) x) (norm_nonneg _)
    · rw [← neg_mul]
      exact (hf.backward_limit hp he z x).mul_const _
  rw [integral_neg] at ht
  let e := fun n x => w n x - u x
  have hi (n) : Integrable (e n) vol := (hw n).finite.sub hu.finite
  have herr : Tendsto (fun n => ∫ x, F n x * e n x) atTop (𝓝 0) := by
    apply squeeze_zero_norm
      (a:=fun n => C * ∫ x, |w n x-u x|)
    · intro n
      rw [← integral_const_mul]
      refine (norm_integral_le_integral_norm _).trans
        (integral_mono (hh n _ (hi n)).norm ((hi n).abs.const_mul _) ?_)
      intro x
      change ‖F n x * e n x‖ ≤ C * |e n x|
      rw [norm_mul,Real.norm_eq_abs (e n x)]
      exact mul_le_mul_of_nonneg_right (hC _ (hp n) x) (abs_nonneg _)
    · simpa only [mul_zero] using hc.const_mul C
  have hx := herr.add ht
  rw [zero_add] at hx
  refine hx.congr' ?_
  filter_upwards [hf.inside_shift hd he z] with n hn
  rw [parts_one hf (hw n) hn,← integral_add (hh n _ (hi n)) (hh n _ hu.finite)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [F,e,mul_sub,sub_add_cancel]

#print axioms parts_one
#print axioms pair_one

end NonLocalLib.Application.G5.Variation

namespace NonLocalLib.Application.G5.Variation
open MeasureTheory Filter Topology Set Metric Module
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open NonLocalLib.Kernel.BondScale (increment Regular tests tests_finite)
open NonLocalLib.Application.G6.Physical
open scoped ENNReal NNReal Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsFiniteMeasure μ] {D S K A : Set E} {ρ : E → ℝ}
    {a b c : ℝ} {η : ℝ → ℝ} {ε : ℕ → ℝ}
    {V : Finset E} {R δ L B M r κ : ℝ} {x h k : E} {u v : E → ℝ}

local notation "vol" => (volume : Measure E)
open scoped ContDiff RealInnerProductSpace
variable {ν : Measure E} {z : E} {g : E → E} {f φ : E → ℝ}

def sliceOne (D : Set E) (ρ : E → ℝ) (u : E → ℝ) (r : ℝ) (z : E) :=
  ∫ x, lens D ρ (r • z) x * |quotient D u r z x|

omit [IsFiniteMeasure μ] in
theorem slice_nn (h : DensityDomain D μ ρ a b) (u : E → ℝ) (r : ℝ) (z : E) :
    0 ≤ sliceOne D ρ u r z :=
  integral_nonneg fun _ => mul_nonneg (h.lens_bounds _ _).1 (abs_nonneg _)

theorem quotient_integrable (hu : SummableField u) (hd : MeasurableSet D) (r : ℝ) (z : E) :
    Integrable (quotient D u r z) vol := by
  have hm : Measurable (increment D u (r • z)) :=
    (hu.meas hd).comp ((measurable_const (a:=r • z)).prodMk measurable_id)
  exact ((hu.integrable hd (r • z)).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun x => (Real.norm_eq_abs _).le)).div_const r

theorem raw_to_slice_one (hr : 0 < r) (z : E) :
    (∫ x, rawOne D ρ η u r (r • z,x)) / r =
      η ‖z‖ * sliceOne D ρ u r z := by
  rw [sliceOne,← integral_const_mul,← integral_div]
  apply integral_congr_ae
  filter_upwards with x
  simp only [rawOne,abs_div,abs_of_pos hr,norm_smul,Real.norm_of_nonneg hr.le,mul_div_cancel_left₀ _ hr.ne',
    quotient,increment,lens]
  by_cases hx : x ∈ D
  · by_cases hy : x + r • z ∈ D
    · rw [ite_eq_left ⟨hx,hy⟩]; ring
    simp [hy]
  simp [hx]

theorem slices_one (h : DensityDomain D μ ρ a b) (hp : Profile η)
    (hr : 0 < r) (hu : MemLp u 1 μ) :
    Integrable (fun z => η ‖z‖ * sliceOne D ρ u r z) volume ∧
    NonLocalLib.Kernel.RadialGraph.energy η μ (finrank ℝ E) 1 r u = ∫ z, η ‖z‖ * sliceOne D ρ u r z := by
  obtain ⟨hi,he⟩ := rawOne_formula h hp hr hu
  let F := fun k : E => ∫ x, rawOne D ρ η u r (k,x)
  have hs : (fun z => η ‖z‖ * sliceOne D ρ u r z) = fun z => F (r • z) / r :=
    funext fun z => (raw_to_slice_one hr z).symm
  rw [hs]
  refine ⟨(hi.integral_prod_left.comp_smul hr.ne').div_const _,?_⟩
  rw [he,integral_prod _ hi,integral_div,Measure.integral_comp_smul_of_nonneg vol F r (hR:=hr.le),
    smul_eq_mul,pow_add,pow_one]
  change (∫ k, F k) / _ = _
  field_simp

omit [IsFiniteMeasure μ] in
theorem cut_at (h : DensityDomain D μ ρ a b) (hx : x ∈ D) :
    ContinuousAt (D.indicator ρ) x := by
  apply (h.continuous.continuousAt (h.domain.mem_nhds hx)).congr
  filter_upwards [h.domain.mem_nhds hx] with y hy
  exact (indicator_of_mem hy ρ).symm

omit [IsFiniteMeasure μ] in
theorem compare_lens (h : DensityDomain D μ ρ a b) (hf : Admissible D (sqWeight D ρ) f)
    (hc : 1 < c) :
    ∀ᶠ k in 𝓝 (0:E), ∀ x, |f x| ≤ c * lens D ρ k x := by
  let T := {p : E × E | |f p.1| < c * lens D ρ p.2 p.1}
  have hs : tsupport f ×ˢ {(0:E)} ⊆ interior T := by
    rintro ⟨x,k⟩ ⟨hx,hk⟩
    change k = 0 at hk
    subst k
    have hd := hf.inside hx
    have ht : ContinuousAt (fun p : E × E => c * lens D ρ p.2 p.1) (x,0) := by
      have hw : ContinuousAt (D.indicator ρ) (x+0) := by rw [add_zero]; exact cut_at h hd
      exact continuousAt_const.mul
        (((cut_at h hd).comp continuousAt_fst).mul
          (hw.comp (f:=fun p : E × E => p.1+p.2) (x:=(x,(0:E))) (continuousAt_fst.add continuousAt_snd)))
    refine mem_interior_iff_mem_nhds.mpr (show ∀ᶠ p in 𝓝 (x,(0:E)), p ∈ T from ?_)
    apply (hf.regular.continuous.comp continuous_fst).abs.continuousAt.tendsto.eventually_lt ht
    have hb := hf.bound x hd
    rw [Real.norm_eq_abs,sqWeight,indicator_of_mem hd] at hb
    change |f x| < c * lens D ρ 0 x
    rw [lens,add_zero,indicator_of_mem hd,← sq]
    exact hb.trans_lt (lt_mul_of_one_lt_left
      (sq_pos_of_pos (h.lower.trans_le (h.limits x hd).1)) hc)
  obtain ⟨U,V,_,hv,hU,hV,hsub⟩ := generalized_tube_lemma
    (show IsCompact (tsupport f) from hf.compact) isCompact_singleton isOpen_interior hs
  filter_upwards [hv.mem_nhds (hV (mem_singleton _))] with k hk
  intro y
  by_cases hy : y ∈ tsupport f
  · exact le_of_lt (show |f y| < c * lens D ρ k y from
      interior_subset (hsub (show (y,k) ∈ U ×ˢ V from ⟨hU hy,hk⟩)))
  rw [image_eq_zero_of_notMem_tsupport hy,abs_zero]
  exact mul_nonneg (zero_le_one.trans hc.le) (h.lens_bounds _ _).1

#print axioms slice_nn
#print axioms quotient_integrable
#print axioms raw_to_slice_one
#print axioms slices_one
#print axioms cut_at
#print axioms compare_lens

end NonLocalLib.Application.G5.Variation

namespace NonLocalLib.Application.G5.Variation
open MeasureTheory Filter Topology Set Metric Module
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open NonLocalLib.Kernel.BondScale (increment Regular tests tests_finite)
open NonLocalLib.Application.G6.Physical
open scoped ENNReal NNReal Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsFiniteMeasure μ] {D S K A : Set E} {ρ : E → ℝ}
    {a b c : ℝ} {η : ℝ → ℝ} {ε : ℕ → ℝ}
    {V : Finset E} {R δ L B M r κ : ℝ} {x h k : E} {u v : E → ℝ}

local notation "vol" => (volume : Measure E)
open scoped ContDiff RealInnerProductSpace
variable {ν : Measure E} {z : E} {g : E → E} {f φ : E → ℝ}

open NonLocalLib.Kernel.CellAverage
variable {w : ℕ → E → ℝ} {ι : ℕ → ℕ} {e : E}
local notation "eng" => NonLocalLib.Kernel.RadialGraph.energy

structure OneSequence (D : Set E) (u : E → ℝ) (w : ℕ → E → ℝ) (ε : ℕ → ℝ) : Prop where
  target : SummableField u
  off : ∀ x ∉ D, u x = 0
  finite : ∀ n, SummableField (w n)
  zero : ∀ n x, x ∉ D → w n x = 0
  strong : Tendsto (fun n => ∫ x, |w n x-u x|) atTop (𝓝 0)
  pos : ∀ n, 0 < ε n
  small : Tendsto ε atTop (𝓝 0)

theorem OneSequence.pick (S : OneSequence D u w ε) (hφ : Tendsto ι atTop atTop) :
    OneSequence D u (w ∘ ι) (ε ∘ ι) :=
  ⟨S.target,S.off,fun n => S.finite (ι n),fun n => S.zero (ι n),
    S.strong.comp hφ,fun n => S.pos (ι n),S.small.comp hφ⟩

omit [IsFiniteMeasure μ] in
theorem one_sequence (h : DensityDomain D μ ρ a b)
    (hp : ∀ n, 0 < ε n) (he : Tendsto ε atTop (𝓝 0))
    (hu : MemLp u 1 μ) (hw : ∀ n, MemLp (w n) 1 μ)
    (ht : Tendsto (fun n => error μ 1 (w n) u) atTop (𝓝 0)) :
    OneSequence D (rep D μ u) (fun n => rep D μ (w n)) ε := by
  refine ⟨rep_integrable h hu,fun _ hx => rep_off _ _ hx,fun n => rep_integrable h (hw n),
    fun _ _ hx => rep_off _ _ hx,?_,hp,he⟩
  have hs := ht.const_mul a⁻¹
  rw [mul_zero] at hs
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
    (fun n => integral_nonneg fun _ => abs_nonneg _) (fun n => error_back h (hw n) hu)

omit [IsFiniteMeasure μ] in
theorem test_estimate (h : DensityDomain D μ ρ a b) (hu : SummableField u)
    (ht : Test D f) (hc : ∀ x, |f x| ≤ c * lens D ρ (r • z) x) :
    |∫ x, quotient D u r z x * f x| ≤ c * sliceOne D ρ u r z := by
  have hi := quotient_integrable hu h.domain.measurableSet r z
  have hj : Integrable (fun x => quotient D u r z x * f x) vol := by
    simpa only [mul_comm] using smooth_mul ht hi
  rw [sliceOne,← integral_const_mul,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono hj.norm ((h.lens_int hi.abs _).const_mul _) ?_)
  intro x
  change ‖quotient D u r z x * f x‖ ≤ c * (lens D ρ (r • z) x * |quotient D u r z x|)
  rw [Real.norm_eq_abs,abs_mul,mul_comm,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hc x) (abs_nonneg _)

omit [IsFiniteMeasure μ] in
theorem test_limit (h : DensityDomain D μ ρ a b) (T : OneSequence D u w ε)
    (hc : Tendsto (fun n => sliceOne D ρ (w n) (ε n) z) atTop (𝓝 M))
    (ht : Admissible D (sqWeight D ρ) f) : |action u z f| ≤ M := by
  have he := pair_one (scalar_test ht) h.domain T.pos T.small T.target T.finite T.strong z
  have hs : Tendsto (fun n => ε n • z) atTop (𝓝 0) := by
    simpa using T.small.smul_const z
  have h1 (c : ℝ) (hc' : 1 < c) : |action u z f| ≤ c * M := by
    rw [← abs_neg (action u z f)]
    refine le_of_tendsto_of_tendsto he.abs (hc.const_mul c) ?_
    filter_upwards [hs.eventually (compare_lens h ht hc')] with n hn
    exact test_estimate h (T.finite n) (scalar_test ht) hn
  have h2 : Tendsto (fun c : ℝ => c * M) (𝓝[>] 1) (𝓝 M) := by
    simpa using (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (1:ℝ)) (𝓝 1)).mul_const M
  exact ge_of_tendsto h2 (eventually_mem_nhdsWithin.mono fun c hc' => h1 c hc')

omit [IsFiniteMeasure μ] in
theorem good_bound (h : DensityDomain D μ ρ a b)
    (ht : ∀ f, Admissible D (sqWeight D ρ) f → |action u z f| ≤ M) :
    Good D u z := by
  have hp := sq_pos_of_pos h.lower
  refine ⟨M / a^2,fun f hf hb => ?_⟩
  have hs := scale_test hf (a^2)
  have hh := ht _ ⟨hs.regular,hs.compact,hs.inside,fun x hx => by
    rw [Real.norm_eq_abs,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos hp]
    exact (mul_le_of_le_one_right hp.le (hb x)).trans ((weight_props h).2.1 x hx)⟩
  rw [action_scale hf,abs_mul,abs_of_pos hp,mul_comm] at hh
  exact (le_div_iff₀ hp).mpr hh

omit [IsFiniteMeasure μ] in
theorem dual_bound (h : DensityDomain D μ ρ a b) (hv : BVData D u ν g)
    (ht : ∀ f, Admissible D (sqWeight D ρ) f → |action u z f| ≤ M) :
    directionMass D ρ ν g z ≤ M := by
  obtain ⟨hc,hl,hb⟩ := weight_props h
  have := hv.finite
  apply scalar_dual (hv.mem.const_inner (𝕜:=ℝ) z) h.domain h.bounded
    (ae_iff.mpr hv.inside) hc (sq_pos_of_pos h.lower) hl (fun x _ => hb x)
  intro f hf
  rw [← hv.parts _ _ (scalar_test hf)]
  exact (le_abs_self _).trans (ht f hf)

#print axioms OneSequence.pick
#print axioms one_sequence
#print axioms test_estimate
#print axioms test_limit
#print axioms good_bound
#print axioms dual_bound

end NonLocalLib.Application.G5.Variation
