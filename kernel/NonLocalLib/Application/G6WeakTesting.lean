module

public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import NonLocalLib.Application.G6DirectionalSlices
public import NonLocalLib.Application.G6WeakGradient
public import NonLocalLib.Kernel.TrajectoryWeak
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# G6, testing weak limits of directional quotients
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G6.Physical
open MeasureTheory Filter Topology Set
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open scoped ENNReal NNReal Classical

open Metric Module
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {D : Set E} {V : Finset E} {R δ L B M : ℝ} {x h k : E}
    {u : E → ℝ} {g : E → E}
open scoped ContDiff
open NonLocalLib.Kernel.BondScale
variable {f d e v : E → ℝ} {z : E} {r : ℝ}
variable {w p : ℕ → E → ℝ} {φ : ℕ → ℕ}

theorem mul_int (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    Integrable (fun x => u x * v x) volume := hu.integrable_mul hv

theorem l2_eval (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    ⟪hu.toLp u,hv.toLp v⟫ = ∫ x, u x * v x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu.coeFn_toLp,hv.coeFn_toLp] with x hx hy
  rw [hx,hy,Real.inner_apply]

theorem l2_square (hu : MemLp u 2 volume) : ‖hu.toLp u‖^2 = ∫ x, u x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq,l2_eval]
  simp only [sq]

theorem product_bound (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    |∫ x, u x * v x| ≤ Real.sqrt (∫ x, u x^2) * Real.sqrt (∫ x, v x^2) := by
  rw [← l2_eval hu hv,← l2_square hu,← l2_square hv,
    Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq (norm_nonneg _)]
  exact abs_real_inner_le_norm _ _

theorem vanishing_pair (hu : ∀ n, MemLp (w n) 2 volume)
    (hv : ∀ n, MemLp (p n) 2 volume)
    (hB : ∀ n, (∫ x, w n x^2) ≤ B)
    (he : Tendsto (fun n => ∫ x, p n x^2) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, w n x * p n x) atTop (𝓝 0) := by
  have ht := he.sqrt.const_mul (Real.sqrt B)
  rw [Real.sqrt_zero,mul_zero] at ht
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun n => norm_nonneg _) (fun n => ?_)
  rw [Real.norm_eq_abs]
  exact (product_bound (hu n) (hv n)).trans (mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (hB n)) (Real.sqrt_nonneg _))

theorem weak_extract (hw : ∀ n, MemLp (w n) 2 volume) (hb : ∀ n, (∫ x, w n x^2) ≤ B) :
    ∃ (φ : ℕ → ℕ) (d : E → ℝ), StrictMono φ ∧ MemLp d 2 volume ∧
      ∀ f : E → ℝ, MemLp f 2 volume →
        Tendsto (fun n => ∫ x, w (φ n) x * f x) atTop (𝓝 (∫ x, d x * f x)) := by
  let _ : Fact ((2:ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  have hp (n : ℕ) : ‖(hw n).toLp (w n)‖ ≤ Real.sqrt B := by
    rw [← Real.sqrt_sq (norm_nonneg _),l2_square]
    exact Real.sqrt_le_sqrt (hb n)
  obtain ⟨F,φ,hφ,_,ht⟩ := NonLocalLib.Kernel.Trajectory.weak_subsequence
    (fun n => (hw n).toLp (w n)) hp
  refine ⟨φ,⇑F,hφ,Lp.memLp F,fun f hf => ?_⟩
  have he : (Lp.memLp F).toLp _ = F := by apply Lp.ext; exact (Lp.memLp F).coeFn_toLp
  have hi := ht (hf.toLp f)
  have hq := l2_eval (Lp.memLp F) hf
  rw [he] at hq
  rw [hq] at hi
  exact hi.congr fun n => l2_eval (hw (φ n)) hf

#print axioms mul_int
#print axioms l2_eval
#print axioms l2_square
#print axioms product_bound
#print axioms vanishing_pair
#print axioms weak_extract

end NonLocalLib.Application.G6.Physical

namespace NonLocalLib.Application.G6.Physical
open MeasureTheory Filter Topology Set
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open scoped ENNReal NNReal Classical

open Metric Module
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {D : Set E} {V : Finset E} {R δ L B M : ℝ} {x h k : E}
    {u : E → ℝ} {g : E → E}
open scoped ContDiff
open NonLocalLib.Kernel.BondScale
variable {f d e v : E → ℝ} {z : E} {r : ℝ}

def backward (f : E → ℝ) (r : ℝ) (z x : E) := (f (x-r • z)-f x)/r

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Test.inside_shift (hf : Test D f) (hd : IsOpen D) {ε : ℕ → ℝ}
    (he : Tendsto ε atTop (𝓝 0)) (z : E) :
    ∀ᶠ n in atTop, ∀ x : E, f x ≠ 0 → x ∈ D ∧ x + ε n • z ∈ D := by
  obtain ⟨δ,hδ,hs⟩ := (show IsCompact (tsupport f) from hf.compact).exists_thickening_subset_open
    hd hf.inside
  have ht : Tendsto (fun n => ε n • z) atTop (𝓝 0) := by
    simpa using he.smul_const z
  filter_upwards [ht.eventually (ball_mem_nhds 0 hδ)] with n hn
  intro x hx
  have hj : x ∈ tsupport f := subset_closure (show x ∈ Function.support f from hx)
  exact ⟨hf.inside hj,hs (mem_thickening_iff.mpr ⟨x,hj,by
    rw [dist_self_add_left]; simpa using hn⟩)⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Test.diff_line (hf : Test D f) (z x : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (x-s • z)) (-diff f z (x-t • z)) t := by
  have ht : HasDerivAt (fun s : ℝ => x - s • z) (-z) t := by
    simpa using ((hasDerivAt_id' t).smul_const z).const_sub x
  have hi := (hf.regular.differentiable (by simp) (x-t • z)).hasFDerivAt
  simpa only [Function.comp_def,map_neg,diff] using hi.comp_hasDerivAt t ht

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Test.backward_limit (hf : Test D f) {ε : ℕ → ℝ} (hp : ∀ n, 0 < ε n)
    (he : Tendsto ε atTop (𝓝 0)) (z x : E) :
    Tendsto (fun n => backward f (ε n) z x) atTop (𝓝 (-diff f z x)) := by
  have ht : Tendsto ε atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨he,Eventually.of_forall fun n => (hp n).ne'⟩
  have hx := ((hf.diff_line z x 0).tendsto_slope_zero).comp ht
  simpa only [backward,Function.comp_def,zero_add,zero_smul,sub_zero,smul_eq_mul,
    div_eq_inv_mul] using hx

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Test.back_bound (hf : Test D f) (z : E) :
    ∃ C : ℝ, ∀ r > (0:ℝ), ∀ x, ‖backward f r z x‖ ≤ C := by
  obtain ⟨K,hk⟩ := (hf.compact.fderiv ℝ).exists_bound_of_continuous
    (hf.regular.continuous_fderiv (by simp))
  refine ⟨K*‖z‖,fun r hr x => ?_⟩
  have hw := (convex_univ : Convex ℝ (univ : Set E)).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => hf.regular.differentiable (by simp) y) (fun y _ => hk y)
    (mem_univ x) (mem_univ (x-r • z))
  rw [sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,Real.norm_of_nonneg hr.le] at hw
  rw [backward,norm_div,Real.norm_of_nonneg hr.le,div_le_iff₀ hr]
  exact hw.trans_eq (by ring)

theorem Test.back_mem (hf : Test D f) (r : ℝ) (z : E) :
    MemLp (backward f r z) 2 volume := by
  have hi := hf.mem.comp_measurePreserving (measurePreserving_sub_right volume (r • z))
  unfold backward
  simp only [div_eq_mul_inv]
  exact (hi.sub hf.mem).mul_const _

#print axioms Test.inside_shift
#print axioms Test.diff_line
#print axioms Test.backward_limit
#print axioms Test.back_bound
#print axioms Test.back_mem

end NonLocalLib.Application.G6.Physical

namespace NonLocalLib.Application.G6.Physical
open MeasureTheory Filter Topology Set
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open scoped ENNReal NNReal Classical

open Metric Module
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {D : Set E} {V : Finset E} {R δ L B M : ℝ} {x h k : E}
    {u : E → ℝ} {g : E → E}
open scoped ContDiff
open NonLocalLib.Kernel.BondScale
variable {f d e v : E → ℝ} {z : E} {r : ℝ}
variable {w p : ℕ → E → ℝ} {φ : ℕ → ℕ}
variable {ε : ℕ → ℝ}

theorem discrete_parts (hf : Test D f) (hu : Square u)
    (hs : ∀ x, f x ≠ 0 → x ∈ D ∧ x + r • z ∈ D) :
    (∫ x, quotient D u r z x * f x) = ∫ x, backward f r z x * u x := by
  have hi : MemLp (fun x => u (x+r • z)) 2 volume :=
    hu.memLp.comp_measurePreserving (measurePreserving_add_right volume _)
  have hj : MemLp (fun x => f (x-r • z)) 2 volume :=
    hf.mem.comp_measurePreserving (measurePreserving_sub_right volume _)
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
  rw [integral_div,integral_div,integral_sub (mul_int hf.mem hi) (mul_int hf.mem hu.memLp),
    integral_sub (mul_int hj hu.memLp) (mul_int hf.mem hu.memLp)]
  have ht := integral_sub_right_eq_self (μ:=volume) (fun x => f x * u (x+r • z)) (r • z)
  simpa only [sub_add_cancel] using
    (congrArg (fun a => (a-(∫ x, f x * u x))/r) ht.symm)

theorem Test.pair_limit (hf : Test D f) (hd : IsOpen D)
    (hb : Bornology.IsBounded D) (hp : ∀ n, 0 < ε n) (he : Tendsto ε atTop (𝓝 0))
    (hu : Square u) (ho : ∀ x ∉ D, u x = 0) (hw : ∀ n, Square (w n))
    (hw' : ∀ n x, x ∉ D → w n x = 0)
    (hc : Tendsto (fun n => ∫ x, (w n x-u x)^2) atTop (𝓝 0)) (z : E) :
    Tendsto (fun n => ∫ x, quotient D (w n) (ε n) z x * f x)
      atTop (𝓝 (-(∫ x, diff f z x * u x))) := by
  let F := fun n => backward f (ε n) z
  obtain ⟨C,hC⟩ := hf.back_bound z
  have hm (n : ℕ) : MemLp (F n) 2 volume := hf.back_mem _ _
  have hv : Integrable u volume := by
    have hz := (hu.on_finite hb.measure_lt_top.ne).integrable_indicator hd.measurableSet
    have hs : Function.support u ⊆ D := fun x hx => Classical.byContradiction fun hn => hx (ho x hn)
    rwa [indicator_eq_self.2 hs] at hz
  have ht : Tendsto (fun n => ∫ x, F n x * u x) atTop (𝓝 (∫ x, -(diff f z x * u x))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => C * ‖u x‖)
      (fun n => (mul_int (hm n) hu.memLp).aestronglyMeasurable) (hv.norm.const_mul C)
      (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hC _ (hp n) x) (norm_nonneg _)
    · rw [← neg_mul]
      exact (hf.backward_limit hp he z x).mul_const _
  rw [integral_neg] at ht
  let A := fun n => D.indicator (F n)
  have ha (n : ℕ) : MemLp (A n) 2 volume := (hm n).indicator hd.measurableSet.nullMeasurableSet
  have hl (n : ℕ) : (∫ x, A n x^2) ≤ volume.real D * C^2 := by
    have h1 : IntegrableOn (fun _ : E => C^2) D := integrableOn_const hb.measure_lt_top.ne
    rw [← smul_eq_mul,← setIntegral_const,← integral_indicator hd.measurableSet]
    apply integral_mono (ha n).integrable_sq (h1.integrable_indicator hd.measurableSet)
    intro x
    by_cases hx : x ∈ D
    · simp only [A,F,indicator_of_mem hx]
      simpa only [Real.norm_eq_abs,sq_abs] using
        pow_le_pow_left₀ (norm_nonneg _) (hC _ (hp n) x) 2
    simp [A,hx]
  have he' := vanishing_pair (w:=A) (p:=fun n x => w n x - u x) ha
    (fun n => (hw n).memLp.sub hu.memLp) hl hc
  have hx := he'.add ht
  rw [zero_add] at hx
  refine hx.congr' ?_
  filter_upwards [hf.inside_shift hd he z] with n hn
  rw [discrete_parts hf (hw n) hn,
    ← integral_add (mul_int (ha n) (show MemLp (fun x => w n x - u x) 2 volume from
      (hw n).memLp.sub hu.memLp)) (mul_int (hm n) hu.memLp)]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ D
  · simp only [A,F,indicator_of_mem hx,mul_sub,sub_add_cancel]
  simp [hw' n x hx,ho x hx]

#print axioms discrete_parts
#print axioms Test.pair_limit

end NonLocalLib.Application.G6.Physical
