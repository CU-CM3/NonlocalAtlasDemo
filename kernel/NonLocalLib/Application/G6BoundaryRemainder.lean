module

public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import NonLocalLib.Application.G6SegmentIdentity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# G6, a uniform estimate for translated difference quotients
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
local notation "vol" => (volume : Measure E)

theorem translation (hg : MemLp g 2 volume) :
    Tendsto (fun h => ∫ x, turn g h x) (𝓝 0) (𝓝 0) := by
  let T : E → C(E,E) := fun h => ⟨fun x => x+h,continuous_id.add continuous_const⟩
  have hc : Continuous T :=
    ContinuousMap.continuous_of_continuous_uncurry T (continuous_snd.add continuous_fst)
  have hm (h : E) : MeasurePreserving (T h) volume volume :=
    measurePreserving_add_right volume h
  let G := hg.toLp g
  let W := fun h => Lp.compMeasurePreserving (T h) (hm h) G
  have he : Tendsto W (𝓝 (0:E)) (𝓝 (W 0)) :=
    (tendsto_const_nhds (x:=G)).compMeasurePreservingLp (hc.tendsto 0) hm (hm 0) (by norm_num)
  have ht := (tendsto_iff_norm_sub_tendsto_zero.mp he).pow 2
  rw [zero_pow (by decide : 2 ≠ (0:ℕ))] at ht
  have hv (h : E) : ⇑(W h) =ᵐ[volume] fun x => g (x+h) := by
    refine (Lp.coeFn_compMeasurePreserving G (hm h)).trans ?_
    exact (hm h).quasiMeasurePreserving.ae hg.coeFn_toLp
  refine ht.congr fun h => ?_
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (W h) (W 0),hv h,hv 0] with x h1 h2 h3
  simp only [h1,Pi.sub_apply,h2,h3,add_zero,turn,real_inner_self_eq_norm_sq]

#print axioms translation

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
variable {t : ℝ}
attribute [local instance] time_prob
local notation "vol" => (volume : Measure E)

theorem Gradient.interior (hg : Gradient D u g) (hu : Square u) (hd : IsOpen D)
    (h : E) (hb : ∀ k : E, ‖k‖ ≤ ‖h‖ → (∫ x, turn g k x) ≤ B) :
    (∫ x in strip D h, remSq u g h x) ≤ ‖h‖^2*B := by
  let F := fun (t : ℝ) (x : E) => ⟪h,g (x+t • h)⟫ - ⟪h,g x⟫
  have hm := (hg.deriv h).mem
  have hf : MemLp (Function.uncurry F) 2 (unitTime.prod vol) :=
    (hm.comp_measurePreserving (travel h)).sub (hm.comp_measurePreserving measurePreserving_snd)
  have hi : ∀ᵐ x ∂volume, Integrable (fun t => ⟪h,g (x+t • h)⟫) unitTime := by
    have hs : MemLp (fun p : ℝ × E => ⟪h,g (p.2+p.1 • h)⟫) 2 (unitTime.prod vol) :=
      hm.comp_measurePreserving (travel h)
    filter_upwards [hs.integrable_sq.prod_left_ae,
      hs.aestronglyMeasurable.prodMk_right] with y hy hm'
    exact ((memLp_two_iff_integrable_sq hm').mpr hy).integrable (by norm_num)
  have he : (∫ x in strip D h, remSq u g h x) =
      ∫ x in strip D h, pathMean F x ^ 2 := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (open_strip hd h).measurableSet,
      ae_restrict_of_ae (hg.path_identity hu hd h),ae_restrict_of_ae hi] with x hx hh hk
    rw [remSq,hh hx,pathMean,pathMean]
    unfold F
    rw [integral_sub hk (integrable_const _),integral_const,probReal_univ,one_smul]
  rw [he]
  refine (setIntegral_le_integral (mean_mem hf).integrable_sq
    (Eventually.of_forall fun _ => sq_nonneg _)).trans ((mean_bound hf).trans ?_)
  have hj : (∫ t, ∫ x, F t x ^ 2 ∂vol ∂unitTime) ≤ ∫ _t, ‖h‖^2*B ∂unitTime := by
    refine integral_mono_ae hf.integrable_sq.integral_prod_left (integrable_const _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hw : ‖t • h‖ ≤ ‖h‖ := by
      rw [norm_smul,Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg _) ht.2
    have ht' : MemLp (F t) 2 volume :=
      (hm.comp_measurePreserving (measurePreserving_add_right volume (t • h))).sub hm
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hb _ hw) (sq_nonneg _))
    rw [← integral_const_mul]
    apply integral_mono ht'.integrable_sq ((turn_integrable hg.mem _).const_mul _)
    intro x
    have hx := pow_le_pow_left₀ (abs_nonneg _)
      (abs_real_inner_le_norm h (g (x+t • h)-g x)) 2
    rw [sq_abs,mul_pow,inner_sub_right] at hx
    exact hx
  simpa using hj

#print axioms Gradient.interior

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

/-- The mean-square first-order expansion on all pairs, including
those whose joining segment leaves D. -/
theorem Detours.remainder (J : Detours D V δ L) (hu : Square u) (hg : Gradient D u g)
    {α : ℝ} (ha : 0 < α) :
    ∃ r > (0:ℝ), ∀ h : E, ‖h‖ ≤ r → mismatch D u g h ≤ α * ‖h‖^2 := by
  let C := (V.card:ℝ)*9*L^2 + 1
  let A := α/C
  have hC : 0 < C := by unfold C; positivity
  have hA : 0 < A := by unfold A; positivity
  have hL := zero_lt_one.trans_le J.speed
  have hT := translation hg.mem
  obtain ⟨s,hs,hm⟩ := Metric.mem_nhds_iff.mp (hT (gt_mem_nhds hA))
  refine ⟨min δ (s/2/L),lt_min J.radius (by positivity),fun h hh => ?_⟩
  obtain ⟨hd,hl⟩ := le_min_iff.mp hh
  by_cases hz : h = 0
  · simp [hz,mismatch,remSq]
  have hr := norm_pos_iff.mpr hz
  have hn (k : E) (hk : ‖k‖ ≤ L * ‖h‖) : (∫ x, turn g k x) ≤ A := by
    have hx : k ∈ ball (0:E) s := by
      rw [mem_ball,dist_zero_right]
      linarith only [hk,(le_div_iff₀ hL).mp hl,hs]
    exact le_of_lt (hm hx)
  have hp (k : E) (hk : ‖k‖ ≤ L*‖h‖) :
      (∫ x in strip D k, remSq u g k x) ≤ (L*‖h‖)^2 * A :=
    (hg.interior hu J.openSet k (fun t ht => hn _ (ht.trans hk))).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hk 2) hA.le)
  have hx := J.compare hu.memLp hg.mem ⟨hr,hd⟩ le_rfl hp
    (hn h (le_mul_of_one_le_left hr.le J.speed))
  refine hx.trans ?_
  have he : C*A = α := by unfold A; field_simp
  calc
    _ = ((V.card:ℝ)*9*L^2)*A*‖h‖^2 := by ring
    _ ≤ C*A*‖h‖^2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hA.le) (sq_nonneg _)
    _ = _ := by rw [he]

theorem derivative_sq (hg : MemLp g 2 volume) (h : E) :
    (∫ x, ⟪h,g x⟫^2) ≤ ‖h‖^2 * ∫ x, ‖g x‖^2 := by
  rw [← integral_const_mul]
  apply integral_mono (hg.const_inner (𝕜:=ℝ) h).integrable_sq
    (((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg).const_mul _)
  intro x
  simpa only [sq_abs,mul_pow] using pow_le_pow_left₀ (abs_nonneg _)
    (abs_real_inner_le_norm h (g x)) 2

theorem split_shift (hd : IsOpen D) (hu : Square u) (hg : MemLp g 2 volume) (h : E) :
    shift D u h ≤ 2 * (mismatch D u g h + ‖h‖^2 * ∫ x, ‖g x‖^2) := by
  have ht := (hg.const_inner (𝕜:=ℝ) h).integrable_sq
  have hi := (rem_integrable hu.memLp hg h).indicator (open_both hd h).measurableSet
  have hx : shift D u h ≤ ∫ x, 2*((both D h).indicator (remSq u g h) x + ⟪h,g x⟫^2) := by
    refine integral_mono (hu.integrable hd.measurableSet h) ((hi.add ht).const_mul _)
      (fun x => ?_)
    by_cases hs : x ∈ both D h
    · simp only [indicator_of_mem hs,increment,ite_eq_left
        (show x ∈ D ∧ x+h ∈ D from hs),remSq]
      linarith only [sq_nonneg (u (x+h)-u x-2*⟪h,g x⟫)]
    simp only [indicator_of_notMem hs,increment,ite_eq_right
      (show ¬(x ∈ D ∧ x+h ∈ D) from hs)]
    rw [zero_pow (by decide : 2 ≠ 0)]
    positivity
  rw [integral_const_mul,integral_add hi ht,integral_indicator (open_both hd h).measurableSet] at hx
  exact hx.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl (derivative_sq hg _)) (by norm_num))

#print axioms Detours.remainder
#print axioms derivative_sq
#print axioms split_shift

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

theorem Detours.uniform (J : Detours D V δ L) (hu : Square u) (hg : Gradient D u g) :
    ∃ C > (0:ℝ), ∀ h : E, shift D u h ≤ C * ‖h‖^2 := by
  obtain ⟨r,hr,hb⟩ := J.remainder hu hg zero_lt_one
  let A := ∫ x, ‖g x‖^2
  have ha : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  let M := NonLocalLib.Kernel.BondScale.mass u
  have hm : 0 ≤ M := integral_nonneg fun _ => sq_nonneg _
  refine ⟨2*(1+A)+4*M/r^2,by positivity,fun k => ?_⟩
  rw [add_mul]
  by_cases hx : ‖k‖ ≤ r
  · apply le_add_of_le_of_nonneg _ (by positivity)
    refine (split_shift J.openSet hu hg.mem k).trans ?_
    change 2*(mismatch D u g k + ‖k‖^2 * A) ≤ _
    linarith only [hb k hx]
  apply le_add_of_nonneg_of_le (by positivity)
  refine (shift_bound hu J.openSet.measurableSet k).trans ?_
  have he : 4*M = (4*M/r^2)*r^2 := (div_mul_cancel₀ _ (by positivity)).symm
  exact he.trans_le (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hr.le (le_of_not_ge hx) 2) (by positivity))

theorem Detours.quotient_remainder (J : Detours D V δ L) (hu : Square u)
    (hg : Gradient D u g) {ε : ℕ → ℝ} (hp : ∀ n, 0 < ε n) (he : Tendsto ε atTop (𝓝 0))
    (z : E) :
    Tendsto (fun n => mismatch D u g (ε n • z) / (ε n)^2) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun α ha => ?_
  have ht : 0 < α/(‖z‖^2+1) := by positivity
  obtain ⟨s,hs,hb⟩ := J.remainder hu hg ht
  have hz : Tendsto (fun n => ‖ε n • z‖) atTop (𝓝 0) := by simpa using (he.smul_const z).norm
  filter_upwards [hz.eventually (gt_mem_nhds hs)] with n hn
  have hn' := hp n
  have hw : 0 ≤ mismatch D u g (ε n • z) := integral_nonneg fun _ => sq_nonneg _
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg hw (sq_nonneg _)),div_lt_iff₀
    (sq_pos_of_pos hn')]
  refine (hb _ hn.le).trans_lt ?_
  rw [norm_smul,Real.norm_of_nonneg hn'.le,mul_pow]
  have hq : α/(‖z‖^2+1)*(‖z‖^2+1) = α := div_mul_cancel₀ _ (by positivity)
  have hc : α/(‖z‖^2+1)*‖z‖^2 < α := by linarith only [ht,hq]
  rw [mul_left_comm (α/_),mul_comm α]
  exact mul_lt_mul_of_pos_left hc (sq_pos_of_pos hn')

#print axioms Detours.uniform
#print axioms Detours.quotient_remainder

end NonLocalLib.Application.G6.Physical
