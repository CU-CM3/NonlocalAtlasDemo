module

public import NonLocalLib.Application.G6BoundaryPaths
public import NonLocalLib.Kernel.BondCompact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# G6, a displacement across two segments and its affine error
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

def both (D : Set E) (h : E) := {x | x ∈ D ∧ x+h ∈ D}

def remSq (u : E → ℝ) (g : E → E) (h x : E) :=
  (u (x+h) - u x - ⟪h,g x⟫)^2

def mismatch (D : Set E) (u : E → ℝ) (g : E → E) (h : E) :=
  ∫ x in both D h, remSq u g h x

def turn (g : E → E) (h : E) (x : E) := ‖g (x+h) - g x‖^2

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem open_both (hd : IsOpen D) (h : E) : IsOpen (both D h) :=
  hd.inter (hd.preimage (continuous_id.add continuous_const))

theorem rem_integrable (hu : MemLp u 2 volume) (hg : MemLp g 2 volume) (h : E) :
    Integrable (remSq u g h) volume :=
  (((hu.comp_measurePreserving (measurePreserving_add_right volume h)).sub hu).sub
    (hg.const_inner (𝕜:=ℝ) h)).integrable_sq

theorem turn_integrable (hg : MemLp g 2 volume) (h : E) :
    Integrable (turn g h) volume := by
  have hh := (hg.comp_measurePreserving (measurePreserving_add_right volume h)).sub hg
  exact (memLp_two_iff_integrable_sq_norm hh.aestronglyMeasurable).mp hh

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem legs_ineq (u : E → ℝ) (g : E → E) (k h x : E) :
    remSq u g h x ≤
      3 * (remSq u g k x + remSq u g (k-h) (x+h) + ‖k-h‖^2 * turn g h x) := by
  have q := norm_inner_le_norm (𝕜:=ℝ) (k-h) (g (x+h)-g x)
  have hq := pow_le_pow_left₀ (norm_nonneg _) q 2
  rw [Real.norm_eq_abs,sq_abs,mul_pow] at hq
  let a := u (x+k) - u x - ⟪k,g x⟫
  let b := u (x+k) - u (x+h) - ⟪k-h,g (x+h)⟫
  let c := ⟪k-h,g (x+h)-g x⟫
  have eq : u (x+h) - u x - ⟪h,g x⟫ = a - b - c := by
    unfold a b c
    rw [inner_sub_right,inner_sub_left (𝕜:=ℝ) k h (g x)]
    ring
  unfold remSq turn
  rw [eq,show x+h+(k-h) = x+k by abel]
  change (a-b-c)^2 ≤ 3*(a^2 + b^2 + _)
  change c^2 ≤ _ at hq
  linarith only [hq,sq_nonneg (a+b),sq_nonneg (a+c),sq_nonneg (b-c)]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Detours.sizes (H : Detours D V δ L) (hr : 0 ≤ R) (hh : ‖h‖ ≤ R)
    {w : E} (hw : w ∈ V) : ‖R • w‖ ≤ L*R ∧ ‖R • w - h‖ ≤ L*R := by
  have hn := mul_le_mul_of_nonneg_right (H.large w hw) hr
  have he : ‖R • w‖ = R*‖w‖ := by rw [norm_smul,Real.norm_of_nonneg hr]
  exact ⟨by linarith,(norm_sub_le _ _).trans (by linarith)⟩

#print axioms open_both
#print axioms rem_integrable
#print axioms turn_integrable
#print axioms legs_ineq
#print axioms Detours.sizes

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

/-- Extends an integral estimate on interior segments to all pairs. The
last term controls the translation of the reference vector field. -/
theorem Detours.compare (H : Detours D V δ L) (hu : MemLp u 2 volume)
    (hg : MemLp g 2 volume) (hR : R ∈ Ioc (0:ℝ) δ) (hh : ‖h‖ ≤ R)
    (hseg : ∀ k : E, ‖k‖ ≤ L*R → (∫ x in strip D k, remSq u g k x) ≤ B)
    (ht : (∫ x, turn g h x) ≤ M) :
    mismatch D u g h ≤ (V.card:ℝ) * (3 * (B+B+(L*R)^2*M)) := by
  let F := fun k => (strip D k).indicator (remSq u g k)
  let A (w : E) (x : E) := 3 * (F (R • w) x + F (R • w-h) (x+h) + (L*R)^2 * turn g h x)
  have hF (k : E) : Integrable (F k) volume :=
    (rem_integrable hu hg k).indicator (open_strip H.openSet k).measurableSet
  have hp (k y : E) : 0 ≤ F k y := by
    exact indicator_nonneg (fun _ _ => sq_nonneg _) _
  have hA (w : E) : Integrable (A w) volume :=
    (((hF _).add ((hF _).comp_add_right h)).add
      ((turn_integrable hg h).const_mul _)).const_mul _
  have hA' (w : E) (x : E) : 0 ≤ A w x :=
    mul_nonneg (by norm_num) (add_nonneg (add_nonneg (hp _ _) (hp _ _))
      (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
  have hi : mismatch D u g h ≤ ∫ x, ∑ w ∈ V, A w x := by
    rw [mismatch,← integral_indicator (open_both H.openSet h).measurableSet]
    refine integral_mono ((rem_integrable hu hg h).indicator (open_both H.openSet h).measurableSet)
      (integrable_finsetSum V fun w _ => hA w) (fun x => ?_)
    by_cases hx : x ∈ both D h
    · obtain ⟨w,hw,hx₁,hx₂⟩ := H.legs R hR h hh x hx.1 hx.2
      refine le_trans ?_ (Finset.single_le_sum (f:=fun w => A w x) (fun _ _ => hA' _ _) hw)
      unfold A F
      rw [indicator_of_mem hx,indicator_of_mem hx₁,indicator_of_mem hx₂]
      refine (legs_ineq u g (R • w) h x).trans ?_
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (H.sizes hR.1.le hh hw).2 2) (sq_nonneg _))) (by norm_num)
    · rw [indicator_of_notMem hx]
      exact Finset.sum_nonneg fun _ _ => hA' _ _
  refine hi.trans ?_
  rw [integral_finsetSum V (fun w _ => hA w)]
  have hB (k : E) (hk : ‖k‖ ≤ L*R) : ∫ x, F k x ≤ B := by
    unfold F
    rw [integral_indicator (open_strip H.openSet _).measurableSet]
    exact hseg k hk
  calc
    _ ≤ ∑ _w ∈ V, 3 * (B+B+(L*R)^2*M) := by
      refine Finset.sum_le_sum fun w hw => ?_
      obtain ⟨hs,hs'⟩ := H.sizes hR.1.le hh hw
      unfold A
      rw [integral_const_mul,integral_add (f:=fun y => F (R • w) y + F (R • w-h) (y+h)) ((hF _).add ((hF _).comp_add_right h))
        ((turn_integrable hg h).const_mul _),integral_add (hF _) ((hF _).comp_add_right h),
        integral_add_right_eq_self,integral_const_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hB _ hs) (hB _ hs'))
        (mul_le_mul_of_nonneg_left ht (sq_nonneg _))) (by norm_num)
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]

#print axioms Detours.compare

end NonLocalLib.Application.G6.Physical
