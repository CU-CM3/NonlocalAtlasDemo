module

public import NonLocalLib.Application.E7FifthFrontKernel
public import NonLocalLib.Application.E7GateFlux
public import NonLocalLib.Application.E7TailSpace
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E7 · Translation and short-range integrals
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.E7Fifth.Viscous.FrontEnergy
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {a b c d k s r T t A B C L D M η δ μ α β q h w v n g Q P F ρ ε m B₀ l j R : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

def level (B : ℝ) (e x : E) := B + ⟪e,x⟫
def wall (L B : ℝ) (e x : E) := quad L (level B e x)
def rise (L B : ℝ) (e x : E) := speed L (level B e x)
def gap (L B η : ℝ) (e : E) (u : E → ℝ) (x : E) :=
  excess η (u x) (wall L B e x)
def billAt (L B : ℝ) (e : E) (u : E → ℝ) (x : E) :=
  load L (level B e x) (u x)
def amountAt (L B η : ℝ) (e : E) (u : E → ℝ) (x : E) :=
  billAt L B e u x * gap L B η e u x ^ 2

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem level_shift (B : ℝ) (e x y : E) :
    level B e (x+y) = level B e x + ⟪e,y⟫ := by rw [level,level,inner_add_right,add_assoc]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem gap_cont (hu : Continuous u) (L B η : ℝ) (e : E) :
    Continuous (gap L B η e u) := by
  unfold gap excess wall quad ramp level
  fun_prop

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem bill_cont (hu : Continuous u) (L B : ℝ) (e : E) :
    Continuous (billAt L B e u) := by
  unfold billAt load quad speed ramp level
  fun_prop

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem gap_compact (hu : Tendsto u (cocompact E) (𝓝 0))
    (hL : 0 < L) (he : 0 < η) (B : ℝ) (e : E) : HasCompactSupport (gap L B η e u) := by
  obtain ⟨s,hs,hh⟩ := mem_cocompact.mp (hu.eventually_lt_const he)
  apply HasCompactSupport.intro hs
  intro x hx
  have h : u x < η := hh hx
  exact max_eq_right (sub_nonpos.mpr (h.le.trans
    (le_add_of_nonneg_left (quad_nonneg hL.le (level B e x)))))

omit [Nontrivial E] in
theorem compact_test (hu : Slice L M u) (hL : 0 < L) (hη : 0 < η) (B : ℝ) (e : E)
    (f : E → ℝ) (hf : Continuous f) (hs : ∀ x, gap L B η e u x = 0 → f x = 0) :
    Integrable f := by
  apply hf.integrable_of_hasCompactSupport
  exact HasCompactSupport.of_support_subset_isCompact (gap_compact hu.zero hL hη B e)
    (fun x hx => subset_closure (show x ∈ Function.support (gap L B η e u) from
      fun eq => hx (hs x eq)))

omit [Nontrivial E] in
theorem amount_int (hu : Slice L M u) (hL : 0 < L) (hη : 0 < η) (B : ℝ) (e : E) :
    Integrable (amountAt L B η e u) := by
  apply compact_test hu hL hη B e
  · exact (bill_cont hu.cont L B e).mul ((gap_cont hu.cont L B η e).pow 2)
  intro x hx; simp [amountAt,hx]

omit [Nontrivial E] in
theorem amount_mem (hu : Slice L M u) (hL : 0 < L) (hη : 0 ≤ η) (B : ℝ) (e x : E) :
    amountAt L B η e u x ∈ Icc (0:ℝ) (3*L*gap L B η e u x^2) :=
  load_mem hL hη (hu.bounds x) (t:=level B e x) (v:=gap L B η e u x) rfl

#print axioms level_shift
#print axioms gap_cont
#print axioms bill_cont
#print axioms gap_compact
#print axioms compact_test
#print axioms amount_int
#print axioms amount_mem

end NonLocalLib.Application.E7Fifth.Viscous.FrontEnergy

namespace NonLocalLib.Application.E7Fifth.Viscous.FrontEnergy
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {a b c d k s r T t A B C L D M η δ μ α β q h w v n g Q P F ρ ε m B₀ l j R : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

def fluxPair (c k L η B : ℝ) (e : E) (u : E → ℝ) (y x : E) :=
  turn c k L η (level B e x) ⟪e,y⟫ (gap L B η e u x) (u x) (u (x+y)) (u (x-y))

def moveCell (c k L η B : ℝ) (e : E) (u : E → ℝ) (y x : E) :=
  transferCell c k L η (level B e x) ⟪e,y⟫ (gap L B η e u x) (gap L B η e u (x+y))

omit [Nontrivial E] in
theorem fluxPair_int (hu : Slice L M u) (hL : 0 < L) (hη : 0 < η)
    (B : ℝ) (e : E) (c k : ℝ) (y : E) : Integrable (fluxPair c k L η B e u y) := by
  apply compact_test hu hL hη B e
  · have ho := gap_cont hu.cont L B η e
    have h := hu.cont
    unfold fluxPair turn stroke quad speed ramp level
    fun_prop
  intro x hx; simp [fluxPair,turn,stroke,hx]

omit [Nontrivial E] in
theorem cell_int (hu : Slice L M u) (hL : 0 < L) (hη : 0 < η)
    (B : ℝ) (e : E) (c k g : ℝ) :
    Integrable (fun x => cell c k L η (level B e x-g) g (gap L B η e u x)) := by
  apply compact_test hu hL hη B e
  · have h := gap_cont hu.cont L B η e
    unfold cell flat tilt speed quad ramp level
    fun_prop
  intro x hx; simp [cell,hx]

omit [Nontrivial E] in
theorem moveCell_zero (hu : Slice L M u) (hL : 0 < L) (hη : 0 < η)
    (B : ℝ) (e : E) (c k : ℝ) (y : E) : Integrable (moveCell c k L η B e u y) ∧
      (∫ x, moveCell c k L η B e u y x) = 0 := by
  let f := fun x => cell c k L η (level B e x-⟪e,y⟫) ⟪e,y⟫ (gap L B η e u x)
  have hf : Integrable f := cell_int hu hL hη B e c k _
  have eq : moveCell c k L η B e u y = fun x => f (x+y) - f x := by
    funext x
    unfold f moveCell transferCell
    rw [level_shift,add_sub_cancel_right]
  rw [eq]
  refine ⟨(hf.comp_add_right y).sub hf,?_⟩
  rw [integral_sub (hf.comp_add_right y) hf,integral_add_right_eq_self,sub_self]

omit [Nontrivial E] in
theorem along_side (hu : Slice L M u) (hL : 0 < L) (hη : 0 ≤ η)
    (hk : 0 < k) (B c : ℝ) (e y x : E) :
    faceFlux c k L η (level B e x) ⟪e,y⟫ (gap L B η e u x) * (u (x+y)-u x) ≤
      moveCell c k L η B e u y x +
        cellCost c k L η (level B e x) ⟪e,y⟫ (gap L B η e u x) (u x) := by
  apply one_bond hk hL hη (hu.bounds x).1 (hu.bounds (x+y)).1 rfl _ c
  rw [← level_shift]
  rfl

#print axioms fluxPair_int
#print axioms cell_int
#print axioms moveCell_zero
#print axioms along_side

end NonLocalLib.Application.E7Fifth.Viscous.FrontEnergy

namespace NonLocalLib.Application.E7Fifth.Viscous.FrontEnergy
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {a b c d k s r T t A B C L D M η δ μ α β q h w v n g Q P F ρ ε m B₀ l j R : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

def toll (α c k L η B : ℝ) (e : E) (u : E → ℝ) (y : E) :=
  radial α y * ∫ x, fluxPair c k L η B e u y x

omit [Nontrivial E] in
theorem short_bound (hu : Slice L M u) (hL : 0 < L) (hη : 0 ≤ η)
    (hc : 0 < c) (hk : 0 < k) (B : ℝ) (he : ‖e‖ ≤ ρ) (hy : ρ*‖y‖ ≤ 1) (x : E) :
    fluxPair c k L η B e u y x ≤
      moveCell c k L η B e u y x + moveCell c k L η B e u (-y) x +
        pairNumber c k * L * (ρ*‖y‖)^2 * amountAt L B η e u x := by
  have hp := along_side hu hL hη hk B c e y x
  have hn := along_side hu hL hη hk B c e (-y) x
  rw [inner_neg_right,← sub_eq_add_neg] at hn
  have hd := plane_dir he y
  have h := cost_pair hc hk hL hη (hu.bounds x)
    (t:=level B e x) (v:=gap L B η e u x) rfl (hd.trans hy)
  have hg : ⟪e,y⟫ ^ 2 ≤ (ρ*‖y‖)^2 := by
    rw [sq_le_sq,abs_of_nonneg ((abs_nonneg _).trans hd)]
    exact hd
  have hq := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg
    (mul_pos (pairNumber_pos hc hk) hL).le) (amount_mem hu hL hη B e x).1
  rw [fluxPair,turn_expand]
  unfold amountAt billAt at hq ⊢
  linarith only [hp,hn,h,hq]

omit [Nontrivial E] in
theorem short_total (hu : Slice L M u) (hL : 0 < L) (hη : 0 < η)
    (hc : 0 < c) (hk : 0 < k) (B : ℝ) (he : ‖e‖ ≤ ρ) (hy : ρ*‖y‖ ≤ 1) :
    (∫ x, fluxPair c k L η B e u y x) ≤
      pairNumber c k*L*(ρ*‖y‖)^2 * (∫ x, amountAt L B η e u x) := by
  obtain ⟨hp,ep⟩ := moveCell_zero hu hL hη B e c k y
  obtain ⟨hn,en⟩ := moveCell_zero hu hL hη B e c k (-y)
  have hq := amount_int hu hL hη B e
  have hh : Integrable (fun x => moveCell c k L η B e u y x + moveCell c k L η B e u (-y) x) :=
    hp.add hn
  refine (integral_mono (fluxPair_int hu hL hη B e c k y)
    (hh.add (hq.const_mul (pairNumber c k*L*(ρ*‖y‖)^2)))
    (short_bound hu hL hη.le hc hk B he hy)).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add hh (hq.const_mul _),integral_add hp hn,
    ep,en,zero_add,zero_add,integral_const_mul]

omit [Nontrivial E] in
theorem short_toll (hu : Slice L M u) (hL : 0 < L) (hη : 0 < η)
    (hc : 0 < c) (hk : 0 < k) (B : ℝ) (hρ : 0 < ρ) (he : ‖e‖ ≤ ρ)
    (hy : ‖ρ • y‖ ≤ 1) (α : ℝ) :
    toll α c k L η B e u y ≤ ρ^α*(∫ x, amountAt L B η e u x)*pairNumber c k*L*
      gain 2 α (ρ • y) := by
  have h' : ρ*‖y‖ ≤ 1 := by rwa [norm_smul_of_nonneg hρ.le] at hy
  refine (mul_le_mul_of_nonneg_left (short_total hu hL hη hc hk B he h') (rad_nn α y)).trans_eq ?_
  rw [radial_scale hρ, gain,min_eq_left hy,Real.rpow_two,norm_smul_of_nonneg hρ.le]
  ring

#print axioms short_bound
#print axioms short_total
#print axioms short_toll

end NonLocalLib.Application.E7Fifth.Viscous.FrontEnergy

namespace NonLocalLib.Application.E7Fifth.Viscous.FrontEnergy
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {a b c d k s r T t A B C L D M η δ μ α β q h w v n g Q P F ρ ε m B₀ l j R : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

def liftPair (f u : E → ℝ) (y x : E) := f x*(u (x+y)+u (x-y))
def massPair (f u : E → ℝ) (y : E) := ∫ x, liftPair f u y x

variable {f : E → ℝ}

omit [Nontrivial E] in
theorem lift_nonneg (hu : Slice L M u) (hf : ∀ x, 0 ≤ f x) (y x : E) :
    0 ≤ liftPair f u y x :=
  mul_nonneg (hf x) (add_nonneg (hu.bounds _).1 (hu.bounds _).1)

omit [Nontrivial E] in
theorem lift_int (hu : Slice L M u) (hf : ∀ x, 0 ≤ f x)
    (h : Integrable f) (y : E) : Integrable (liftPair f u y) := by
  have hm := hu.cont
  refine (h.mul_const (2*L)).mono' (h.1.mul
    (show Continuous (fun x => u (x+y)+u (x-y)) by fun_prop).aestronglyMeasurable) ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (lift_nonneg hu hf _ _)]
  exact mul_le_mul_of_nonneg_left (by
    rw [two_mul]
    exact add_le_add (hu.bounds (x+y)).2 (hu.bounds (x-y)).2) (hf x)

omit [Nontrivial E] in
theorem height_bound (hu : Slice L M u) (hf : ∀ x, 0 ≤ f x)
    (h : Integrable f) (y : E) : massPair f u y ≤ (∫ x, f x)*(2*L) := by
  rw [← integral_mul_const]
  refine integral_mono (lift_int hu hf h y) (h.mul_const _) (fun x => ?_)
  rw [two_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (hu.bounds _).2 (hu.bounds _).2) (hf x)

omit [Nontrivial E] in
theorem fixed_point_mass (hu : Slice L M u) (f : E → ℝ) (x : E) :
    (∫ y, liftPair f u y x) = f x*(2 * ∫ z, u z) := by
  unfold liftPair
  rw [integral_const_mul,integral_add (hu.int.comp_add_left x) (hu.int.comp_sub_left x),
    integral_add_left_eq_self,integral_sub_left_eq_self,two_mul]

omit [Nontrivial E] in
theorem total_mass (hu : Slice L M u) (hf : ∀ x, 0 ≤ f x)
    (hh : Continuous f) (hw : Integrable f) :
    Integrable (massPair f u) ∧
    (∫ y, massPair f u y) ≤ (∫ x, f x)*(2*M) := by
  let g := fun p : E × E => liftPair f u p.2 p.1
  have hm : Continuous g := by
    have h := hu.cont
    unfold g liftPair
    fun_prop
  have hi : Integrable g (volume.prod volume) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall fun x => ((hu.int.comp_add_left x).add
        (hu.int.comp_sub_left x)).const_mul (f x),?_⟩
    apply (hw.mul_const (2*∫ z, u z)).congr
    apply Eventually.of_forall
    intro x
    dsimp only [g]
    simp_rw [Real.norm_of_nonneg (lift_nonneg hu hf _ x)]
    exact (fixed_point_mass hu f x).symm
  refine ⟨hi.integral_prod_right,?_⟩
  change (∫ y, ∫ x, g (x,y)) ≤ _
  rw [← integral_prod_symm _ hi, integral_prod _ hi]
  dsimp only [g]
  simp_rw [fixed_point_mass hu]
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_left (by linarith only [hu.mass]) (integral_nonneg hf)

#print axioms lift_nonneg
#print axioms lift_int
#print axioms height_bound
#print axioms fixed_point_mass
#print axioms total_mass

end NonLocalLib.Application.E7Fifth.Viscous.FrontEnergy
