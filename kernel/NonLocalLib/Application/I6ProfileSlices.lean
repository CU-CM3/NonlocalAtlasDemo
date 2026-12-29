module
public import NonLocalLib.Application.I6ProfileUnique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · actual values on closed mesh layers, including both endpoints
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Cylinder
open scoped RealInnerProductSpace
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal
open NonLocalLib.Kernel.Energy NonLocalLib.Kernel.Extension
variable {H F E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {B : Base H F} {s Y h K L γ R : ℝ} {M : ℕ}

variable {t r : ℝ}

variable [CompleteSpace H] [CompleteSpace F]

variable {i : ℕ}

theorem put_on_layer (B : Base H F) (S : Scale s Y) (hinj : Function.Injective B.inc)
    (hg : 0 < γ) (hM : 0 < M) {w : ℕ → F} (hw : w M = 0) (hi : i < M) :
    let a := level Y γ M i
    let b := level Y γ M (i+1)
    EqOn (path (put B S hinj γ M w : Space F H Y) s)
      (fun t => Base.point a b t (B.inc (w i)) (B.inc (w (i+1)))) (Icc a b) := by
  let a := level Y γ M i
  let b := level Y γ M (i+1)
  let z := (put B S hinj γ M w : Space F H Y)
  have hab : a < b := level_strict S.height hg hM (Nat.lt_succ_self i)
  have ha : 0 ≤ a := (level_range S.height hg hM hi.le).1
  have hb : b ≤ Y := (level_range S.height hg hM hi).2
  have hc : ContinuousOn (path z s) (Icc a b) := by
    apply (path_ac S z).continuousOn.mono
    rw [uIcc_of_le S.height.le]
    exact Icc_subset_Icc ha hb
  have hd : Continuous (fun t => Base.point a b t (B.inc (w i)) (B.inc (w (i+1)))) := by
    unfold Base.point
    fun_prop
  have hr : ∀ᵐ t ∂measure Y, t ∈ Ioc a b →
      path z s t = Base.point a b t (B.inc (w i)) (B.inc (w (i+1))) := by
    filter_upwards [energy_compatible B S (put B S hinj γ M w).property,
      profile_rep B S (level_strict S.height hg hM) hi hw,
      ae_restrict_mem measurableSet_Ioc] with y he hp hy ht
    rw [← he,slice,put_val B S hinj hg hM,hp ht]
    change B.inc (reciprocal s y • factor s y • Base.point a b y (w i) (w (i+1))) = _
    rw [smul_smul,cancellation S.order hy.1,one_smul,Base.point,map_add,map_smul,map_sub]
    rfl
  refine Measure.eqOn_Icc_of_ae_eq volume hab.ne ?_ hc hd.continuousOn
  rw [← restrict_Ioc_eq_restrict_Icc]
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc ha hb) hr] with t ht he
  exact he ht

#print axioms put_on_layer

end NonLocalLib.Application.I6.Graded.Cylinder
