module

public import NonLocalLib.Application.M10Flow
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# M10, initial data and all selections in (2.15)–(2.23)

The estimates use the normalized measure on the torus. In the H¹ norm
the gradient part vanishes, including for every admissible initial
chemical potential when the starting phase is a nonzero constant.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.M10.Flow

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open Function

open NonLocalLib.Kernel ConservedPhase TorusFields AbsoluteGraph RadialMass

variable {d : ℕ}

def energy (K : Kernel d) (a : Field d) := form K a a / 2
def size (p : ℝ≥0∞) (a : Field d) := (eLpNorm (⇑a) p (prob d)).toReal
def norm1 (a : Field d) (p : Vector d) := Real.sqrt (‖a‖^2 + ‖p‖^2)

def Initial (K : Kernel d) (a : Field d) : Prop :=
  Integrable (fun x => |a x|) (prob d) ∧
  Integrable (increments K a a) ((prob d).prod (prob d)) ∧
  mean a ∈ interior {r : ℝ | ∃ s, Supports r s}

def Uniform (K : Kernel d) (a : Field d) : Prop :=
  Initial K a ∧ ‖a‖^2 + (∫ x, |a x| ∂prob d) + energy K a ≤ 2 ∧ mean a ∈ Icc (-1) 1

def EveryPotential (K : Kernel d) (a : Field d) : Prop :=
  MemLp (⇑a) 6 (prob d) ∧ (∃ b q, Action K a b ∧ selection Supports a q) ∧
  ∀ b q, Action K a b → selection Supports a q →
    ∃ p, (grad d).test (b+q) p ∧ size 6 a + norm1 (b+q) p ≤ 2

theorem init_const (K : Kernel d) (r : ℝ) : Initial K (Const (prob d) r) := by
  refine ⟨(Lp.memLp _).integrable (by norm_num) |>.abs,?_,?_⟩
  · exact (integrable_zero _ _ _).congr (increments_zero K r _).symm
  rw [full_domain,interior_univ]
  exact mem_univ _

theorem const_energy (K : Kernel d) (r : ℝ) : energy K (Const (prob d) r) = 0 := by
  rw [energy,form,integral_congr_ae (increments_zero K r _)]
  simp

theorem uniform_const (K : Kernel d) {r : ℝ} (hr : |r| ≤ 1) :
    Uniform K (Const (prob d) r) := by
  refine ⟨init_const K r,?_,by rw [mean_const]; exact abs_le.mp hr⟩
  have he : (fun x => |Const (prob d) r x|) =ᵐ[prob d] fun _ => |r| :=
    (const_ae (prob d) r).mono fun _ h => congrArg abs h
  rw [const_norm,integral_congr_ae he,integral_const,probReal_univ,one_smul,const_energy]
  nlinarith [abs_nonneg r]

theorem norm1_const (r : ℝ) : norm1 (Const (prob d) r) 0 = |r| := by
  simp [norm1,const_norm,Real.sqrt_sq_eq_abs]

theorem size_const (r : ℝ) : size 6 (Const (prob d) r) = |r| := by
  rw [size,eLpNorm_congr_ae (const_ae _ r),eLpNorm_const]
  · simp
  · norm_num
  · exact NeZero.ne _

theorem every_const (K : Kernel d) {r s : ℝ} (hr : |r| ≤ 1) (hs : Supports r s)
    (he : ∀ z, Supports r z → z = s) : EveryPotential K (Const (prob d) r) := by
  refine ⟨(memLp_const r).ae_eq (const_ae _ r).symm,
    ⟨0,Const _ s,const_action K r,const_selection.mpr hs⟩,?_⟩
  intro b q hb hq
  have eq : q = Const (prob d) s := by
    apply Lp.ext
    filter_upwards [hq,const_ae (prob d) r,const_ae (prob d) s] with x hx hy hz
    rw [hy] at hx
    exact (he _ hx).trans hz.symm
  rw [eq,hb.unique (const_action K r),zero_add]
  refine ⟨0,grad_const s,?_⟩
  rw [size_const,norm1_const]
  linarith [(contact.mp hs).1]

end NonLocalLib.Application.M10.Flow
