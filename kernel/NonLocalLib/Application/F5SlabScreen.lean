module

public import NonLocalLib.Application.F5SlabRadial
public import NonLocalLib.Application.F5SlabCaps
public import NonLocalLib.Application.F5SlabBelt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, cutting off a test inside one phase
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.ClassicalArea
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


variable {E F Ω : Set (Space n)} {x y z e v h p : Space n}
  {U V W : Space n → Space n} {f g q : Space n → ℝ}
  {A B C D L P M R r s t a c d ε δ η : ℝ}
  {b : OrthonormalBasis (Fin n) ℝ (Space n)}

def offset (x e : X) (d : ℝ) (z : X) := (height x e z + 3*d)/d

def screen (x e : X) (d : ℝ) := Real.smoothTransition ∘ offset x e d

def incline (x e : X) (d : ℝ) (y : X) := deriv Real.smoothTransition (offset x e d y)/d

theorem offset_smooth (x e : X) (d : ℝ) : ContDiff ℝ 1 (offset x e d) :=
  ((height_smooth x e).add contDiff_const).div_const _

theorem screen_smooth (x e : X) (d : ℝ) : ContDiff ℝ 1 (screen x e d) :=
  Real.smoothTransition.contDiff.comp (offset_smooth x e d)

theorem screen_range (x e y : X) (d : ℝ) : screen x e d y ∈ Icc (0:ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem screen_top (hd : 0 < d) (hh : -(2*d) ≤ height x e y) :
    screen x e d y = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div hd).mpr (by linarith))

theorem screen_low (hd : 0 < d) (hh : height x e y ≤ -(3*d)) :
    screen x e d y = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le)

theorem incline_nn (x e y : X) (hd : 0 < d) : 0 ≤ incline x e d y :=
  div_nonneg Real.smoothTransition.monotone.deriv_nonneg hd.le

theorem screen_deriv (x e y v : X) (d : ℝ) :
    fderiv ℝ (screen x e d) y v = incline x e d y * ⟪e,v⟫ := by
  have h : HasFDerivAt (height x e) (innerSL ℝ e) y := by
    exact (innerSL ℝ e).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const x)
  have hs := (h.add_const (3*d)).fun_const_smul d⁻¹
  have hc : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  have hh := (hc.differentiable one_ne_zero (d⁻¹*(height x e y + 3*d))).hasDerivAt
  have heq : screen x e d = Real.smoothTransition ∘ (fun z => d⁻¹ • (height x e z + 3*d)) := by
    ext z
    simp [screen,offset,div_eq_inv_mul]
  rw [heq,(hh.hasFDerivAt.comp y hs).fderiv,ContinuousLinearMap.comp_apply]
  change (d⁻¹ * ⟪e,v⟫) * deriv Real.smoothTransition (d⁻¹*(height x e y + 3*d)) = _
  simp only [incline,offset,div_eq_inv_mul]
  ring

theorem product_deriv (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (y v : X) :
    fderiv ℝ (marked f g) y v = f y * fderiv ℝ g y v + fderiv ℝ f y v * g y := by
  have hd := (hf.differentiable one_ne_zero y).hasFDerivAt.mul
    (hg.differentiable one_ne_zero y).hasFDerivAt
  change fderiv ℝ (f*g) y v = _
  rw [hd.fderiv,mul_comm (fderiv ℝ f y v)]
  rfl

#print axioms screen_deriv

end NonLocalLib.Application.F5.ClassicalArea
