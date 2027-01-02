module

public import NonLocalLib.Application.M11ConstantKernel
public import NonLocalLib.Kernel.RegionConcentration
public import NonLocalLib.Kernel.RegionEvolution
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# M11, a driven solution with a prescribed Neumann potential

The graph is the zero graph on the whole real line. Both the viscosity
and final time are one. The chosen fixed kernel acts by a positive
constant on every spatial phase used in this construction.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.M11.Stability

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open Function

open NonLocalLib.Kernel ConservedPhase ViscousPhase RegionField RadialMass
open NonLocalLib.Application.M11.Limit

variable {d : ℕ}

def zeroGraph (_ s : ℝ) := s = 0

theorem zero_conditions :
    Nondecreasing zeroGraph ∧ zeroGraph 0 0 ∧
    (∀ r a, (∀ s b, zeroGraph s b → 0 ≤ (a-b)*(r-s)) → zeroGraph r a) ∧
    {r | ∃ a, zeroGraph r a} = univ ∧
    ∀ r a, zeroGraph r a ↔ ∀ z : ℝ, (0:ℝ) + a * (z-r) ≤ 0 := by
  refine ⟨?_,rfl,?_,eq_univ_of_forall fun _ => ⟨0,rfl⟩,?_⟩
  · intro r s a b ha hb
    simp only [zeroGraph] at ha hb
    simp [ha,hb]
  · intro r a h
    unfold zeroGraph
    linarith [h (r+1) 0 rfl,h (r-1) 0 rfl]
  intro r a
  unfold zeroGraph
  constructor
  · rintro rfl
    simp
  intro h
  linarith [h (r+1),h (r-1)]

theorem time_class {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} (hf : Continuous f)
    (p : ℝ≥0∞) : MemLp f p (time 1) := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0:ℝ) 1) hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable M
    ((ae_restrict_mem measurableSet_Icc).mono fun x hx => hM x hx)

abbrev BallField (d : ℕ) := RegionField.Field (ballRegion d)
abbrev Test (d : ℕ) := Interior (ballRegion d)

variable (i : Fin d) (f : Test d)

def mode : Run (ballRegion d) where
  u t := t • f.source
  v _ := f.source
  m _ := f.field
  p _ := f.vector
  q _ := 0
  b t := coefficient i • (t • f.source)
  g t := (1 + coefficient i * t) • f.source - f.field

theorem mean_zero (t : ℝ) : ∫ x, (t • f.source : BallField d) x ∂vol (ballRegion d) = 0 := by
  rw [integral_congr_ae (Lp.coeFn_smul t f.source)]
  simp only [Pi.smul_apply,integral_smul,f.centered,smul_zero]

theorem mode_derivative (t : ℝ) : HasDerivAt (mode i f).u f.source t := by
  simpa [mode] using (hasDerivAt_id' t).smul_const f.source

theorem mode_smooth : ContDiff ℝ 1 (mode i f).u :=
  contDiff_id.smul contDiff_const

theorem bond_action (t : ℝ) :
    Bonds (kernel d (chosen i) 2) ((mode i f).u t) ((mode i f).b t) :=
  action i _ (mean_zero f t)

theorem mode_equation (t : ℝ) :
    (mode i f).m t = (1 : ℝ) • (mode i f).v t + (mode i f).b t +
      (mode i f).q t + (0 : BallField d) - (mode i f).g t := by
  simp [mode,add_smul,mul_smul]

theorem tested :
    Tested (grad (ballRegion d)) 1 (Run.curve (ballRegion d) (mode i f)) := by
  intro a p h
  change AbsolutelyContinuousOnInterval (fun t : ℝ => ⟪t • f.source,a⟫) 0 1 ∧
    ∀ᵐ t ∂time 1, deriv (fun s : ℝ => ⟪s • f.source,a⟫) t = -⟪p,f.vector⟫
  simp only [real_inner_smul_left,f.green h]
  constructor
  · exact (contDiff_id.mul contDiff_const).contDiffOn.absolutelyContinuousOnInterval
  exact ae_of_all _ fun _ => by simp [real_inner_comm]

end NonLocalLib.Application.M11.Stability
