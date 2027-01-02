module

public import NonLocalLib.Application.M11Linear
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# M11, checking (3.9)–(3.16) for the concentrated solutions

Both initial phases, the graph selections, and the smooth perturbation
vanish. The time derivative equals the spatial Laplacian in L². The
potential satisfies the Neumann condition against all H¹ tests.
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

variable (i : Fin d) (f : Test d)

theorem load_cont : Continuous (mode i f).g :=
  (continuous_const.add (continuous_const.mul continuous_id)).smul continuous_const
    |>.sub continuous_const

theorem bond_cont : Continuous (mode i f).b :=
  by
    change Continuous (fun t : ℝ => coefficient i • (t • f.source))
    fun_prop

theorem driven : Driven (ballRegion d) (kernel d (chosen i) 2) zeroGraph
    (fun _ => 0) 1 1 (mode i f) := by
  refine ⟨(mode_smooth i f).contDiffOn.absolutelyContinuousOnInterval,
    ae_of_all _ (mode_derivative i f),time_class (mode_smooth i f).continuous _,
    memLp_const f.source,memLp_const f.field,memLp_const f.vector,
    memLp_const 0,time_class (bond_cont i f) _,time_class (load_cont i f) _,tested i f,
    ae_of_all _ fun t => ⟨f.grad,bond_action i f t,?_,mode_equation i f t⟩⟩
  exact Lp.coeFn_zero ℝ 2 (vol (ballRegion d))

structure BallSolution (a : Run (ballRegion d)) : Prop where
  solution : Driven (ballRegion d) (kernel d (chosen i) 2) zeroGraph (fun _ => 0) 1 1 a
  initial : a.u 0 = 0
  member : Energy (kernel d (chosen i) 2) (a.u 0)
  graphInitial : FinitePhase.average (vol (ballRegion d)) (a.u 0) ∈
    interior {r | ∃ s, zeroGraph r s}
  energy : MemLp (fun t => Real.sqrt (‖a.u t‖^2 +
    form (kernel d (chosen i) 2) (a.u t) (a.u t))) ∞ (time 1)
  domain : MemLp (fun t => (a.u t,a.b t)) 2 (time 1)
  strong : ∃ b : ℝ → Fin d → Vector (ballRegion d), MemLp b 2 (time 1) ∧
    ∀ t, Neumann (ballRegion d) (a.m t) (a.p t) (b t) ∧
      HasDerivAt a.u (lap (ballRegion d) (b t)) t

theorem ball_solution : BallSolution i (mode i f) := by
  have hu := (mode_smooth i f).continuous
  refine ⟨driven i f,by simp [mode],(bond_action i f 0).energy,?_,?_,
    time_class (hu.prodMk (bond_cont i f)) _,fun _ => f.hessian,memLp_const f.hessian,
    fun t => ⟨f.neumann,mode_derivative i f t⟩⟩
  · rw [zero_conditions.2.2.2.1,interior_univ]
    exact mem_univ _
  have he : ∀ t, form (kernel d (chosen i) 2) ((mode i f).u t) ((mode i f).u t) =
      ⟪(mode i f).b t,(mode i f).u t⟫ :=
    fun t => ((bond_action i f t).dual _ (bond_action i f t).energy).2.symm
  simp_rw [he]
  exact time_class ((hu.norm.pow 2).add ((bond_cont i f).inner hu)).sqrt _

def vacant (d : ℕ) : Test d :=
  ⟨fun _ => 0,contDiff_const,HasCompactSupport.zero,by simp⟩

theorem vacant_field : (vacant d).field = 0 := by
  apply Lp.ext
  exact (vacant d).ae.trans (Lp.coeFn_zero _ _ _).symm

theorem vacant_source : (vacant d).source = 0 := by
  unfold Interior.source lap
  apply Finset.sum_eq_zero
  intro i _
  change (((vacant d).diff i).diff i).field = 0
  apply Lp.ext
  apply (((vacant d).diff i).diff i).ae.trans
  have he : ((vacant d).diff i).fn = fun _ => 0 := by
    funext x
    simp [Interior.diff,vacant,partialAt]
  apply EventuallyEq.trans _ (Lp.coeFn_zero _ _ _).symm
  refine ae_of_all _ fun x => ?_
  change partialAt i ((vacant d).diff i).fn x = 0
  rw [he]
  simp [partialAt]

theorem vacant_data (t : ℝ) :
    (mode i (vacant d)).u t = 0 ∧ (mode i (vacant d)).g t = 0 := by
  simp [mode,vacant_source,vacant_field]

end NonLocalLib.Application.M11.Stability
