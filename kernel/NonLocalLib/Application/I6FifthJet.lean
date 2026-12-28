module

public import NonLocalLib.Application.I6FifthBoundary
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The volume Hessian and the completed second-derivative graph
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {T : Board d h C N ι σ}

abbrev MatrixSpace (T : Board d h C N ι σ) :=
  Lp (Plane d →L[ℝ] Plane d) 2 (baseVol T)

def jet (T : Board d h C N ι σ) (f : Field d) : PairSpace T × MatrixSpace T :=
  (smoothPair T f,readField T f.smooth)

theorem hessian_sq (T : Board d h C N ι σ) (f : Field d) :
    ‖readField T f.smooth‖^2 = ∫ x in body T, ‖f.Hess x‖^2 := by
  have hn : ‖readField T f.smooth‖ = ‖readField T f.smooth.norm‖ := by
    rw [readField,readField,Lp.norm_toLp,Lp.norm_toLp,eLpNorm_norm f.Hess f.smooth.aestronglyMeasurable]
  rw [hn,read_sq]
  simp

def blank (d : ℕ) : Field d where
  u := fun _ => 0
  grad := fun _ => 0
  Hess := fun _ => 0
  first := by intro x; rw [map_zero]; exact hasFDerivAt_const _ _
  second := fun _ => hasFDerivAt_const _ _
  smooth := continuous_const

def plus (f g : Field d) : Field d where
  u := f.u + g.u
  grad := f.grad + g.grad
  Hess := f.Hess + g.Hess
  first := by intro x; rw [Pi.add_apply,map_add]; exact (f.first x).add (g.first x)
  second := fun x => (f.second x).add (g.second x)
  smooth := f.smooth.add g.smooth

def times (r : ℝ) (f : Field d) : Field d where
  u := r • f.u
  grad := r • f.grad
  Hess := r • f.Hess
  first := by
    intro x
    rw [Pi.smul_apply,map_smul]
    exact (f.first x).const_smul r
  second := fun x => (f.second x).const_smul r
  smooth := continuous_const.smul f.smooth

variable {G : Type*} [NormedAddCommGroup G] {f g : Plane d → G}

theorem read_zero (T : Board d h C N ι σ) (hf : Continuous f) (h0 : ∀ x, f x = 0) :
    readField T hf = 0 := by
  apply Lp.ext
  filter_upwards [read_ae T hf,Lp.coeFn_zero G 2 (baseVol T)] with x he hz
  exact he.trans ((h0 x).trans hz.symm)

theorem read_add (T : Board d h C N ι σ) (hf : Continuous f) (hg : Continuous g) :
    readField T (hf.add hg) = readField T hf + readField T hg := by
  apply Lp.ext
  filter_upwards [read_ae T (hf.add hg),read_ae T hf,read_ae T hg,
    Lp.coeFn_add (readField T hf) (readField T hg)] with x he hf' hg' hz
  rw [he,hz,Pi.add_apply,Pi.add_apply,hf',hg']

theorem read_smul [NormedSpace ℝ G] (T : Board d h C N ι σ) (r : ℝ) (hf : Continuous f) :
    readField T ((continuous_const (y:=r)).smul hf) = r • readField T hf := by
  apply Lp.ext
  filter_upwards [read_ae T ((continuous_const (y:=r)).smul hf),read_ae T hf,
    Lp.coeFn_smul r (readField T hf)] with x he hf' hz
  rw [he,hz,Pi.smul_apply,hf']
  rfl

#print axioms hessian_sq

end NonLocalLib.Application.I6.Graded.Fifth
