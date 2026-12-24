module

public import NonLocalLib.Application.S12InterpolationExchange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Two components of the peridynamic operator

The coefficients of (8) remain separate. The first
contribution is the centered pair. For the second we keep
the nonlocal gradient of the nonlocal divergence, including
the intermediate interpolation of the latter in the
collocation scheme on p. 11.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.S12.Interpolation

open Set Filter Topology Function NonLocalLib.Kernel.CubicSpline
open scoped Classical

variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {h x y z s : ι → ℝ} {i j : ι} {u v w : ScalarMap ι}
variable {Hmax B M : ℝ}

open MeasureTheory

variable {ν : Measure (ι → ℝ)}

abbrev Displacement (ι : Type*) := ι → ScalarMap ι

def divergence (ν : Measure (ι → ℝ)) (U : Displacement ι) (x : ι → ℝ) :=
  ∑ j, gradOp ν j (U j) x

def bonds (ν : Measure (ι → ℝ)) (U : Displacement ι) (i : ι) (x : ι → ℝ) :=
  ∑ j, pairOp ν i j (U j) x

def project (h : ι → ℝ) (U : Displacement ι) (j : ι) := RK h (U j)

def exactOp (ν : Measure (ι → ℝ)) (α β : ℝ) (U : Displacement ι)
    (i : ι) (x : ι → ℝ) :=
  α*bonds ν U i x + β*gradOp ν i (divergence ν U) x

def projectedOp (ν : Measure (ι → ℝ)) (h : ι → ℝ) (α β : ℝ) (U : Displacement ι)
    (i : ι) (x : ι → ℝ) :=
  α*bonds ν (project h U) i x + β*gradOp ν i (RK h (divergence ν (project h U))) x

structure Data (u : ScalarMap ι) (M B : ℝ) : Prop where
  smooth : ContDiff ℝ 4 u
  first : ∀ i, BoundedBy (PD i u) M
  second : Order2 u M
  fourth : Order4 u B

theorem Data.axis (d : Data u M B) : AxisBound u M :=
  fun i => ⟨(Interpolation.smooth d.smooth).one i,d.first i⟩

theorem Data.hessian (d : Data u M B) : HessBound u M :=
  fun i => ⟨(Interpolation.smooth d.smooth).one i,fun j => ⟨(Interpolation.smooth d.smooth).two i j,d.second i j⟩⟩

theorem Data.pair_error (d : Data u M B) (m : Mesh h Hmax) (q : Moment ν)
    (hm : 0 ≤ M) (hb : 0 ≤ B) (i j : ι) (x : ι → ℝ) :
    |pairOp ν i j (RK h u) x - pairOp ν i j u x| ≤ dim ι^3/2*(C0 ι*B*Hmax^2) := by
  have hd := dim_nonneg ι
  have hc := C0_nonneg ι
  have e := error_second m (Interpolation.smooth d.smooth) hb d.fourth
  have ce := ((d.axis.project m hm).lip (by positivity)).cont.sub d.smooth.continuous
  have a := e.pair_int q (by positivity) ce i j x
  have b := d.hessian.pair_int q hm d.smooth.continuous i j x
  have k : pairRow i j (RK h u) x = pairRow i j (RK h u-u) x + pairRow i j u x := by
    funext s
    simp only [pairRow,Pi.sub_apply,Pi.add_apply]
    ring
  have eq : pairOp ν i j (RK h u) x - pairOp ν i j u x = pairOp ν i j (RK h u-u) x := by
    unfold pairOp
    simp only [k,Pi.add_apply]
    rw [integral_add a b,add_sub_cancel_right]
  rw [eq]
  exact (e.pair_estimate q (by positivity) ce i j x).trans_eq (by ring)

omit [DecidableEq ι] in
theorem sum_abs (f : ι → ℝ) (b : ∀ i, |f i| ≤ B) :
    |∑ i, f i| ≤ dim ι * B := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (fun i _ => b i)).trans_eq ?_)
  simp [dim]

omit [DecidableEq ι] in
theorem sum_lip {W : Displacement ι} (e : ∀ j, Lip (W j) M) :
    Lip (fun y => ∑ j, W j y) (dim ι*M) := by
  intro x y
  rw [← Finset.sum_sub_distrib]
  exact (sum_abs _ (fun j => e j x y)).trans_eq (by ring)

variable {U : Displacement ι}

theorem bonds_bound (d : ∀ j, Data (U j) M B) (m : Mesh h Hmax) (q : Moment ν)
    (hm : 0 ≤ M) (hb : 0 ≤ B) (i : ι) (x : ι → ℝ) :
    |bonds ν (project h U) i x - bonds ν U i x| ≤ dim ι^4/2*(C0 ι*B*Hmax^2) := by
  rw [bonds,bonds,← Finset.sum_sub_distrib]
  exact (sum_abs _ (fun j => (d j).pair_error m q hm hb i j x)).trans_eq (by ring)

#print axioms bonds_bound

end NonLocalLib.Application.S12.Interpolation
