module

public import NonLocalLib.Application.N3EnergyFlux
public import NonLocalLib.Application.N3EnergyConvergence
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · Nonzero prescribed derivative at the left end

Tao, Tian and Du (2017), pp. 291–292, Theorem 3.11.
The problems compared are (28) and (30), with (29) supplying
integrability and (31) specifying the load. The local second
derivative and the corrected source are unchanged after the
same affine function is subtracted from both solutions.
The shifted solutions still agree on the constraint layer.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N3.Mixed
open MeasureTheory Set Filter Topology Function NonLocalLib.Kernel.HalfRow
open scoped Classical NNReal

local notation "J" => Ioo (0 : ℝ) 1

variable {δ A a : ℝ} {v u du f g : ℝ → ℝ} {k : ℝ → ℝ≥0}

/-- Local equation (28) with explicit smooth extension bounds.
The right boundary and the zero extension are imposed separately. -/
structure FluxData (A a : ℝ) (u du f g : ℝ → ℝ) : Prop where
  first : ∀ x ∈ Icc (0:ℝ) 2, HasDerivAt u (du x) x
  second : ∀ x ∈ Icc (0:ℝ) 2, HasDerivAt du (-f x) x
  load : ∀ x ∈ Icc (0:ℝ) 2, HasDerivAt f (g x) x
  left : du 0 = a
  bounded : ∀ x ∈ Icc (0:ℝ) 2, |g x| ≤ A
  modulus : ∀ x ∈ Icc (0:ℝ) 2, ∀ y ∈ Icc (0:ℝ) 2, |g x-g y| ≤ A*|x-y|

theorem FluxData.shift (r : FluxData A a u du f g) :
    ClassicalData A (removeSlope a u) (fun x => du x-a) f g := by
  refine ⟨fun x hx => ?_,fun x hx => (r.second x hx).sub_const a,r.load,
    sub_eq_zero.mpr r.left,r.bounded,r.modulus⟩
  have d := (r.first x hx).sub ((hasDerivAt_id' x).const_mul a)
  rw [mul_one] at d
  exact d

/-- Second-order estimate in the physical supremum norm.
It holds for any nonincreasing normalized kernel with finite first
moment and support inside the horizon, for every 0 < δ ≤ 1.
No continuity across the right edge is required. -/
theorem flux_convergence (hA : 0 ≤ A) (r : FluxData A a u du f g)
    (zero : ∀ y ∈ Icc (1:ℝ) 2, u y = 0)
    (hd : δ ∈ Ioc (0:ℝ) 1) (p : Radial k δ)
    (mono : AntitoneOn k (Ioi 0)) (hi : MomentOne k)
    (eq : FluxEquation δ k a v f) (cont : ContinuousOn v J)
    (bdd : ∃ B : ℝ, ∀ x ∈ J, |v x| ≤ B) (collar : ∀ y ∈ Icc 1 (1+δ), v y = 0) :
    sSup ((fun x => |v x-u x|) '' J) ≤ 8*(12*A+1)*δ^2 := by
  have cu : ContinuousOn u (Icc 0 2) :=
    fun t ht => (r.first t ht).continuousAt.continuousWithinAt
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn cu
  obtain ⟨D,hD⟩ := bdd
  have diff : (fun x => removeSlope a v x - removeSlope a u x) = fun x => v x-u x := by
    funext x
    simp [removeSlope]
  have cmp := mixed_first p mono hi hd hA r.shift (eq.shift p hi hd.1)
  have same (y : ℝ) (hy : y ∈ Icc 1 (1+δ)) : removeSlope a v y = removeSlope a u y := by
    simp [removeSlope,collar y hy,zero y ⟨hy.1,by linarith [hy.2,hd.2]⟩]
  have bounds : ∃ M : ℝ, ∀ x ∈ J, |v x-u x| ≤ M := by
    refine ⟨D+B,fun x hx => (abs_sub _ _).trans (add_le_add (hD x hx) ?_)⟩
    simpa only [Real.norm_eq_abs] using hB x (interior_sub hx)
  have h := cmp (by rw [diff];exact cont.sub (cu.mono interior_sub))
    (by simpa only [removeSlope,sub_sub_sub_cancel_right] using bounds) same
  apply csSup_le ((nonempty_Ioo.mpr zero_lt_one).image _)
  rintro _ ⟨x,hx,rfl⟩
  simpa only [removeSlope,sub_sub_sub_cancel_right] using h x hx

#print axioms flux_convergence

end NonLocalLib.Application.N3.Mixed
