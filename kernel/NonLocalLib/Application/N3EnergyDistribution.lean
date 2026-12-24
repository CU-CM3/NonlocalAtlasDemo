module

public import NonLocalLib.Application.N3EnergyCompact
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · Distributional and primitive derivatives on Ω

Tao, Tian and Du (2017), (17)–(18). Here the weak derivative
is tested against every smooth compactly supported function
in Ω. No traces on the two endpoints are imposed in the
definition of H¹. We identify this space in both directions
with the representative convention of the Neumann solver.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N3.Energy
open MeasureTheory Set Filter Topology Function NonLocalLib.Kernel
open NonLocalLib.Kernel.BondScale NonLocalLib.Kernel.Neumann NonLocalLib.Kernel.Isotropic
open scoped Classical ContDiff RealInnerProductSpace

local notation "J" => Ioo (0 : ℝ) 1
local notation "μ" => volume.restrict J
local notation "X" => Lp ℝ 2 (volume : Measure ℝ)
local notation "Y" => Lp ℝ 2 μ

variable {u d q : ℝ → ℝ}

/-- An L² function and its L² distributional derivative in Ω. -/
def Gradient (u d : ℝ → ℝ) : Prop :=
  MemLp d 2 μ ∧ ∀ q, Probe q →
    (∫ x in J, d x * q x) = -(∫ x in J, u x * deriv q x)

theorem gradient_of_primitive (h : Sobolev u d) : Gradient u d := by
  refine ⟨h.derivative,fun q hq => ?_⟩
  have dc := (contDiff_infty_iff_deriv.mp hq.smooth).2.continuous
  have hd := (contDiff_infty_iff_deriv.mp hq.smooth).1
  have calc' (b : ℝ) : (∫ x in (0 : ℝ)..b, deriv q x) = q b := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => (hd x).hasDerivAt) (dc.intervalIntegrable 0 b),
      hq.zero (by simp : (0:ℝ) ∉ J),sub_zero]
  have total : (∫ x in J, deriv q x) = 0 := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one,calc',hq.zero (by simp : (1:ℝ) ∉ J)]
  have ibp := integral_against (continuous_sq dc) total h
  have e : (∫ x in J, flux (deriv q) x * d x) = -(∫ x in J, d x*q x) := by
    rw [← integral_neg]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    change -primitive (deriv q) x * d x = -(d x * q x)
    rw [primitive_eq _ hx,calc',neg_mul,mul_comm]
  simp_rw [mul_comm (u _) _]
  rw [ibp,e,neg_neg]

theorem primitive_congr {g : ℝ → ℝ} (h : g =ᵐ[μ] d) (x : ℝ) :
    primitive g x = primitive d x :=
  integral_congr_ae (h.filter_mono (ae_mono Measure.restrict_le_self))

theorem Gradient.sobolev (h : Gradient u d) (i : MemLp u 2 μ) :
    Sobolev u d := by
  let U := extend (i.toLp u)
  let D := extend (h.1.toLp d)
  have hu : ⇑U =ᵐ[μ] u := (extend_on _).trans i.coeFn_toLp
  have hd : ⇑D =ᵐ[μ] d := (extend_on _).trans h.1.coeFn_toLp
  have pair (v : Y) (f g : ℝ → ℝ) (e : ⇑(extend v) =ᵐ[μ] f) :
      (∫ x, extend v x * g x) = ∫ x in J, f x * g x := by
    calc
      _ = ∫ x, cut v x * g x := integral_congr_ae ((extend_ae _).mul (EventuallyEq.rfl))
      _ = ∫ x in J, cut v x * g x := (setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx => by rw [cut_zero v x hx,zero_mul])).symm
      _ = _ := integral_congr_ae (((cut_ae v).trans ((extend_on v).symm.trans e)).mul
        (EventuallyEq.rfl))
  have weak : WeakDerivative U D := by
    intro q hq hc hs
    change (∫ x, D x * q x) = -(∫ x, U x * deriv q x)
    exact (pair _ _ q hd).trans ((h.2 q ⟨hq,hc,hs⟩).trans
      (congrArg Neg.neg (pair _ _ (deriv q) hu).symm))
  obtain ⟨c,hc⟩ := weak.sobolev.representative
  refine ⟨h.1,c,?_⟩
  filter_upwards [hc,hu] with x hx hux
  exact hux.symm.trans (hx.trans (congrArg (c + ·) (primitive_congr hd x)))

theorem gradient_iff (i : MemLp u 2 μ) : Gradient u d ↔ Sobolev u d :=
  ⟨fun h => h.sobolev i,gradient_of_primitive⟩

#print axioms gradient_iff

end NonLocalLib.Application.N3.Energy
