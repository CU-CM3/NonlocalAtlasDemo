module

public import NonLocalLib.Application.N3EnergyGain
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · Affine response to the Neumann load

Tao, Tian and Du (2017), pp. 291–292. In (30) the extra
load (31) is the action of the truncated operator on the affine
function with left derivative a. This calculation uses (29)
and the ordinary Lebesgue integral, including the missing
interval on the left. Neither equation is imposed at x = 0.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N3.Mixed
open MeasureTheory Set Filter Topology Function NonLocalLib.Kernel.HalfRow
open scoped Classical NNReal

local notation "J" => Ioo (0 : ℝ) 1

variable {δ a x : ℝ} {v f : ℝ → ℝ} {k : ℝ → ℝ≥0}

def flux (δ : ℝ) (k : ℝ → ℝ≥0) (a x : ℝ) :=
  2*a * ∫ y in Icc (-δ) 0, (k |y-x| : ℝ)*(y-x)

def removeSlope (a : ℝ) (u : ℝ → ℝ) := fun y => u y - a*y

/-- The pointwise problem (30) with right-hand side (31).
The integral in the added term is proved finite below. -/
structure FluxEquation (δ : ℝ) (k : ℝ → ℝ≥0) (a : ℝ) (v f : ℝ → ℝ) : Prop where
  finite : ∀ x ∈ J, Integrable (spatial δ k v x)
  correction : ∀ x ∈ J, Integrable (reflected δ k f x)
  equation : ∀ x ∈ J, action δ k v x = (f x - ∫ y, reflected δ k f x y) + flux δ k a x

theorem affine_response (p : Radial k δ) (hi : MomentOne k)
    (hd : 0 < δ) (hx : x ∈ J) (a : ℝ) :
    IntegrableOn (fun y => (k |y-x| : ℝ)*(y-x)) (Icc (-δ) 0) ∧
    Integrable (spatial δ k (fun t => a*t) x) ∧
    action δ k (fun t => a*t) x = flux δ k a x := by
  let G := fun y => (k |y-x| : ℝ)*(y-x)
  have h1 : Integrable (fun s : ℝ => (k |s| : ℝ)*|s|) := hi
  have hk := p.measurable
  have mg : Measurable G := by unfold G; fun_prop
  have j : Integrable G := by
    refine (h1.comp_sub_right x).mono' mg.aestronglyMeasurable ?_
    filter_upwards with y
    change ‖(k |y-x| : ℝ)*(y-x)‖ ≤ (k |y-x| : ℝ)*|y-x|
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (k |y-x| : ℝ))]
  have total : (∫ y, G y) = 0 := by
    have e : (fun s => G (x+s)+G (x-s)) = fun _ => (0:ℝ) := by
      funext s
      simp [G]
    rw [← halves j x,e,integral_zero]
  have support (y : ℝ) (hy : y ∉ Icc (-δ) (1+δ)) : G y = 0 := by
    have lt : δ < |y-x| := by
      refine lt_of_not_ge fun h => hy ⟨?_,?_⟩
      · linarith [(abs_le.mp h).1,hx.1]
      · linarith [(abs_le.mp h).2,hx.2]
    unfold G
    rw [p.supported _ lt]
    simp
  have dis : Disjoint (Icc (-δ) 0) (Ioc 0 (1+δ)) :=
    disjoint_left.mpr fun _ h h' => h'.1.not_ge h.2
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero support,
    ← Icc_union_Ioc_eq_Icc (neg_nonpos.mpr hd.le) (by positivity : 0 ≤ 1+δ),
    setIntegral_union dis measurableSet_Ioc j.integrableOn j.integrableOn,
    ← integral_Icc_eq_integral_Ioc] at total
  have e : spatial δ k (fun t => a*t) x =
      (Icc 0 (1+δ)).indicator (fun y => (-2*a)*G y) := by
    funext y
    simp only [spatial,indicator,G]
    split <;> ring
  unfold action
  rw [e,integral_indicator measurableSet_Icc,integral_const_mul]
  refine ⟨j.integrableOn,(j.const_mul _).indicator measurableSet_Icc,?_⟩
  change -2*a * (∫ y in Icc 0 (1+δ), G y) = 2*a * ∫ y in Icc (-δ) 0, G y
  linarith only [congrArg (fun z : ℝ => a*z) total]

theorem FluxEquation.shift (eq : FluxEquation δ k a v f)
    (p : Radial k δ) (hi : MomentOne k) (hd : 0 < δ) :
    MixedEquation δ k (removeSlope a v) f J := by
  have row (x : ℝ) (hx : x ∈ J) :
      Integrable (spatial δ k (removeSlope a v) x) ∧
      action δ k (removeSlope a v) x = f x - ∫ y, reflected δ k f x y := by
    obtain ⟨_,i,h⟩ := affine_response p hi hd hx a
    have b := combine_row 1 (-1) (eq.finite x hx) i
    simp only [one_mul,neg_one_mul,← sub_eq_add_neg,eq.equation x hx,h,add_sub_cancel_right] at b
    exact b
  exact ⟨fun x hx => (row x hx).1,eq.correction,fun x hx => (row x hx).2⟩

#print axioms affine_response
#print axioms FluxEquation.shift

end NonLocalLib.Application.N3.Mixed
