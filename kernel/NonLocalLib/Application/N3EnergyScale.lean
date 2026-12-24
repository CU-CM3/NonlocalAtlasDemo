module

public import NonLocalLib.Application.N3EnergyGain
public import NonLocalLib.Kernel.Isotropic
public import NonLocalLib.Kernel.BondScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · From the unit profile to the truncated row

Tao, Tian and Du (2017), (6), (24), (29). The coefficient c
is included in the normalized unit profile k. We use the same
dimension-one BondScale.scaled as in the energy formulation,
then pass from its real values to the nonnegative radial
weights used in the mixed boundary problem.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N3.Mixed
open MeasureTheory Set Filter Topology Function NonLocalLib.Kernel.HalfRow
open scoped Classical NNReal

local notation "J" => Ioo (0 : ℝ) 1

open NonLocalLib.Kernel.Isotropic NonLocalLib.Kernel.BondScale

variable {δ s : ℝ} {k : ℝ → ℝ}

def kernel (k : ℝ → ℝ) (δ s : ℝ) := (scaled 1 k δ s).toNNReal

theorem kernel_eq (p : Profile ℝ k) (hd : 0 < δ) (hs : 0 ≤ s) :
    (kernel k δ s : ℝ) = k (s/δ) / δ^3 := by
  have h := p.nonneg _ (div_nonneg hs hd.le)
  exact Real.coe_toNNReal _ (div_nonneg h (by positivity))

theorem kernel_antitone (p : Profile ℝ k) (hd : 0 < δ)
    (mono : AntitoneOn k (Ioc 0 1)) : AntitoneOn (kernel k δ) (Ioi 0) := by
  intro x hx y hy le
  change 0 < x at hx
  change 0 < y at hy
  rw [← NNReal.coe_le_coe,kernel_eq p hd hx.le,kernel_eq p hd hy.le]
  apply div_le_div_of_nonneg_right _ (by positivity)
  by_cases h : y/δ ≤ 1
  · exact mono ⟨div_pos hx hd,(div_le_div_of_nonneg_right le hd.le).trans h⟩
      ⟨div_pos hy hd,h⟩ (div_le_div_of_nonneg_right le hd.le)
  rw [p.cutoff _ (lt_of_not_ge h)]
  exact p.nonneg _ (div_nonneg hx.le hd.le)

theorem kernel_radial (p : Profile ℝ k) (hd : 0 < δ) :
    Radial (kernel k δ) δ := by
  let M := fun z : ℝ => k ‖z‖ * ‖z‖ ^ 2
  have e : moment (kernel k δ) = fun s => (1/δ) * M (s/δ) := by
    funext t
    unfold moment M
    rw [kernel_eq p hd (abs_nonneg _),Real.norm_eq_abs,abs_div,abs_of_pos hd,div_pow,sq_abs]
    field_simp
  refine ⟨?_,?_,?_,?_⟩
  · have m := p.measurable
    unfold kernel scaled
    fun_prop
  · intro t ht
    rw [← NNReal.coe_eq_zero,kernel_eq p hd (hd.trans ht).le,
      p.cutoff _ ((one_lt_div hd).mpr ht),zero_div]
  · rw [e]
    exact (p.finite.comp_div hd.ne').const_mul _
  · rw [e,integral_const_mul,Measure.integral_comp_div,abs_of_pos hd,
      smul_eq_mul,show (∫ s, M s) = Module.finrank ℝ ℝ from p.normalized,Module.finrank_self]
    simp [hd.ne']

theorem first_even (p : Profile ℝ k)
    (h : IntegrableOn (fun s => k s*s) (Icc (0:ℝ) 1)) :
    Integrable (fun s => k |s| * |s|) := by
  let G := (Icc (0:ℝ) 1).indicator (fun s => k s*s)
  have i : Integrable G := (integrable_indicator_iff measurableSet_Icc).mpr h
  have pos (x : ℝ) (hx : 0 ≤ x) : G x = k x*x := by
    by_cases he : x ≤ 1
    · simp [G,hx,he]
    simp [G,hx,he,p.cutoff _ (lt_of_not_ge he)]
  have neg (x : ℝ) (hx : x ≤ 0) : G x = 0 := by
    rcases hx.eq_or_lt with rfl | hx
    · simp [G]
    · simp [G,hx.not_ge]
  have e : (fun s => k |s| * |s|) = fun s => G s + G (-s) := by
    funext t
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht,pos _ ht,neg _ (neg_nonpos.mpr ht),add_zero]
    · rw [abs_of_nonpos ht,neg _ ht,pos _ (neg_nonneg.mpr ht),zero_add]
  rw [e]
  exact i.add i.comp_neg

theorem kernel_moment (p : Profile ℝ k) (hd : 0 < δ)
    (h : IntegrableOn (fun s => k s*s) (Icc (0:ℝ) 1)) :
    MomentOne (kernel k δ) := by
  let G := fun s => k |s| * |s|
  have e : (fun s => (kernel k δ |s| : ℝ)*|s|) = fun s => (1/δ^2)*G (s/δ) := by
    funext t
    unfold G
    rw [kernel_eq p hd (abs_nonneg _),abs_div,abs_of_pos hd]
    field_simp
  unfold MomentOne
  rw [e]
  exact ((first_even p h).comp_div hd.ne').const_mul _

#print axioms kernel_radial
#print axioms kernel_moment

end NonLocalLib.Application.N3.Mixed
