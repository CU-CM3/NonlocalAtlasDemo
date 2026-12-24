module

public import NonLocalLib.Application.N3EnergyNull
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · A weak solution with pointwise mixed rows

Tao, Tian and Du (2017), pp. 289–292. A representative
satisfying each interior row obeys the actual supremum
estimate without any assumption of continuity or boundedness.
The weak identity supplies the almost-everywhere comparison.
At any exceptional point where the comparison could fail,
the interior row and the strict displacement gap contradict it.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N3.Mixed
open MeasureTheory Set Filter Topology Function NonLocalLib.Kernel.HalfRow
open scoped Classical NNReal

local notation "J" => Ioo (0 : ℝ) 1

open NonLocalLib.Kernel.BondScale NonLocalLib.Kernel.Isotropic
open NonLocalLib.Kernel
open Module

local notation "μ" => volume.restrict J
local notation "L" => Ico (0 : ℝ) 1

variable {δ x a A σ : ℝ} {k v u du f g F : ℝ → ℝ}

/-- Each interior positive-displacement row, after summing
its two orientations. Ordinary Lebesgue rows imply this. -/
def PairedRows (δ : ℝ) (k v F : ℝ → ℝ) : Prop :=
  ∀ x ∈ J, Integrable (HalfRow.jump v x) (increments (kernel k δ)) ∧
    (∫ s, HalfRow.jump v x s ∂increments (kernel k δ)) = F x

theorem ordinary_rows (p : Profile ℝ k) (hd : 0 < δ)
    (i : FiniteRows δ (kernel k δ) v) (e : ∀ x ∈ J, action δ (kernel k δ) v x = F x) :
    PairedRows δ k v F := by
  intro y hy
  obtain ⟨j,b⟩ := spatial_jump (kernel_radial p hd) hy (i y hy)
  exact ⟨j,b.trans (e y hy)⟩

theorem pointwise_side (p : Profile ℝ k) (hd : δ ∈ Ioc (0:ℝ) 1)
    (first : a = 0 ∨ MomentOne (kernel k δ)) (hA : 0 ≤ A)
    (r : FluxData A a u du f g) (hu : ∀ x ∈ Icc (1:ℝ) 2, u x = 0)
    (sol : WeakEquation δ k v (load δ (kernel k δ) a f))
    (rows : PairedRows δ k v (load δ (kernel k δ) a f))
    (hσ : |σ| = 1) (hx : x ∈ J) :
    σ*(v x-u x) ≤ 8*amplitude A δ := by
  have q := kernel_radial p hd.1
  have hK : 0 ≤ amplitude A δ := by unfold amplitude;positivity
  let z := comparison σ (amplitude A δ) u
  let w (y : ℝ) := σ*v y + z y
  have h := excess_nonpos p hd first hA r hu sol hσ
  by_contra! bad
  have pos : 0 < w x := by
    unfold w z comparison
    linarith only [bad,mul_nonneg hK (barrier_positive hx.1.le)]
  have sign := jump_sign_ae (w := w) q hx h pos
  have cont : ContinuousOn f (body δ) :=
    fun y hy => (r.load y (body_subset hd.2 hy)).continuousAt.continuousWithinAt
  have m : Measurable (restrictBody δ f) :=
    cont.measurable_piecewise continuous_zero.continuousOn (body_meas δ)
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn cont
  have bound (y : ℝ) : |restrictBody δ f y| ≤ max B 0 := by
    by_cases hy : y ∈ body δ
    · rw [restrict_val _ hy,← Real.norm_eq_abs]
      exact (hB y hy).trans (le_max_left _ _)
    rw [restrictBody,indicator_of_notMem hy,abs_zero]
    exact le_max_right _ _
  obtain ⟨i,b⟩ := load_integral q hd.1 hx first m bound
  obtain ⟨j,e⟩ := rows x hx
  let R := increments (kernel k δ)
  have le : (∫ s, σ*forcing a (restrictBody δ f) x s + δ^2*s^2 ∂R) ≤
      ∫ s, σ*HalfRow.jump v x s ∂R := by
    apply integral_mono_ae ((i.const_mul σ).add (q.horizon.finite.const_mul _)) (j.const_mul σ)
    filter_upwards [sign,q.horizon.range] with s hs hr
    have d : HalfRow.jump w x s = σ*HalfRow.jump v x s + HalfRow.jump z x s := by
      unfold w HalfRow.jump
      split <;> ring
    rw [d] at hs
    change σ*forcing a (restrictBody δ f) x s + δ^2*s^2 ≤ σ*HalfRow.jump v x s
    unfold z at hs
    linarith only [hs,comparison_gap hd hA r hσ hx hr]
  unfold R at le
  rw [integral_add (i.const_mul σ) (q.horizon.finite.const_mul _),integral_const_mul,
    integral_const_mul,integral_const_mul,q.horizon.unit,e,b,
    load_restrict δ _ f a (left_subset hd.1 (Ioo_subset_Ico_self hx))] at le
  linarith only [le,sq_pos_of_pos hd.1]

theorem pointwise_sup (p : Profile ℝ k) (hd : δ ∈ Ioc (0:ℝ) 1)
    (first : a = 0 ∨ MomentOne (kernel k δ)) (hA : 0 ≤ A)
    (r : FluxData A a u du f g) (hu : ∀ x ∈ Icc (1:ℝ) 2, u x = 0)
    (sol : WeakEquation δ k v (load δ (kernel k δ) a f))
    (rows : PairedRows δ k v (load δ (kernel k δ) a f)) :
    sSup ((fun x => |v x-u x|) '' J) ≤ 8*(12*A+1)*δ^2 := by
  apply csSup_le ((nonempty_Ioo.mpr zero_lt_one).image _)
  rintro _ ⟨x,hx,rfl⟩
  have b := pointwise_side p hd first hA r hu sol rows (σ := 1) (by norm_num) hx
  have c := pointwise_side p hd first hA r hu sol rows (σ := -1) (by norm_num) hx
  change |v x-u x| ≤ _
  unfold amplitude at b c
  rw [abs_le]
  constructor <;> linarith only [b,c]

#print axioms pointwise_sup

end NonLocalLib.Application.N3.Mixed
