module

public import NonLocalLib.Application.S12InterpolationRates
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S12 · Localization of a smooth reference displacement

Only the field on a fixed open neighbourhood of Ω needs
to be C⁴. A smooth cutoff gives a global reference with
bounds on the second and fourth partials. These bounds
depend on the chosen reference and the cutoff, with no
dependence on any particular mesh or horizon.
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

variable {δ R H₀ K E : ℝ} {Ω : Set (ι → ℝ)}
variable {U V W F : Displacement ι}

variable {S : Finset (ι → ℤ)} {δ₀ : ℝ}

open Metric

variable {ε r : ℝ}

omit [DecidableEq ι] in
theorem smooth_cutoff (bounded : ∀ x ∈ Ω, ‖x‖ ≤ R)
    (hr : 0 < r) (lt : r < ε)
    (d : ∀ i, ContDiffOn ℝ 4 (U i) (thickening ε Ω)) :
    ∃ W : Displacement ι, (∀ i, EqOn (W i) (U i) (thickening r Ω)) ∧
      (∀ i, ContDiff ℝ 4 (W i)) ∧ ∀ i, Outside (R+ε) (W i) := by
  let s := (r+ε)/2
  have a : r < s := by unfold s;linarith
  have b : s < ε := by unfold s;linarith
  have p := hr.trans a
  have t := p.trans b
  obtain ⟨f,hf,_,supp,ones⟩ := exists_contDiff_support_eq_eq_one_iff (n := 4)
    isOpen_thickening isClosed_cthickening (cthickening_subset_thickening' p a Ω)
  let W : Displacement ι := fun i x => f x * U i x
  have zv (i : ι) (x : ι → ℝ) (hx : x ∉ thickening s Ω) : W i x = 0 := by
    rw [← supp,notMem_support] at hx
    simp only [W,hx,zero_mul]
  refine ⟨W,?_,?_,?_⟩
  · intro i x hx
    exact (congrArg (· * U i x) ((ones x).mp ((thickening_subset_cthickening r Ω) hx))).trans
      (one_mul _)
  · intro i
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ cthickening s Ω
    · have e := cthickening_subset_thickening' t b Ω hx
      exact hf.contDiffAt.mul ((d i).contDiffAt (isOpen_thickening.mem_nhds e))
    have h : W i =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
      filter_upwards [isClosed_cthickening.isOpen_compl.mem_nhds hx] with y hy
      exact zv _ _ (fun e => hy ((thickening_subset_cthickening s Ω) e))
    exact contDiffAt_const.congr_of_eventuallyEq h
  intro i x hx
  apply zv
  intro e
  obtain ⟨y,hy,rxy⟩ := mem_thickening_iff.mp e
  have w := dist_triangle x y 0
  rw [dist_zero_right,dist_zero_right] at w
  linarith only [hx,rxy,w,bounded y hy,b]

theorem partial_four_continuous (c : ContDiff ℝ 4 u) (i j k l : ι) :
    Continuous (PD l (PD k (PD j (PD i u)))) := by
  have a := regular_step (r := 3) c (by norm_num) (by norm_num) i
  have b := regular_step (r := 2) a.2 (by norm_num) (by norm_num) j
  have d := regular_step (r := 1) b.2 (by norm_num) (by norm_num) k
  exact (regular_step (r := 0) d.2 (by norm_num) (by simp) l).2.continuous

theorem cutoff_bounds (d : ∀ i, ContDiff ℝ 4 (W i)) (z : ∀ i, Outside R (W i))
    (hr : 0 ≤ R) :
    ∃ B M : ℝ, 0 ≤ B ∧ 0 ≤ M ∧ (∀ i, Order4 (W i) B) ∧ (∀ i, Order2 (W i) M) := by
  let P (p : ι × ι × ι × ι × ι) : ScalarMap ι :=
    PD p.2.2.2.2 (PD p.2.2.2.1 (PD p.2.2.1 (PD p.2.1 (W p.1))))
  have e (p : ι × ι × ι × ι × ι) : ∃ b, ∀ x, |P p x| ≤ b := by
    have c : Continuous (P p) := partial_four_continuous (d _) _ _ _ _
    obtain ⟨b,hb⟩ := (isCompact_closedBall (0 : ι → ℝ) R).exists_bound_of_continuousOn
      c.continuousOn
    refine ⟨|b|,?_⟩
    intro x
    by_cases hx : R < ‖x‖
    · have y : Outside R (P p) := ((((z _).partial _).partial _).partial _).partial _
      rw [y x hx,abs_zero]
      positivity
    have a := hb x (by rw [mem_closedBall,dist_zero_right];exact le_of_not_gt hx)
    rw [Real.norm_eq_abs] at a
    exact a.trans (le_abs_self _)
  choose b a using e
  let B := ∑ p, |b p|
  have hb : 0 ≤ B := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have j (i : ι) : Jet (W i) B := by
    refine ⟨d i,?_⟩
    intro k l m n x
    let p := (i,k,l,m,n)
    exact (a p x).trans ((le_abs_self _).trans (Finset.single_le_sum
      (f := fun t => |b t|) (fun _ _ => abs_nonneg _) (Finset.mem_univ p)))
  exact ⟨B,B*(2*R+1)^2,hb,by positivity,fun i => (j i).fourth,
    fun i => (j i).compact_second hb (z i) hr⟩

#print axioms smooth_cutoff
#print axioms cutoff_bounds

end NonLocalLib.Application.S12.Interpolation
