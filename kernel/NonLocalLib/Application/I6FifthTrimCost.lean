module

public import NonLocalLib.Application.I6FifthFacets
public import NonLocalLib.Application.I6FifthResidual
public import NonLocalLib.Application.I6FifthBand
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform test cutoffs for finite Lipschitz graph covers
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
namespace Facets
variable {α : Type*} [Fintype α] (V : Facets T α)

variable {δ K : ℝ}

def distance (x : Plane d) := residual T x / V.width

def speed : ℝ≥0 := ⟨V.width⁻¹,inv_nonneg.mpr V.width_pos.le⟩

theorem distance_lip : LipschitzWith V.speed V.distance := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  change dist (residual T x / V.width) (residual T y / V.width) ≤ V.width⁻¹ * dist x y
  rw [Real.dist_eq,← sub_div,abs_div,abs_of_pos V.width_pos,← Real.dist_eq,
    inv_mul_eq_div]
  apply div_le_div_of_nonneg_right _ V.width_pos.le
  simpa using (residual_lip T).dist_le_mul x y

structure Trim (V : Facets T α) (K δ : ℝ) where
  p : Field d
  inner : tsupport p.u ⊆ interior (body T)
  size : ∀ x, |p.u x| ≤ 1
  cost : ∀ x, mask p δ x ≤ K
  support : ∀ x ∈ body T, mask p δ x ≠ 0 → x ∈ ⋃ i, (V.S i).tube δ

theorem supported (f : Field d) (hδ : 0 < δ)
    (hf : ∀ x, dist (f.u x) (V.distance x) ≤ δ/16) :
    tsupport (cutoff (8/δ) f).u ⊆ interior (body T) := by
  refine (closure_minimal (t := {x | 0 ≤ rampArg (8/δ) f x}) ?_
    (isClosed_le continuous_const (ramp_cont _ _))).trans ?_
  · intro x hx
    exact le_of_not_gt fun h => hx (cutoff_zero h).1
  intro x hx
  by_contra hn
  change 0 ≤ 8/δ * f.u x - 1 at hx
  rw [div_mul_eq_mul_div,sub_nonneg,le_div_iff₀ hδ] at hx
  have ha := hf x
  rw [distance,residual,infDist_zero_of_mem (mem_compl hn),zero_div,
    Real.dist_eq,abs_le] at ha
  linarith only [hδ,hx,ha.2]

theorem covered [NeZero d] (f : Field d) (hδ : δ ∈ Ioc (0:ℝ) 1)
    (hf : ∀ x, dist (f.u x) (V.distance x) ≤ δ/16) {x : Plane d} (hx : x ∈ body T)
    (hne : mask (cutoff (8/δ) f) δ x ≠ 0) : x ∈ ⋃ i, (V.S i).tube δ := by
  have hnear : residual T x < δ*V.width := by
    rw [← div_lt_iff₀ V.width_pos]
    change V.distance x < δ
    by_contra! hn
    have ha := hf x
    rw [Real.dist_eq,abs_le] at ha
    have ht : 1 < rampArg (8/δ) f x := by
      rw [rampArg,div_mul_eq_mul_div,lt_sub_iff_add_lt,lt_div_iff₀ hδ.1]
      linarith only [hδ.1,hn,ha.1]
    exact hne (by simp [mask,cutoff,(cutoff_one ht).1,(cutoff_one ht).2])
  obtain ⟨y,hy,hxy⟩ := near_edge hx (mul_pos hδ.1 V.width_pos) hnear
  exact V.captures hδ hx hy hxy

theorem trims [NeZero d] : ∃ K ≥ (0:ℝ), ∀ δ ∈ Ioc (0:ℝ) 1, Nonempty (Trim V K δ) := by
  obtain ⟨M,_,hM⟩ := Hub.first_bound
  refine ⟨1+(8*M*V.speed)^2,by positivity,fun δ hδ => ?_⟩
  obtain ⟨f,hf,hd⟩ := approximate_lip V.distance_lip (div_pos hδ.1 (by norm_num : 0 < (16:ℝ)))
  refine ⟨cutoff (8/δ) f,V.supported f hδ.1 hf,fun x => ?_,Hub.mask_bound f hδ.1 hd hM,
    fun _ hx => V.covered f hδ hf hx⟩
  change |χ (rampArg (8/δ) f x)| ≤ 1
  rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

#print axioms trims

end Facets

end NonLocalLib.Application.I6.Graded.Fifth
