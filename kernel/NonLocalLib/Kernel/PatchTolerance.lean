module
public import NonLocalLib.Kernel.ChartMass
public import NonLocalLib.Kernel.LineCount
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite distortion bounds for actual intersection counts
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {e : E}
open Module
variable {k : ℕ}
variable {n : E} {J T : Set E} {N : E → E} {A : ℝ}

/-- On this patch all normals make comparable angles with the projection direction. -/
def patch (T : Set E) (N : E → E) (e : E) (A : ℝ) : Prop :=
  ∃ n, ‖n‖ = 1 ∧ ⟪n,e⟫ ≠ 0 ∧ narrow T n e A ∧
    ∀ x ∈ T, |⟪N x,e⟫| ≤ A*|⟪n,e⟫| ∧ |⟪n,e⟫| ≤ A*|⟪N x,e⟫|

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem patch_mono (hp : patch J N e A) (h : T ⊆ J) : patch T N e A := by
  obtain ⟨n,hn,ht,hp,hc⟩ := hp
  exact ⟨n,hn,ht,fun x hx y hy => hp x (h hx) y (h hy),fun x hx => hc x (h hx)⟩

theorem patch_bounds (hd : finrank ℝ E = k+1) (he : ‖e‖ = 1) (hA : 1 < A)
    (hm : MeasurableSet T) (hp : patch T N e A) :
    Measurable (encounters e T) ∧
      total e T ≤ ENNReal.ofReal A ^ (k+1) * weighted k e N T ∧
      weighted k e N T ≤ ENNReal.ofReal A ^ (k+1) * total e T := by
  obtain ⟨n,hn,ht,hp,hc⟩ := hp
  obtain ⟨hb,hw⟩ := patch_count he hm (shadow_inj he ht hA hp)
  obtain ⟨hu,hl⟩ := comparison_area hd hn he ht hA hp
  obtain ⟨wu,wl⟩ := comparison_weight k hm hA hc
  rw [hw]
  refine ⟨hb,?_,?_⟩
  · rw [pow_succ,mul_assoc]
    exact hu.trans (mul_le_mul_right wl _)
  rw [pow_succ',mul_assoc]
  exact wu.trans (mul_le_mul_right hl _)

theorem union_bounds (hd : finrank ℝ E = k+1) (he : ‖e‖ = 1) (hA : 1 < A)
    {C : ℕ → Set E} (hm : ∀ i, MeasurableSet (C i))
    (hp : Pairwise (Function.onFun Disjoint C)) (hb : ∀ i, patch (C i) N e A) :
    Measurable (encounters e (⋃ i, C i)) ∧
    total e (⋃ i, C i) ≤ ENNReal.ofReal A ^ (k+1) * weighted k e N (⋃ i, C i) ∧
    weighted k e N (⋃ i, C i) ≤ ENNReal.ofReal A ^ (k+1) * total e (⋃ i, C i) := by
  have b i := patch_bounds hd he hA (hm i) (hb i)
  obtain ⟨hc,ht⟩ := total_union he hm hp (fun i => (b i).1)
  rw [ht,weighted,lintegral_iUnion hm hp,← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_left]
  exact ⟨hc,tsum_le_tsum fun i => (b i).2.1,tsum_le_tsum fun i => (b i).2.2⟩

theorem remove_tolerance (d : ℕ) {v w : ℝ≥0∞}
    (h : ∀ A : ℝ, 1 < A → v ≤ (ENNReal.ofReal A)^d * w) : v ≤ w := by
  have ha : Tendsto (fun A : ℝ => (ENNReal.ofReal A)^d) (𝓝[>] 1) (𝓝 1) := by
    have b : Tendsto (fun A : ℝ => ENNReal.ofReal (A^d)) (𝓝[>] 1) (𝓝 1) := by
      simpa [Function.comp_def] using ((ENNReal.continuous_ofReal.comp (show Continuous (fun t : ℝ => t^d) from continuous_id.pow d)).continuousWithinAt
        (s:=Ioi (1:ℝ)) (x:=1)).tendsto
    exact b.congr' (eventually_mem_nhdsWithin.mono fun A hA =>
      ENNReal.ofReal_pow (zero_le_one.trans (le_of_lt (show 1 < A from hA))) d)
  have hl := ENNReal.Tendsto.mul_const (b:=w) ha (Or.inl one_ne_zero)
  rw [one_mul] at hl
  exact ge_of_tendsto hl (eventually_mem_nhdsWithin.mono h)

#print axioms patch_mono
#print axioms patch_bounds
#print axioms union_bounds
#print axioms remove_tolerance

end NonLocalLib.Kernel.Slicing
