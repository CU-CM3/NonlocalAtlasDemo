module

public import NonLocalLib.Application.F5PlaneOperator
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concentrating penalized maxima on a compact set
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.Planar
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical


theorem penalized {Y : Type*} [TopologicalSpace Y] [FirstCountableTopology Y]
    {K : Set Y} {x : Y} {u v : Y → ℝ}
    (hc : IsCompact K) (hx : x ∈ K) (hu : Continuous u) (hv : Continuous v)
    (hz : v x = 0) (hp : ∀ y, 0 ≤ v y)
    (unique : ∀ y ∈ K, v y = 0 → u x ≤ u y → y = x) :
    ∃ z : ℕ → Y, Tendsto z atTop (𝓝 x) ∧
      ∀ i, z i ∈ K ∧ ∃ k : ℝ, 0 < k ∧
        ∀ y ∈ K, u y - k*v y ≤ u (z i) - k*v (z i) := by
  have hm (i : ℕ) : ∃ a ∈ K, ∀ y ∈ K,
      u y - (i+1:ℝ)*v y ≤ u a - (i+1:ℝ)*v a := by
    obtain ⟨a,ha,hm⟩ := hc.exists_isMaxOn ⟨x,hx⟩
      (show Continuous (fun y => u y - (i+1:ℝ)*v y) by fun_prop).continuousOn
    exact ⟨a,ha,fun _ hy => hm hy⟩
  choose w hw maxw using hm
  obtain ⟨y,hy,φ,hφ,hwy⟩ := hc.tendsto_subseq hw
  obtain ⟨L,hL⟩ := hc.exists_bound_of_continuousOn hu.continuousOn
  have hlo (i : ℕ) : u x ≤ u (w i) - (i+1:ℝ)*v (w i) := by
    simpa [hz] using maxw i x hx
  have huu : u x ≤ u y := by
    apply ge_of_tendsto (hu.continuousAt.tendsto.comp hwy)
    filter_upwards with i
    exact (hlo (φ i)).trans (sub_le_self _ (mul_nonneg (by positivity) (hp _)))
  have hvv : v y ≤ 0 := by
    have h0 : Tendsto (fun i : ℕ => (L-u x)*(1/((φ i : ℝ)+1))) atTop (𝓝 0) := by
      simpa [Function.comp_def] using
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).comp
          hφ.tendsto_atTop).const_mul (L-u x)
    apply le_of_tendsto_of_tendsto (hv.continuousAt.tendsto.comp hwy) h0
    filter_upwards with i
    simp only [Function.comp_apply,← mul_div_assoc,mul_one]
    apply (le_div_iff₀ (by positivity)).mpr
    have h := hL _ (hw (φ i))
    rw [Real.norm_eq_abs] at h
    linarith [hlo (φ i),le_abs_self (u (w (φ i)))]
  rw [unique y hy (le_antisymm hvv (hp y)) huu] at hwy
  exact ⟨w ∘ φ,hwy,fun i => ⟨hw _,(φ i : ℝ)+1,by positivity,maxw _⟩⟩

end NonLocalLib.Application.F5.Planar
