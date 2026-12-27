module

public import NonLocalLib.Application.E6ChamberFiniteGraph
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Control a monotone defect despite changing multipliers
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder.Trajectories
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {e : HilbertBasis ℕ ℝ H} {a b : ℕ → ℝ} {x y u v : H}

theorem Graph.estimate {X Y W : H} {B C δ : ℝ} (hg : Graph e a X Y)
    (ha : ∀ k, 0 ≤ a k) (h : Graph e a u v)
    (hB : ‖X-x‖ ≤ B) (hC : ‖Y-y‖ ≤ C)
    (hu : dist u x < δ) (hv : dist v y < δ) (hw : dist W y < δ) (hd : δ ≤ 1) :
    ⟪X-x,Y-W⟫ ≤ δ * (C+1+2*B) := by
  have hδ := dist_nonneg.trans hu.le
  have h₁ := hg.dissipative h ha
  have h₂ : ⟪u-x,Y-v⟫ ≤ δ * (C+1) := by
    apply (real_inner_le_norm _ _).trans
    rw [← dist_eq_norm,← dist_eq_norm]
    rw [← dist_eq_norm] at hC
    exact mul_le_mul hu.le ((dist_triangle _ y _).trans (add_le_add hC
      (by rw [dist_comm]; exact hv.le.trans hd))) dist_nonneg hδ
  have h₃ : ⟪X-x,v-W⟫ ≤ B * (δ+δ) := by
    apply (real_inner_le_norm _ _).trans
    rw [← dist_eq_norm v]
    exact mul_le_mul hB ((dist_triangle _ y _).trans (add_le_add hv.le
      (by rw [dist_comm]; exact hw.le))) dist_nonneg ((norm_nonneg _).trans hB)
  simp only [inner_sub_left,inner_sub_right] at h₁ h₂ h₃ ⊢
  linarith only [h₁,h₂,h₃]

theorem Graph.defect {X Y W : ℕ → H} {a' : ℕ → ℕ → ℝ} {B C : ℝ}
    (h : Graph e a x y) (hg : ∀ᶠ n in atTop, Graph e (a' n) (X n) (Y n))
    (ha : ∀ᶠ n in atTop, ∀ k, 0 ≤ a' n k)
    (hc : ∀ i, Tendsto (fun n => a' n i) atTop (𝓝 (a i)))
    (hB : ∀ᶠ n in atTop, ‖X n - x‖ ≤ B)
    (hC : ∀ᶠ n in atTop, ‖Y n - y‖ ≤ C) (hw : Tendsto W atTop (𝓝 y))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ⟪X n - x,Y n - W n⟫ < ε := by
  have hb : 0 ≤ B := let ⟨_,hh⟩ := hB.exists; (norm_nonneg _).trans hh
  have hq : 0 ≤ C := let ⟨_,hh⟩ := hC.exists; (norm_nonneg _).trans hh
  have hM : 0 < C+1+2*B := by positivity
  let δ := min 1 (ε/2/(C+1+2*B))
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [hg,ha,hB,hC,Metric.tendsto_nhds.mp hw δ hd,h.follow hc hd]
    with n hn hp hx hy ht hs
  obtain ⟨u,v,hu,hx',hy'⟩ := hs
  exact (hn.estimate hp hu hx hy hx' hy' ht (min_le_left _ _)).trans_lt
    (((le_div_iff₀ hM).mp (min_le_right _ _)).trans_lt (half_lt_self he))

end NonLocalLib.Application.E6Cylinder.Trajectories
