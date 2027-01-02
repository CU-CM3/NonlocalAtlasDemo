module

public import NonLocalLib.Kernel.BondMinimum
public import NonLocalLib.Kernel.BondCompactMinimum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# A bounded smooth well with two distinct minimizing displacements

Use one scalar observation of the displacement to lower the potential at
a nonzero field. Evenness yields the reflected minimum.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.BondMinimum

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

variable {S : X →L[ℝ] Y} {ψ : X → ℝ} {c L θ : ℝ}

variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

def well (K : ℝ) (r : ℝ) := -(K * r ^ 2 / (1 + r ^ 2))

theorem well_bounds {K : ℝ} (hK : 0 ≤ K) (r : ℝ) : -K ≤ well K r ∧ well K r ≤ 0 := by
  unfold well
  rw [neg_le_neg_iff,div_le_iff₀ (by positivity)]
  exact ⟨by linarith only [hK],neg_nonpos.mpr (by positivity)⟩

theorem two_minima [CompleteSpace X]
    {J : X →L[ℝ] Z} (hc : 0 < c) (hS : ∀ u, c * ‖u‖ ^ 2 ≤ ‖S u‖ ^ 2)
    (hj : CompactThrough J) (v : X) (hv : J v ≠ 0) :
    ∃ (ψ : X → ℝ) (K : ℝ), (∀ u, -K ≤ ψ u ∧ ψ u ≤ 0) ∧
      ContinuousThrough J ψ ∧ ContDiff ℝ ⊤ ψ ∧
      ∃ u, u ≠ -u ∧ (∀ y, potential S ψ 0 u ≤ potential S ψ 0 y) ∧
        (∀ y, potential S ψ 0 (-u) ≤ potential S ψ 0 y) := by
  let m := innerSL ℝ (J v)
  have h : 0 < m (J v) := by
    change 0 < ⟪J v,J v⟫
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv)
  let K := (‖S v‖ ^ 2 + 1) * (1 + m (J v) ^ 2) / m (J v) ^ 2
  have hk : 0 ≤ K := by unfold K; positivity
  let φ : Z → ℝ := fun z => well K (m z)
  have hd : ContDiff ℝ ⊤ φ := by
    have h2 := (m.contDiff (n:=⊤)).pow 2
    exact ((contDiff_const.mul h2).div (contDiff_const.add h2)
      (fun z => ne_of_gt (show 0 < 1 + (m z) ^ 2 by positivity))).neg
  let p := φ ∘ J
  have hcont : ContinuousThrough J p := fun u _ ht => (hd.continuous.tendsto (J u)).comp ht
  have hb (x : X) : -K - 0 * ‖S x‖ ^ 2 ≤ p x := by
    rw [zero_mul,sub_zero]
    exact (well_bounds hk _).1
  obtain ⟨u,hu⟩ := compact_minimum hc hS (by norm_num : (0:ℝ) < 1/2) hb 0 hj hcont
  have zero (x : X) : (0 : StrongDual ℝ X) x = 0 := rfl
  have he (x : X) : potential S p 0 (-x) = potential S p 0 x := by
    simp only [potential,p,Function.comp_apply,φ,map_neg,norm_neg,well,neg_sq,zero]
  have hv' : p v = -(‖S v‖ ^ 2 + 1) := by
    change well K (m (J v)) = _
    unfold well K
    field_simp
  refine ⟨p,K,fun x => well_bounds hk _,hcont,hd.comp J.contDiff,u,?_,hu,
    fun y => (he u).trans_le (hu y)⟩
  intro heu
  have hz : u = 0 := by
    apply (smul_eq_zero.mp (show (2:ℝ) • u = 0 by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp heu)).resolve_left
    norm_num
  have hh := hu v
  rw [hz] at hh
  have h0 : p 0 = 0 := by simp [p,φ,well]
  simp only [potential,h0,hv',zero,map_zero,norm_zero] at hh
  linarith only [hh,sq_nonneg ‖S v‖]

end NonLocalLib.Kernel.BondMinimum
