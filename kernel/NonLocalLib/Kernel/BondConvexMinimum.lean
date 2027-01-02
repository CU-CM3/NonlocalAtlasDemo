module

public import NonLocalLib.Kernel.BondMinimum
public import NonLocalLib.Kernel.SequenceSpan
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Convex perturbations on an energy space without compact embedding

An upper bound on one neighborhood of zero suffices. Strictness of
the quadratic term gives uniqueness, even when the potential is flat.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.BondMinimum

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

variable {S : X →L[ℝ] Y} {ψ : X → ℝ} {c L θ : ℝ}

theorem unique_minimum (hc : 0 < c) (hS : ∀ u, c * ‖u‖ ^ 2 ≤ ‖S u‖ ^ 2)
    (hcv : ConvexOn ℝ univ ψ) (b : StrongDual ℝ X) {x y : X}
    (hx : ∀ z, potential S ψ b x ≤ potential S ψ b z)
    (hy : ∀ z, potential S ψ b y ≤ potential S ψ b z) : x = y := by
  let m := (1/2 : ℝ) • x + (1/2 : ℝ) • y
  have hm : ψ m ≤ (1/2 : ℝ) * ψ x + (1/2 : ℝ) * ψ y :=
    hcv.2 (mem_univ x) (mem_univ y) (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hs : ‖S m‖ ^ 2 = (1/2 : ℝ)^2 * ‖S x + S y‖ ^ 2 := by
    rw [show m = (1/2 : ℝ) • (x + y) by rw [smul_add],map_smul,map_add,norm_smul,
      mul_pow,Real.norm_eq_abs,sq_abs]
  have he : b m = (1/2 : ℝ) * b x + (1/2 : ℝ) * b y := by
    simp only [m,map_add,map_smul,smul_eq_mul]
  have h := hS (x-y)
  rw [map_sub] at h
  have hx' := hx m
  have hy' := hy m
  unfold potential at hx' hy'
  by_contra hn
  have hp := mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn)))
  linarith only [hp,h,hx',hy',hm,hs,he,norm_add_sq_real (S x) (S y),
    norm_sub_sq_real (S x) (S y)]

variable [CompleteSpace X]

theorem convex_minimum (hc : 0 < c) (hS : ∀ u, c * ‖u‖ ^ 2 ≤ ‖S u‖ ^ 2)
    (hθ : θ < 1/2) (hψ : ∀ u, L - θ * ‖S u‖ ^ 2 ≤ ψ u) (b : StrongDual ℝ X)
    (hcv : ConvexOn ℝ univ ψ) (hbnd : ∃ B, ∀ᶠ x in 𝓝 (0:X), ψ x ≤ B) :
    ∃! u, ∀ y, potential S ψ b u ≤ potential S ψ b y := by
  have hcont : Continuous ψ := by
    rw [← continuousOn_univ]
    apply ((hcv.continuousOn_tfae isOpen_univ univ_nonempty).out 4 2).mp
    refine ⟨0,mem_univ _,?_⟩
    obtain ⟨B,hB⟩ := hbnd
    exact ⟨B,eventually_map.mpr hB⟩
  obtain ⟨hb,v,M,hm,ht⟩ := minimizing hc hS hθ hψ b
  obtain ⟨u,φ,hφ,_,hw⟩ := SequenceSpan.weak_subsequence v hm
  have hmin : ∀ y, potential S ψ b u ≤ potential S ψ b y := by
    apply attain (ht.comp hφ.tendsto_atTop) hb hw
    intro r hr
    have hcl : IsClosed {x | x ∈ (univ : Set X) ∧ ψ x ≤ r} :=
      isClosed_univ.inter (isClosed_le hcont continuous_const)
    obtain ⟨f,t,hu,hf⟩ := geometric_hahn_banach_point_closed (hcv.convex_le r) hcl
      (show u ∉ {x | x ∈ (univ : Set X) ∧ ψ x ≤ r} from fun h => hr.not_ge h.2)
    apply Eventually.frequently
    filter_upwards [(weak_test hw f).eventually (gt_mem_nhds hu)] with n hn
    exact lt_of_not_ge (fun h => hn.not_ge (hf _ ⟨mem_univ _,h⟩).le)
  exact ⟨u,hmin,fun _ hx => unique_minimum hc hS hcv b hx hmin⟩

end NonLocalLib.Kernel.BondMinimum
