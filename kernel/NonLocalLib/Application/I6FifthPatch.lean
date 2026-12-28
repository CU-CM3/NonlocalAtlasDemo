module

public import NonLocalLib.Application.I6FifthChart
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An interior graph cylinder of uniform normalized height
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

namespace Chart
variable {c : Plane d} (P : Chart T c)

def patch := closedBall c (3*P.radius) ∩ P.l ⁻¹' {0}

theorem compact : IsCompact P.patch :=
  (isCompact_closedBall _ _).inter_right (isClosed_singleton.preimage P.bounded.continuous)

theorem local_patch {x : Plane d} (hx : x ∈ P.patch) : x ∈ ball c P.R := by
  have h : dist x c ≤ 3*P.radius := hx.1
  rw [mem_ball]
  unfold radius at h
  linarith only [P.pos,h]

theorem frontier_patch : P.patch ⊆ frontier (body T) :=
  fun _ hx => (P.edge (P.local_patch hx)).mpr hx.2

def slope : ℝ≥0 := ⟨P.scale⁻¹ * P.k,mul_nonneg (inv_nonneg.mpr P.scale_pos.le) P.k.coe_nonneg⟩

def sheet : Sheet d where
  v := P.scale • P.w
  level x := P.scale⁻¹ * P.l x
  lip := P.slope
  regular := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    change dist (P.scale⁻¹ * P.l x) (P.scale⁻¹ * P.l y) ≤ P.scale⁻¹ * P.k * dist x y
    rw [dist_eq_norm,← mul_sub,norm_mul,Real.norm_of_nonneg (inv_nonneg.mpr P.scale_pos.le),
      ← dist_eq_norm,mul_assoc]
    exact mul_le_mul_of_nonneg_left (P.bounded.dist_le_mul _ _) (inv_nonneg.mpr P.scale_pos.le)
  vertical := by
    intro x t
    rw [smul_smul,P.shift,mul_add,show t*P.scale = P.scale*t by ring,← mul_assoc,
      inv_mul_cancel₀ P.scale_pos.ne',one_mul]
  patch := P.patch
  compact := P.compact
  zero _ hx := by rw [show P.l _ = 0 from hx.2,mul_zero]

theorem level_nonneg {x : Plane d} (hx : x ∈ ball c P.R) :
    x ∈ body T ↔ 0 ≤ P.sheet.level x := by
  change _ ↔ 0 ≤ P.scale⁻¹ * P.l x
  rw [P.side x hx,inv_mul_eq_div,le_div_iff₀ P.scale_pos,zero_mul]

theorem short {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : ‖t • P.sheet.v‖ ≤ P.radius := by
  rw [norm_smul,Real.norm_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans P.speed

theorem tube_sub {δ : ℝ} (hδ : δ ≤ 1) : P.sheet.tube δ ⊆ body T := by
  rw [Sheet.tube,P.sheet.band_image]
  rintro _ ⟨⟨z,t⟩,⟨hz,ht⟩,rfl⟩
  change z + t • P.sheet.v ∈ body T
  have h : z + t • P.sheet.v ∈ ball c P.R := by
    rw [mem_ball]
    apply (dist_triangle _ z c).trans_lt
    rw [dist_eq_norm,add_sub_cancel_left]
    have hb := P.short (t := t) ⟨ht.1,ht.2.trans hδ⟩
    have h₀ : dist z c ≤ 3*P.radius := hz.1
    unfold radius at hb h₀
    linarith only [hb,h₀,P.pos]
  rw [P.level_nonneg h,P.sheet.vertical,P.sheet.zero z hz,zero_add]
  exact ht.1

#print axioms tube_sub

end Chart

end NonLocalLib.Application.I6.Graded.Fifth
