module

public import NonLocalLib.Application.I6GradedLattice
public import NonLocalLib.Application.I6GradedSize
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The interval projection satisfies the exact variational inequality
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

open NonLocalLib.Kernel.Extension
variable {s m a b y : ℝ}
variable {Y : ℝ}
variable {M k : ℕ} {γ : ℝ}

open NonLocalLib.Kernel.Optimality NonLocalLib.Kernel.Variational
variable {X F E G T : Type*} [MeasurableSpace X] {ν : Measure X}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [Lattice G]
    [AddCommGroup T] [Module ℝ T] [Lattice T]
    {B : Base (Lp ℝ 2 ν) F}

namespace LatticeData
variable (L : LatticeData B G T) {lo hi : G} {μ : ℝ}


theorem scalar_clip {a b g v : ℝ} (hm : 0 < μ) (hv : v ∈ Icc a b) :
    let w := min (max a (-μ⁻¹*g)) b
    0 ≤ (v-w)*(μ*w+g) := by
  dsimp only
  have hab := hv.1.trans hv.2
  have eq : μ*(-μ⁻¹*g)+g = 0 := by field_simp; ring
  rcases le_total (-μ⁻¹*g) a with h|h
  · rw [max_eq_left h,min_eq_left hab]
    exact mul_nonneg (sub_nonneg.mpr hv.1) (by linarith only [eq,mul_le_mul_of_nonneg_left h hm.le])
  rw [max_eq_right h]
  rcases le_total (-μ⁻¹*g) b with h'|h'
  · rw [min_eq_left h',eq,mul_zero]
  rw [min_eq_right h']
  exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hv.2)
    (by linarith only [eq,mul_le_mul_of_nonneg_left h' hm.le])

def clipped (L : LatticeData B G T) (lo hi : G) (μ : ℝ) (g : F) :=
  L.val (clamp lo hi (L.form ((-μ⁻¹) • g)))

theorem clipped_ae (lo hi : G) (μ : ℝ) (g : F) :
    ∀ᵐ x ∂ν, L.clipped lo hi μ g x = min (max (L.val lo x) (-μ⁻¹ * B.inc g x)) (L.val hi x) := by
  unfold clipped clamp
  filter_upwards [L.val_inf (lo ⊔ L.form ((-μ⁻¹) • g)) hi,
    L.val_sup lo (L.form ((-μ⁻¹) • g)),Lp.coeFn_smul (-μ⁻¹) (B.inc g)] with x ha hb hc
  rw [ha,hb,L.image,map_smul,hc,Pi.smul_apply,smul_eq_mul]

theorem feasible (hab : ∀ᵐ x ∂ν, L.val lo x ≤ L.val hi x) (μ : ℝ) (g : F) :
    L.clipped lo hi μ g ∈ boxOf ν (L.val lo) (L.val hi) := by
  filter_upwards [hab,L.clipped_ae lo hi μ g] with x hx he
  rw [he]
  exact ⟨le_min (le_max_left _ _) hx,min_le_right _ _⟩

theorem optimal (hm : 0 < μ) (g : F) {v : Lp ℝ 2 ν}
    (hv : v ∈ boxOf ν (L.val lo) (L.val hi)) :
    0 ≤ ⟪μ • L.clipped lo hi μ g + B.inc g,v - L.clipped lo hi μ g⟫ := by
  let w := L.clipped lo hi μ g
  rw [L2.inner_def]
  apply integral_nonneg_of_ae
  filter_upwards [L.clipped_ae lo hi μ g,hv,Lp.coeFn_smul μ w,
    Lp.coeFn_add (μ • w) (B.inc g),Lp.coeFn_sub v w] with x he hx hs ha hb
  change 0 ≤ ⟪(μ • w + B.inc g) x, (v-w) x⟫
  rw [ha,hb,Pi.add_apply,Pi.sub_apply,hs,Pi.smul_apply,smul_eq_mul,Real.inner_apply]
  change w x = _ at he
  rw [he,mul_comm]
  exact scalar_clip (g:=B.inc g x) hm hx

end LatticeData

end NonLocalLib.Application.I6.Graded
