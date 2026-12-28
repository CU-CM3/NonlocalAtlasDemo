module

public import NonLocalLib.Kernel.CrackTime
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Equality of motions in the absence of internal forces -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.FractureScale
open MeasureTheory Filter Topology Set Metric NonLocalLib.Kernel.SliceLimit NonLocalLib.Kernel.BondScale

open scoped ENNReal RealInnerProductSpace

variable {d : ℕ} {U A : Set (Body d)} {w : Body d → ℝ}
variable {f J : ℝ → ℝ} {a b ε M c K R C : ℝ}


open NonLocalLib.Kernel.Trajectory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ρ T : ℝ}
    {load : ℝ → E} {W : ℕ → E → ℝ} {u v y g : ℕ → ℝ → E}

theorem same_motion {x z p q : ℝ → E}
    (hx : ∀ t ∈ Icc 0 T, HasDerivWithinAt x (p t) (Icc 0 T) t)
    (hz : ∀ t ∈ Icc 0 T, HasDerivWithinAt z (q t) (Icc 0 T) t)
    (hi : x 0 = z 0) (he : ∀ t ∈ Icc 0 T, p t = q t) :
    ∀ t ∈ Icc 0 T, x t = z t := by
  intro t ht
  have h₀ : (0:ℝ) ∈ Icc (0:ℝ) T := ⟨le_rfl,ht.1.trans ht.2⟩
  have h := (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => x s - z s) (f' := fun s => p s - q s)
    (fun s hs => (hx s hs).sub (hz s hs))
    (C := 0) (fun s hs => by simp [he s hs]) h₀ ht
  simpa [hi,sub_eq_zero] using h

theorem same_when_flat (hρ : 0 < ρ)
    (hm : ∀ n, Motion ρ T load (W n) (u n) (v n) (y n) (g n))
    (hW : ∀ n x, W n x = 0)
    (hu : ∀ n, u n 0 = u 0 0) (hv : ∀ n, v n 0 = v 0 0) :
    ∀ n, ∀ t ∈ Icc 0 T, u n t = u 0 t := by
  have ha (n : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) : ρ • y n t = load t := by
    have hd := (hm n).gradient t ht
    rw [show W n = fun _ => (0:ℝ) by funext x; exact hW n x] at hd
    have he := hd.unique (hasFDerivAt_const _ _)
    have hz : g n t = 0 := by
      have hs : ⟪g n t,g n t⟫ = 0 := by rw [← innerSL_apply_apply,he]; rfl
      exact inner_self_eq_zero.mp hs
    simpa [hz] using (hm n).equation t ht
  intro n
  apply same_motion (hm n).velocity (hm 0).velocity (hu n)
  apply same_motion (hm n).acceleration (hm 0).acceleration (hv n)
  exact fun t ht => smul_right_injective E hρ.ne' ((ha n t ht).trans (ha 0 t ht).symm)

#print axioms same_motion
#print axioms same_when_flat
end NonLocalLib.Kernel.FractureScale
