module

public import NonLocalLib.Application.P2OrdinaryFactor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P2 · Identifying the full Fréchet derivative from positive increments
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P2.Ordinary
open MeasureTheory Filter Topology Set NonLocalLib.Kernel.EdgeKernel
open scoped RealInnerProductSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

open Direction

/-- The positive cone of L² need not have an interior. At a strictly
positive state, all nonnegative directions still have a right ray.
Those directions span the entire space. -/
theorem derivative_unique {f g : S μ → ℝ} {A B : S μ →L[ℝ] ℝ} {y : S μ}
    (hf : HasFDerivAt f A y) (hg : HasFDerivAt g B y)
    (hy : ∀ᵐ x ∂μ, 0 < y x)
    (eq : ∀ u : S μ, (∀ᵐ x ∂μ, 0 < u x) → f u = g u) : A = B := by
  have ray (v : S μ) (hv : ∀ᵐ x ∂μ, 0 ≤ v x) : A v = B v := by
    let u (t : ℝ) := y + t • v
    have hu : HasDerivAt u v 0 := by
      simpa [u] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add y)
    have h0 : u 0 = y := by simp [u]
    have hl : HasDerivAt (f ∘ u) (A v) 0 :=
      (show HasFDerivAt f A (u 0) by rwa [h0]).comp_hasDerivAt 0 hu
    have hr : HasDerivAt (g ∘ u) (B v) 0 :=
      (show HasFDerivAt g B (u 0) by rwa [h0]).comp_hasDerivAt 0 hu
    have hic (t : ℝ) (ht : t ∈ Ici (0:ℝ)) : (f ∘ u) t = (g ∘ u) t := by
      apply eq
      filter_upwards [hy,hv,Lp.coeFn_add y (t • v),Lp.coeFn_smul t v] with x hx hv ha hb
      unfold u
      rw [ha,Pi.add_apply,hb,Pi.smul_apply,smul_eq_mul]
      exact add_pos_of_pos_of_nonneg hx (mul_nonneg ht hv)
    have hs : HasDerivWithinAt (f ∘ u) (B v) (Ici 0) 0 :=
      hr.hasDerivWithinAt.congr hic (hic 0 le_rfl)
    exact (hl.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici _)).symm.trans
      (hs.derivWithin (uniqueDiffWithinAt_Ici _))
  apply ContinuousLinearMap.ext
  intro z
  have ha := ray |z| (by
    filter_upwards [Lp.coeFn_abs z] with x hx
    rw [hx]
    exact abs_nonneg _)
  have hb := ray (z + |z|) (by
    filter_upwards [Lp.coeFn_add z |z|,Lp.coeFn_abs z] with x hx he
    rw [hx,Pi.add_apply,he]
    exact neg_le_iff_add_nonneg.mp (neg_abs_le _))
  rw [map_add,map_add,ha] at hb
  exact add_right_cancel hb

variable {W : V μ → ℝ} {τ : V μ → S μ}

theorem Law.scalar_deriv (law : Law W τ) (Y : V μ) (h : free Y) :
    HasFDerivAt (scalarEnergy W) (innerSL ℝ (τ Y)) (lengths Y) := by
  let y := lengths Y
  let e := pole μ
  let d := dir Y h
  have hy := length_positive h
  have he := (represented e y hy).1
  have ha := (law _ he).comp y e.embed.hasFDerivAt
  have hd : HasFDerivAt W (innerSL ℝ (d.embed (τ Y))) (d.embed y) := by
    rw [show d.embed y = Y from reconstruct Y h]
    exact law Y h
  have hb := hd.comp y d.embed.hasFDerivAt
  have eq := derivative_unique ha hb hy (fun u hu =>
    (law.on_positive e u hu).trans (law.on_positive d u hu).symm)
  have innerEq : (innerSL ℝ (d.embed (τ Y))).comp d.embed = innerSL ℝ (τ Y) := by
    apply ContinuousLinearMap.ext
    intro z
    exact d.inner (τ Y) z
  rw [eq,innerEq] at ha
  exact ha

#print axioms Law.scalar_deriv

end NonLocalLib.Application.P2.Ordinary
