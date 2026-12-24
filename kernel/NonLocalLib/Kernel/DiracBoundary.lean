module

public import NonLocalLib.Kernel.DiracKernel
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Tactic.Ring

/-!
# From a singular flux to the faces of a box

The test pairing uses two distributions in the second variable. The
product rule and the derivative along the diagonal combine them into
the ordinary divergence of the tested diagonal field.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace NonLocalLib.Kernel.DiracKernel

section Product

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The reversed increment times a compact slice is a legitimate test. -/
def dualSlice (u : Test E) (ν : Test (E × E)) (x : E) : Test E := by
  have h : HasCompactSupport (fun y => ν (x, y)) :=
    HasCompactSupport.of_support_subset_isCompact (ν.hasCompactSupport.image continuous_snd)
      (fun y hy => ⟨(x, y), subset_tsupport ν hy, rfl⟩)
  exact ⟨fun y => (u x - u y) * ν (x, y),
    (contDiff_const.sub u.contDiff).mul (ν.contDiff.comp (contDiff_const.prodMk contDiff_id)),
    h.mul_left (f := fun y => u x - u y), Set.subset_univ _⟩

theorem dualSlice_action (u : Test E) (ν : Test (E × E)) (x v : E) :
    kernel x v (dualSlice u ν x) = -(ν (x, x) * fderiv ℝ u x v) := by
  rw [kernel_apply, action]
  change fderiv ℝ (fun y => (u x - u y) * ν (x, y)) x v = _
  have hu : DifferentiableAt ℝ (fun y => u x - u y) x :=
    ((u.contDiff.differentiable (by simp)).differentiableAt).const_sub _
  have hν : DifferentiableAt ℝ (fun y => ν (x, y)) x :=
    ((ν.contDiff.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)).differentiableAt
  rw [fderiv_fun_mul hu hν, fderiv_const_sub, sub_self, zero_smul, zero_add]
  simp

theorem flux_product (u : Test E) (ν : Test (E × E)) (x v : E) :
    u x * kernel x v (symmetricSlice ν x) - kernel x v (dualSlice u ν x) =
      fderiv ℝ (fun y => u y * ν (y, y)) x v := by
  have hu : DifferentiableAt ℝ (⇑u) x := (u.contDiff.differentiable (by simp)).differentiableAt
  have hν : DifferentiableAt ℝ (fun y => ν (y, y)) x :=
    ((ν.contDiff.comp (contDiff_id.prodMk contDiff_id)).differentiable (by simp)).differentiableAt
  rw [diagonal_kernel, dualSlice_action, fderiv_fun_mul hu hν]
  simp

end Product

section Box

/-- Cartesian coordinates in strictly positive dimension, with the product norm. -/
abbrev BoxSpace (n : ℕ) := Fin (n + 1) → ℝ

variable {n : ℕ} (u : Test (BoxSpace n))
  (ν : Fin (n + 1) → Test (BoxSpace n × BoxSpace n))

/-- Weak boundary pairing from the divergence minus its interior adjoint term. -/
def volumeFlux (x : BoxSpace n) : ℝ :=
  u x * (∑ i, kernel x (Pi.single i 1) (symmetricSlice (ν i) x)) -
    ∑ i, kernel x (Pi.single i 1) (dualSlice u (ν i) x)

/-- Opposite faces are oriented by the signs of their outward normals. -/
def faceFlux (a b : BoxSpace n) : ℝ :=
  ∑ i : Fin (n + 1),
    ((∫ z in Icc (a ∘ Fin.succAbove i) (b ∘ Fin.succAbove i),
      let y : BoxSpace n := Fin.insertNth i (b i) z
      u y * ν i (y, y)) -
    ∫ z in Icc (a ∘ Fin.succAbove i) (b ∘ Fin.succAbove i),
      let y : BoxSpace n := Fin.insertNth i (a i) z
      u y * ν i (y, y))

/-- All derivatives and face integrals exist. No divergence formula is
assumed for these test fields. -/
theorem volumeFlux_eq_faceFlux {a b : BoxSpace n} (hle : a ≤ b) :
    (∫ x in Icc a b, volumeFlux u ν x) = faceFlux u ν a b := by
  let f := fun (i : Fin (n + 1)) (x : BoxSpace n) => u x * ν i (x, x)
  have hs (i : Fin (n + 1)) : ContDiff ℝ 1 (f i) := by
    apply ContDiff.of_le
      (u.contDiff.mul ((ν i).contDiff.comp (contDiff_id.prodMk contDiff_id)))
    simp
  have h (x : BoxSpace n) :
      volumeFlux u ν x = ∑ i, fderiv ℝ (f i) x (Pi.single i 1) := by
    rw [volumeFlux, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => flux_product u (ν i) x _
  simp_rw [h]
  refine integral_divergence_of_hasFDerivAt_off_countable' a b hle f
    (fun i => fderiv ℝ (f i)) ∅ countable_empty
    (fun i => (hs i).continuous.continuousOn)
    (fun _ _ i => ((hs i).differentiable one_ne_zero _).hasFDerivAt) ?_
  apply Continuous.integrableOn_Icc
  exact continuous_finsetSum _ fun i _ =>
    ((hs i).continuous_fderiv one_ne_zero).clm_apply continuous_const

end Box

end NonLocalLib.Kernel.DiracKernel
