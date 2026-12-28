module

public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Integration along a box axis

Only the two faces perpendicular to the differentiating variable need zero boundary data.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.BoxFlux

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open scoped NNReal

variable {d : ℕ}
abbrev R (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev e (d : ℕ) := EuclideanSpace.basisFun (Fin d) ℝ

def side (a b : R d) := {x : R d | ∀ i, a i ≤ x i ∧ x i ≤ b i}

def deriv (i : Fin d) (f : R d → ℝ) (x : R d) := fderiv ℝ f x (e d i)

theorem zero {a b : R d} (hab : ∀ i, a i ≤ b i) (i : Fin d)
    {f : R d → ℝ} (hf : ContDiff ℝ 1 f)
    (h : ∀ x : R d, x i = a i ∨ x i = b i → f x = 0) :
    (∫ x in side a b, deriv i f x) = 0 := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ n =>
    let L := EuclideanSpace.equiv (Fin (n+1)) ℝ
    have he : MeasurePreserving L volume volume := PiLp.volume_preserving_ofLp _
    have ht : side a b = L ⁻¹' Icc (L a) (L b) := by
      ext x
      exact forall_and
    have hh' := he.setIntegral_preimage_emb L.toHomeomorph.measurableEmbedding
      (fun y => deriv i f (L.symm y)) (Icc (L a) (L b))
    simp only [ContinuousLinearEquiv.symm_apply_apply] at hh'
    rw [ht,hh']
    let F := f ∘ L.symm
    have hF := hf.comp L.symm.contDiff
    let g (j : Fin (n+1)) := if i = j then F else fun _ => 0
    let dg (j : Fin (n+1)) := if i = j then fderiv ℝ F else fun _ => 0
    have hh (x : Fin (n+1) → ℝ) :
        deriv i f (L.symm x) = ∑ j, dg j x (Pi.single j 1) := by
      rw [Finset.sum_eq_single i]
      · simp only [dg,ite_true,deriv]
        rw [show F = f ∘ L.symm from rfl,fderiv_comp _ (hf.differentiable one_ne_zero _)
          (L.symm.differentiable _),L.symm.fderiv,ContinuousLinearMap.comp_apply]
        rw [e,EuclideanSpace.basisFun_apply]
        rfl
      · intro j _ hji
        simp [dg,Ne.symm hji]
      · simp
    simp_rw [hh]
    have hg (j) : ContDiff ℝ 1 (g j) := by unfold g; split; exact hF; exact contDiff_const
    rw [integral_divergence_of_hasFDerivAt_off_countable' (L a) (L b) hab g dg ∅
      countable_empty (fun j => (hg j).continuous.continuousOn)]
    · apply Finset.sum_eq_zero
      intro j _
      by_cases hj : i = j
      · subst j
        have hl (x : Fin n → ℝ) : g i (i.insertNth (L a i) x) = 0 := by
          simp only [g,ite_true,F,Function.comp_apply]
          exact h _ (Or.inl (Fin.insertNth_apply_same (α := fun _ => ℝ) i (L a i) x))
        have hu (x : Fin n → ℝ) : g i (i.insertNth (L b i) x) = 0 := by
          simp only [g,ite_true,F,Function.comp_apply]
          exact h _ (Or.inr (Fin.insertNth_apply_same (α := fun _ => ℝ) i (L b i) x))
        simp [hl,hu]
      simp [g,hj]
    · intro x _ j
      by_cases h' : i = j
      · simpa only [g,dg,ite_eq_left h'] using ((hF.differentiable one_ne_zero) x).hasFDerivAt
      simpa only [g,dg,ite_eq_right h'] using (hasFDerivAt_const (𝕜 := ℝ) (0:ℝ) x)
    simp_rw [← hh]
    exact (((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).comp
      L.symm.continuous).continuousOn.integrableOn_compact isCompact_Icc

#print axioms zero

end NonLocalLib.Kernel.BoxFlux
