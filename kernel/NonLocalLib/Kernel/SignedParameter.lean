module

public import NonLocalLib.Kernel.BondCompactMinimum
public import NonLocalLib.Kernel.Lifting
public import NonLocalLib.Kernel.CompactPairing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Characteristic parameters of a compact form perturbation

The perturbation enters as A + tD and K solves A K = D. Thus the
nonzero parameter t must be tested at −1/t, with no division at t = 0.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.SignedEquilibrium

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open BondMinimum Variational

variable {X Y Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [CompleteSpace X]

variable {A D : X →L[ℝ] X →L[ℝ] ℝ} {K : X →L[ℝ] X}

def Resonant (K : X →L[ℝ] X) (t : ℝ) := t ≠ 0 ∧ -t⁻¹ ∈ spectrum ℝ K

theorem parameter (ha : IsCoercive A) (he : ∀ u v, A (K u) v = D u v)
    (hk : IsCompactOperator K) (t : ℝ) :
    (∃ u ≠ 0, ∀ v, A u v + t * D u v = 0) ↔ Resonant K t := by
  have hzero (u : X) : (∀ v, A u v + t * D u v = 0) ↔ u + t • K u = 0 := by
    have hs (v) : A (u + t • K u) v = A u v + t * D u v := by
      rw [map_add,map_smul]
      change A u v + t * A (K u) v = _
      rw [he]
    constructor
    · intro h
      apply (Lifting.bijective A ha).1
      rw [map_zero]
      ext v
      exact (hs v).trans (h v)
    intro h v
    rw [← hs,h,map_zero]
    rfl
  constructor
  · rintro ⟨u,hu,h⟩
    have h' := (hzero u).mp h
    have ht : t ≠ 0 := by
      intro hz
      rw [hz,zero_smul,add_zero] at h'
      exact hu h'
    refine ⟨ht,(hk.hasEigenvalue_iff_mem_spectrum (neg_ne_zero.mpr (inv_ne_zero ht))).mp
      (Module.End.hasEigenvalue_of_hasEigenvector (x:=u) ⟨?_,hu⟩)⟩
    rw [Module.End.mem_eigenspace_iff]
    change K u = -t⁻¹ • u
    have heq : t • K u = -u := eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact h')
    rw [neg_smul,← smul_neg,← heq,inv_smul_smul₀ ht]
  rintro ⟨ht,hs⟩
  obtain ⟨u,hu,hn⟩ := ((hk.hasEigenvalue_iff_mem_spectrum
    (neg_ne_zero.mpr (inv_ne_zero ht))).mpr hs).exists_hasEigenvector
  have hm := Module.End.mem_eigenspace_iff.mp hu
  change K u = -t⁻¹ • u at hm
  refine ⟨u,hn,(hzero u).mpr ?_⟩
  rw [hm,neg_smul,smul_neg,smul_inv_smul₀ ht,add_neg_cancel]

theorem solution_bound (B : X →L[ℝ] X →L[ℝ] ℝ) (hb : Function.Bijective B) :
    ∃ C : ℝ, 0 < C ∧ ∀ b : StrongDual ℝ X, (∃! u, ∀ v, B u v = b v) ∧
      ∀ u, (∀ v, B u v = b v) → ‖u‖ ≤ C * ‖b‖ := by
  let T := ContinuousLinearEquiv.ofBijective B
    (LinearMap.ker_eq_bot.mpr hb.1) (LinearMap.range_eq_top.mpr hb.2)
  refine ⟨‖T.symm.toContinuousLinearMap‖+1,by positivity,?_⟩
  intro b
  have he (u : X) (h : ∀ v, B u v = b v) : u = T.symm b :=
    T.eq_symm_apply.mpr (ContinuousLinearMap.ext h)
  refine ⟨⟨T.symm b,fun v => DFunLike.congr_fun (T.apply_symm_apply b) v,he⟩,?_⟩
  intro u hu
  rw [he u hu]
  exact (T.symm.toContinuousLinearMap.le_opNorm b).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))

theorem regular (ha : IsCoercive A) (hd : IsCompactOperator D)
    (he : ∀ u v, A (K u) v = D u v) (hk : IsCompactOperator K) (t : ℝ)
    (ht : ¬Resonant K t) :
    ∃ C : ℝ, 0 < C ∧ ∀ b : StrongDual ℝ X, (∃! u, ∀ v, A u v + t * D u v = b v) ∧
      ∀ u, (∀ v, A u v + t * D u v = b v) → ‖u‖ ≤ C * ‖b‖ := by
  let B := A + t • D
  apply solution_bound B
  apply Lifting.bijective_of_compact_shift B ((-t) • D)
  · have hB : B + (-t) • D = A := by
      ext u v
      change A u v + t * D u v + -t * D u v = A u v
      ring
    rw [hB]
    exact ha
  · exact hd.smul (-t)
  intro u hu
  by_contra hn
  apply ht
  apply (parameter ha he hk t).mp
  exact ⟨u,hn,fun v => DFunLike.congr_fun hu v⟩

end NonLocalLib.Kernel.SignedEquilibrium
