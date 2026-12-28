module

public import NonLocalLib.Kernel.SliceSequence
public import NonLocalLib.Kernel.SliceWeak
public import NonLocalLib.Kernel.SliceMerge
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # A square-integrable density and a finite set of atoms on the open slice -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Finset

open scoped ENNReal RealInnerProductSpace
variable {A B : ℝ}
variable {f : ℝ → ℝ} {a b ε M h : ℝ} {D : Set ℝ} {u v : ℝ → ℝ}
variable {z : ℕ → ℝ → ℝ} {s : ℕ → ℝ} {L : ℝ}

/-- One-dimensional special bounded variation with an L² absolutely
continuous part and finitely many jumps. The derivative is specified
on all C¹ test functions compactly supported in the open set. -/
structure Derivative (D : Set ℝ) (u : ℝ → ℝ) where
  g : ScalarField
  J : Finset ℝ
  c : ℝ → ℝ
  atoms : ∀ t ∈ J, t ∈ D ∧ c t ≠ 0
  weak : ∀ q : Test D, -(∫ x in D, u x*q.d x) =
    (∫ x in D, g x*q.φ x) + ∑ t ∈ J, c t*q.φ t

def Derivative.cost (R : Derivative D u) (a b : ℝ) :=
  a * (∫ x in D, (R.g x)^2) + b*R.J.card

theorem inner_on (g : ScalarField) (q : Test D) :
    ⟪g,q.field⟫ = ∫ x in D, g x*q.φ x := by
  rw [L2.inner_def,setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => by rw [q.zero hx,mul_zero])]
  apply integral_congr_ae
  filter_upwards [(q.cont.memLp_of_hasCompactSupport (p := 2) (μ := volume) q.compact).coeFn_toLp]
      with x hx
  rw [Real.inner_apply]
  exact congrArg (g x * ·) hx

theorem bulk_le (g : ScalarField) (D : Set ℝ) : (∫ x in D, (g x)^2) ≤ ‖g‖^2 := by
  refine (setIntegral_le_integral (Lp.memLp g).integrable_sq
    (Eventually.of_forall fun _ => sq_nonneg _)).trans_eq ?_
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [Real.inner_apply,sq]

theorem Data.derivative (T : Data D f M A B s z u) (H : Potential f a b) :
    ∃ R : Derivative D u, R.cost a b ≤ lowerLimit D f s z := by
  obtain ⟨e,V,he,ha,hv,hc⟩ := T.family H
  obtain ⟨m,φ,x,d,hφ,hm,ht⟩ := extract_atoms V hc
  obtain ⟨w,ψ,hψ,hw,hp⟩ := weak_extract V hv hφ he ha hm
  obtain ⟨J,c,hJ,hcard,hc'⟩ := merge_atoms D x d
  have h (q : Test D) : -(∫ t in D, u t*q.d t) =
      (∫ t in D, w t*q.φ t) + ∑ t ∈ J, c t*q.φ t := by
    rw [← hc' q,← inner_on w q]
    have hz := (balance q T.inside T.domain T.integrable he V hv).comp
      (hφ.comp hψ).tendsto_atTop
    exact tendsto_nhds_unique hz ((hp q.field).add ((ht q).comp hψ.tendsto_atTop))
  refine ⟨⟨w,J,c,hJ,h⟩,?_⟩
  exact (add_le_add (mul_le_mul_of_nonneg_left (bulk_le w D) H.pos.le)
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard) H.cap.le)).trans hw

#print axioms inner_on
#print axioms bulk_le
#print axioms Data.derivative
end NonLocalLib.Kernel.SliceLimit
