module

public import NonLocalLib.Application.N16JacobiIncomplete
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The centered ray primitive in terms of the incomplete beta function
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N16.Jacobi
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped Real RealInnerProductSpace
open NonLocalLib.Kernel

variable {s t a b c d w p q x y z r R δ ε : ℝ} {i j k m n : ℕ}

def primitive (s r : ℝ) := (r-1)^s/s - cumulative s (1-s) (frac r)

theorem primitive_cont (hs : 0 < s) (hl : s < 1) :
    ContinuousOn (primitive s) (Ici 1) := by
  have hc : ContinuousOn frac (Ici 1) := continuousOn_const.sub
    (continuousOn_id.inv₀ (fun r (h : r ∈ Ici (1:ℝ)) => (one_pos.trans_le h).ne'))
  exact (((continuous_id.sub continuous_const).rpow_const (fun _ => Or.inr hs.le)).div_const
    s).continuousOn.sub ((cumulative_cont hs (sub_pos.mpr hl)).comp hc (fun _ => frac_mem))

theorem density_frac (s : ℝ) (hr : 1 < r) :
    density s (1-s) (frac r) * (1/r^2) = (r-1)^(s-1) / r := by
  have hp := one_pos.trans hr
  have he : frac r = (r-1)/r := by unfold frac;field_simp
  have hf : 1-frac r = r⁻¹ := sub_sub_cancel _ _
  rw [density,hf,he,Real.div_rpow (sub_pos.mpr hr).le hp.le,show 1-s-1 = -s by ring,
    Real.inv_rpow hp.le,Real.rpow_neg hp.le,inv_inv,Real.rpow_sub_one hp.ne']
  have ha := Real.rpow_pos_of_pos hp s
  field_simp

theorem primitive_deriv (hs : 0 < s) (hl : s < 1) (hr : 1 < r) :
    HasDerivAt (primitive s) ((r-1)^s/r) r := by
  have h₁ := (((hasDerivAt_id' r).sub_const 1).rpow_const
    (p:=s) (Or.inl (sub_pos.mpr hr).ne')).div_const s
  have h₂ := (cumulative_deriv hs (sub_pos.mpr hl) (frac_open hr)).comp r
    (frac_deriv (one_pos.trans hr))
  convert h₁.sub h₂ using 1
  · rfl
  rw [density_frac s hr,Real.rpow_sub_one (sub_pos.mpr hr).ne']
  have hp := one_pos.trans hr
  have ha := sub_pos.mpr hr
  field_simp

end NonLocalLib.Application.N16.Jacobi
