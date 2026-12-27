module

public import NonLocalLib.Application.N16JacobiCenter
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The value of the principal value along any chord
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

theorem center_limit (hs : 0 < s) (hl : s < 1) (ht : 0 < t) :
    Tendsto (fun x => 2*response s s t 0 x⁻¹) atTop (𝓝 (beta s (1-s))) := by
  have ha := (cumulative_cont hs (sub_pos.mpr hl) 1 (show (1:ℝ) ∈ Icc 0 1 from
    ⟨zero_le_one,le_rfl⟩)).tendsto.comp frac_limit
  change Tendsto (fun r => cumulative s (1-s) (frac r)) atTop
    (𝓝 (cumulative s (1-s) 1)) at ha
  rw [show cumulative s (1-s) 1 = beta s (1-s) from beta_eq hs (sub_pos.mpr hl)] at ha
  have hd := power_drift hl (G:=fun r => r-1) (by
    refine Filter.tendsto_atTop.mpr (fun a => ?_)
    filter_upwards [eventually_ge_atTop (a+1)] with x hx
    linarith)
    (c:=1) (Eventually.of_forall fun _ => by simp)
  have h := (ha.sub (hd.div_const s)).comp (grows ht)
  rw [zero_div,sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (√t)⁻¹] with x hx
  have hp : 0 < x := lt_of_lt_of_le (by positivity) hx
  have he := center hs hl ht hx
  unfold part primitive at he
  simp only [Function.comp_apply,Real.mul_rpow ht.le (sq_nonneg _),scale_sq s hp]
  field_simp at he ⊢
  linarith

theorem degree_zero_chord (hs : 0 < s) (hl : s < 1) (ht : 0 < t) (b : ℝ) :
    Tendsto (fun ε => response s s t b ε + response s s t (-b) ε)
      (𝓝[>] 0) (𝓝 (beta s (1-s))) := by
  have h := (chord_limit hs hl ht b (center_limit hs hl ht)).comp
    (tendsto_inv_nhdsGT_zero : Tendsto (fun ε : ℝ => ε⁻¹) (𝓝[>] 0) atTop)
  simpa only [Function.comp_def,inv_inv] using h

#print axioms degree_zero_chord

end NonLocalLib.Application.N16.Jacobi
