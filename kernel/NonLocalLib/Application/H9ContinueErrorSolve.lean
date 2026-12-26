module

public import NonLocalLib.Application.H9ContinueErrorTaylor
public import NonLocalLib.Application.H9ContinueErrorSuperposition
import all NonLocalLib.Application.H9Generating
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# H9 · Recovering the subdiffusion error terms from (7)
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open Complex Finset
open scoped Real

open Set Filter Topology

variable {k m n j : ℕ} {α β ρ τ δ R θ φ r x C : ℝ} {z d : ℂ} {cfl : Prop}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Submodule ℂ (E × E)} {A : E →L[ℂ] E} {a : ℝ}

open NonLocalLib.Application.H9Generating

variable {F G : ℂ → E} {u v : ℕ → E} {P : ℂ → E →L[ℂ] E}
  {B : ℕ → E →L[ℂ] E} {f : ℂ → ℂ} {w : ℕ → ℂ} {t : ℝ}

open MeasureTheory

variable {D : ℝ → E} {T ξ q : ℝ}

variable [CompleteSpace E] {Y : ℕ → ℝ → E} {U AU : ℕ → E} {v₀ Av b₀ Ab : E}
  {u₀ c : ℕ → ℂ} {b : ℕ → ℕ → ℂ}

theorem sample_range (hτ : 0 < τ) (hj : j ≤ n) : j*τ ∈ Icc (0:ℝ) (n*τ) :=
  ⟨by positivity,mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hτ.le⟩

theorem TimeDerivatives.wave_conv (h : TimeDerivatives Y k (n*τ))
    (hD : IntegrableOn (Y k) (Ioo 0 (n*τ))) (hk : 2 ≤ k) (hτ : 0 < τ) (hg : Y 0 0 = 0)
    (hj : j ≤ n) :
    conv (ordinary k τ) (waveRemainder τ (k-2) (init Y) (samples (Y 0) τ)) j =
      (if k = 2 then conv (ordinary k τ) (polynomialSample τ 1 (init Y 0)) j else 0) +
      conv (ordinary k τ) (samples (residual k (waveTerminal Y k) (Y k)) τ) j := by
  have he : ∀ i ≤ j, waveRemainder τ (k-2) (init Y) (samples (Y 0) τ) i =
      (if k = 2 then polynomialSample τ 1 (init Y 0) i else 0) +
      samples (residual k (waveTerminal Y k) (Y k)) τ i :=
    fun i hi => h.wave_data hD hk (sample_range hτ (hi.trans hj)) hg
  rw [conv_eq _ he,conv_add]
  by_cases hn : k = 2
  · simp only [ite_eq_left hn]
  simp only [ite_eq_right hn,conv,smul_zero,Finset.sum_const_zero]

theorem Admissible.sub_solve (g : Admissible k τ α ((n:ℝ)*τ)⁻¹ (cutoffRadius τ θ) θ
    M (inverseAt M)) (hk : 2 ≤ k) (h : TimeDerivatives Y k (n*τ))
    (hD : IntegrableOn (Y k) (Ioo 0 (n*τ)))
    (hv : graph M v₀ Av) (hU : ∀ j ≤ n, graph M (U j) (AU j))
    (h₀ : U 0 = v₀) (ha₀ : AU 0 = Av)
    (step : ∀ j, 0 < j → j ≤ n →
      SubStep k τ α (k-2) v₀ Av (init Y) (samples (Y 0) τ) U AU u₀ b j) :
    U n - v₀ =
      discretePulse M k 1 α θ τ (n*τ) (correctedConstant k u₀) (Av+Y 0 0) +
      (∑ i ∈ range (k-2), discretePulse M k (i+2) α θ τ (n*τ)
        (subMoment k (i+1) (b (i+1))) (init Y i)) +
      transfer (discreteResponse M k τ α) (samples (residual k (terminal Y k) (Y k)) τ) n := by
  have hs : ∀ j ≤ n, conv (weights k τ α) (fun i => U i-v₀) j - (AU j-Av) =
      constantSample k u₀ (Av+Y 0 0) j +
      (∑ i ∈ range (k-2), subJet τ k (i+1) (b (i+1)) (init Y i) j) +
      samples (residual k (terminal Y k) (Y k)) τ j := by
    intro j hj
    rw [sub_equation h₀ ha₀ step j hj,sub_sum,h.sub_data hD hk (sample_range g.sector.step hj)]
    simp [samples]
  have he := g.solve (W := fun j => U j-v₀) (AW := fun j => AU j-Av) (fun j hj => (hU j hj).sub hv) hs
  rw [← show discreteResponse M k τ α = coeff (response k τ α (inverseAt M)) from rfl] at he
  rw [he,transfer_add,transfer_add,transfer_sum _ _ (fun i =>
    subJet τ k (i+1) (b (i+1)) (init Y i)),g.constant_mode]
  simp only [g.sub_mode]

#print axioms Admissible.sub_solve

end NonLocalLib.Application.H9Continue
