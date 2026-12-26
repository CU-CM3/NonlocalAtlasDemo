module

public import NonLocalLib.Application.H9ContinueWeakTaylor
import all NonLocalLib.Application.H9Generating
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H9 · Feeding the integral data directly into the two corrected recurrences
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
theorem WeakTimeDerivatives.weak_wave_conv (h : WeakTimeDerivatives Y k (n*τ))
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

theorem Admissible.weak_sub_solve (g : Admissible k τ α ((n:ℝ)*τ)⁻¹ (cutoffRadius τ θ) θ
    M (inverseAt M)) (hk : 2 ≤ k) (h : WeakTimeDerivatives Y k (n*τ))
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

#print axioms Admissible.weak_sub_solve


theorem Admissible.weak_wave_solve (g : Admissible k τ α ((n:ℝ)*τ)⁻¹ (cutoffRadius τ θ) θ
    M (inverseAt M)) (hk : 2 ≤ k) (h : WeakTimeDerivatives Y k (n*τ))
    (hD : IntegrableOn (Y k) (Ioo 0 (n*τ))) (hg : Y 0 0 = 0)
    (h₃₀ : atOne k (fun z => mu k u₀ z - 1))
    (h₃₂ : ∀ j : ℕ, 1 ≤ j → j+2 ≤ k → criterion k j (waveMoment k j (b j)))
    (hv : graph M v₀ Av) (hb : graph M b₀ Ab) (hU : ∀ j ≤ n, graph M (U j) (AU j))
    (h₀ : U 0 = v₀) (ha₀ : AU 0 = Av)
    (step : ∀ j, 0 < j → j ≤ n →
      WaveStep k τ α (k-2) v₀ Av b₀ Ab (init Y) (samples (Y 0) τ) U AU u₀ c b j) :
    waveIncrement τ v₀ b₀ U n =
      discretePulse M k 1 α θ τ (n*τ) (correctedConstant k u₀) (Av+Y 1 0) +
      discretePulse M k 2 α θ τ (n*τ) (velocityMoment k c) Ab +
      (∑ i ∈ range (k-3), discretePulse M k (i+2) α θ τ (n*τ)
        (waveMoment k (i+2) (b (i+2))) (init Y (i+1))) +
      transfer (waveResponse M k τ α) (samples (residual k (waveTerminal Y k) (Y k)) τ) n := by
  have hw : ∀ j ≤ n, graph M (waveIncrement τ v₀ b₀ U j) (waveIncrement τ Av Ab AU j) :=
    fun j hj => ((hU j hj).sub hv).sub ((hb.smul j).smul τ)
  have hs : ∀ j ≤ n, conv (weights k τ α) (waveIncrement τ v₀ b₀ U) j -
      waveIncrement τ Av Ab AU j =
      constantSample k u₀ Av j + waveJet τ k 1 (initialCorrection k b) (init Y 0) j +
      velocitySample τ k c Ab j +
      (∑ i ∈ range (k-3), waveJet τ k (i+2) (b (i+2)) (init Y (i+1)) j) +
      conv (ordinary k τ) (samples (residual k (waveTerminal Y k) (Y k)) τ) j := by
    intro j hj
    have hzero : samples (Y 0) τ 0 = 0 := by simp [samples,hg]
    rw [wave_equation h₀ ha₀ hzero step j hj,wave_sum,h.weak_wave_conv hD hk g.sector.step hg hj,
      add_assoc (constantSample _ _ _ j + _),← add_assoc _ _ (conv _ _ _),wave_first_split hk]
    abel
  have he := g.solve hw hs
  rw [← show discreteResponse M k τ α = coeff (response k τ α (inverseAt M)) from rfl] at he
  rw [he,transfer_add,transfer_add,transfer_add,transfer_add,
    transfer_sum _ _ (fun i => waveJet τ k (i+2) (b (i+2)) (init Y (i+1))),
    g.constant_mode,g.velocity_mode,g.first_mode hk h₃₀ h₃₂,
    transfer_conv (discreteResponse.expansion g n) (ordinary_expansion k τ n),map_add]
  have heq (i : ℕ) := g.wave_mode (show 1 ≤ i+2 by omega) (b (i+2)) (init Y (i+1))
  simp only [heq]
  rfl

#print axioms Admissible.weak_wave_solve

end NonLocalLib.Application.H9Continue
