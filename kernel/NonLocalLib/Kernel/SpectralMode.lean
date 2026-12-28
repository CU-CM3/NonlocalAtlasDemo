module

public import NonLocalLib.Kernel.SpectralMinMax
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Spectral modes and compactness at a limiting eigenvalue -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.VariationalSpectrum
open Filter Topology Set Module NormedSpace

open scoped RealInnerProductSpace ENNReal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Y Z : Type*} {k : ℕ} {a b : ℝ}
variable {F : ℕ → Form H Y} {G : Form H Z} {r : ℕ → ℝ}

/-- Unit energy minimizer under the constraint that its own component
equals one. The comparison is a consequence of the eigen-equation for
a positive quadratic form. -/
structure Mode (F : Form H Y) (a : ℝ) (v : Y) : Prop where
  unit : ‖F.lift v‖ = 1
  value : F.cost v = ENNReal.ofReal a
  component : ∀ y, ENNReal.ofReal (a * ⟪F.lift y,F.lift v⟫^2) ≤ F.cost y

theorem Converges.mode_limit (V : Converges F G)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (v : ℕ → Y) (u : Z)
    (hm : ∀ᶠ n in atTop, Mode (F (φ n)) (r n) (v n))
    (hr : Tendsto r atTop (𝓝 b))
    (ht : Tendsto (fun n => (F (φ n)).lift (v n)) atTop (𝓝 (G.lift u))) :
    Mode G b u := by
  have h₁ := unit_limit ht (hm.mono fun _ h => h.unit)
  have h₂ := bound_from_recovery V hφ ht hr (hm.mono fun _ h => h.component)
  refine ⟨h₁,le_antisymm ?_ ?_,h₂⟩
  · exact (V.lower φ hφ v u ht).trans_eq
      ((ENNReal.tendsto_ofReal hr).congr' (hm.mono fun _ h => h.value.symm)).liminf_eq
  · simpa only [real_inner_self_eq_norm_sq,h₁,one_pow,mul_one] using h₂ u

theorem Converges.mode_compact (V : Converges F G)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (v : ℕ → Y)
    (hm : ∀ᶠ n in atTop, Mode (F (φ n)) (r n) (v n)) (hr : Tendsto r atTop (𝓝 b)) :
    ∃ (u : Z) (ψ : ℕ → ℕ), StrictMono ψ ∧ Mode G b u ∧
      Tendsto (fun n => (F (φ (ψ n))).lift (v (ψ n))) atTop (𝓝 (G.lift u)) := by
  have ht := hr.eventually (gt_mem_nhds (show b < b+1 by linarith))
  obtain ⟨u,ψ,hψ,hv⟩ := V.compact φ hφ v (b+1) ((hm.and ht).mono fun n hn =>
    ⟨hn.1.unit,hn.1.value.trans_le (ENNReal.ofReal_le_ofReal hn.2.le)⟩)
  have h := hψ.tendsto_atTop
  exact ⟨u,ψ,hψ,V.mode_limit (hφ.comp hψ) (v ∘ ψ) u (h.eventually hm) (hr.comp h) hv,hv⟩

#print axioms Converges.mode_limit
#print axioms Converges.mode_compact
end NonLocalLib.Kernel.VariationalSpectrum
