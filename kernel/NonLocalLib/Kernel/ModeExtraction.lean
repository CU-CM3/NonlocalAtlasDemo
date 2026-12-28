module

public import NonLocalLib.Kernel.ModeVariation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Simultaneous extraction in a spectral block -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.VariationalSpectrum
open Filter Topology Set Module NormedSpace

open scoped RealInnerProductSpace ENNReal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Y Z : Type*} {k : ℕ} {a b : ℝ}
variable {F : ℕ → Form H Y} {G : Form H Z} {r : ℕ → ℝ}
variable {I : Type*} {v : ℕ → I → Y} {val : ℕ → I → ℝ}

theorem Converges.extract_finite (V : Converges F G)
    (hm : ∀ i, ∀ᶠ n in atTop, Mode (F n) (val n i) (v n i))
    (hr : ∀ i, Tendsto (fun n => val n i) atTop (𝓝 b)) (s : Finset I)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ i ∈ s, ∃ u : Z, Mode G b u ∧
      Tendsto (fun n => (F (φ (ψ n))).lift (v (φ (ψ n)) i)) atTop (𝓝 (G.lift u)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨id,strictMono_id,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨χ,hχ,h⟩ := ih
    have ht := (hφ.comp hχ).tendsto_atTop
    obtain ⟨u,ψ,hψ,hu,he⟩ := V.mode_compact (hφ.comp hχ) (fun n => v (φ (χ n)) i)
      (ht.eventually (hm i)) ((hr i).comp ht)
    refine ⟨χ ∘ ψ,hχ.comp hψ,fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact ⟨u,hu,he⟩
    · obtain ⟨z,hz,hc⟩ := h j hj
      exact ⟨z,hz,hc.comp hψ.tendsto_atTop⟩

theorem Converges.extract_block [Fintype I] (V : Converges F G)
    (hm : ∀ i, ∀ᶠ n in atTop, Mode (F n) (val n i) (v n i))
    (hr : ∀ i, Tendsto (fun n => val n i) atTop (𝓝 b))
    (ho : ∀ᶠ n in atTop, Orthonormal ℝ (fun i => (F n).lift (v n i)))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ∃ (ψ : ℕ → ℕ) (u : I → Z), StrictMono ψ ∧ Orthonormal ℝ (G.lift ∘ u) ∧
      ∀ i, Mode G b (u i) ∧
        Tendsto (fun n => (F (φ (ψ n))).lift (v (φ (ψ n)) i)) atTop (𝓝 (G.lift (u i))) := by
  obtain ⟨ψ,hψ,h⟩ := V.extract_finite hm hr Finset.univ hφ
  choose u hu he using fun i => h i (Finset.mem_univ i)
  refine ⟨ψ,u,hψ,⟨fun i => (hu i).unit,fun i j hij => ?_⟩,fun i => ⟨hu i,he i⟩⟩
  exact tendsto_nhds_unique ((he i).inner (he j)) (tendsto_const_nhds.congr'
    (((hφ.comp hψ).tendsto_atTop.eventually ho).mono fun _ h => (h.inner_eq_zero hij).symm))

#print axioms Converges.extract_finite
#print axioms Converges.extract_block
end NonLocalLib.Kernel.VariationalSpectrum
