module

public import NonLocalLib.Kernel.RayleighLevel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Limits on changing trial spaces and the lower spectral bound -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.VariationalSpectrum
open Filter Topology Set Module NormedSpace

open scoped RealInnerProductSpace ENNReal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Y Z : Type*} {k : ℕ} {a b : ℝ}
variable {F : ℕ → Form H Y} {G : Form H Z} {r : ℕ → ℝ}

/-- The topology is that of the lifted vectors. Compactness is only
needed on unit vectors at bounded energy. -/
structure Converges (F : ℕ → Form H Y) (G : Form H Z) : Prop where
  lower : ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (v : ℕ → Y) (u : Z),
    Tendsto (fun n => (F (φ n)).lift (v n)) atTop (𝓝 (G.lift u)) →
    G.cost u ≤ liminf (fun n => (F (φ n)).cost (v n)) atTop
  recovery : ∀ u : Z, ∃ v : ℕ → Y,
    Tendsto (fun n => (F n).lift (v n)) atTop (𝓝 (G.lift u)) ∧
    limsup (fun n => (F n).cost (v n)) atTop ≤ G.cost u
  compact : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ (v : ℕ → Y) (C : ℝ),
    (∀ᶠ n in atTop, ‖(F (φ n)).lift (v n)‖ = 1 ∧
      (F (φ n)).cost (v n) ≤ ENNReal.ofReal C) →
    ∃ (u : Z) (ψ : ℕ → ℕ), StrictMono ψ ∧
      Tendsto (fun n => (F (φ (ψ n))).lift (v (ψ n))) atTop (𝓝 (G.lift u))

omit [InnerProductSpace ℝ H] in
theorem unit_limit {v : ℕ → H} {u : H} (ht : Tendsto v atTop (𝓝 u))
    (hn : ∀ᶠ n in atTop, ‖v n‖ = 1) : ‖u‖ = 1 :=
  tendsto_nhds_unique ht.norm (tendsto_const_nhds.congr' (hn.mono fun _ h => h.symm))

theorem Converges.from_below (V : Converges F G) (B : Level G k b)
    (hA : ∀ᶠ n in atTop, Nonempty (Level (F n) k (r n))) {c : ℝ} (hc : c < b) :
    ∀ᶠ n in atTop, c < r n := by
  by_contra he
  have hf : ∃ᶠ n in atTop, r n ≤ c := by
    simpa only [not_lt] using (show ∃ᶠ n in atTop, ¬ c < r n from not_eventually.mp he)
  obtain ⟨φ,hφ,hn⟩ := extraction_of_frequently_atTop (hf.and_eventually hA)
  let A := fun n => Classical.choice (hn n).2
  choose v hv _ he' ho using fun n => (A n).witness B
  have bound (n : ℕ) : (F (φ n)).cost (v n) ≤ ENNReal.ofReal c :=
    (he' n).trans (ENNReal.ofReal_le_ofReal (hn n).1)
  obtain ⟨u,ψ,hψ,ht⟩ := V.compact φ hφ v c (Eventually.of_forall fun n => ⟨hv n,bound n⟩)
  have hy := unit_limit ht (Eventually.of_forall fun n => hv (ψ n))
  have hu : G.lift u ∈ B.lowᗮ :=
    B.low.isClosed_orthogonal.mem_of_tendsto ht (Eventually.of_forall fun n => ho (ψ n))
  have hl := B.lower _ hu hy u
  rw [real_inner_self_eq_norm_sq,hy,one_pow,one_pow,mul_one] at hl
  have ha := V.lower (φ ∘ ψ) (hφ.comp hψ) (v ∘ ψ) u ht
  apply (not_le_of_gt hc)
  exact (ENNReal.ofReal_le_ofReal_iff ((A 0).nonneg.trans (hn 0).1)).mp
    (hl.trans (ha.trans (liminf_le_liminf (u := fun _ => ENNReal.ofReal c)
      (Eventually.of_forall fun n => bound (ψ n)) |>.trans_eq (liminf_const _))))

#print axioms Converges.from_below
end NonLocalLib.Kernel.VariationalSpectrum
