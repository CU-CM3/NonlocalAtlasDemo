module

public import NonLocalLib.Kernel.ModeExtraction
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Convergence of projections for unsplit multiple eigenvalues -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.VariationalSpectrum
open Filter Topology Set Module NormedSpace

open scoped RealInnerProductSpace ENNReal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Y Z : Type*} {k : ℕ} {a b : ℝ}
variable {F : ℕ → Form H Y} {G : Form H Z} {r : ℕ → ℝ}
variable {I : Type*} {v : ℕ → I → Y} {val : ℕ → I → ℝ}
variable [Fintype I] {E : Submodule ℝ H} [FiniteDimensional ℝ E]

theorem projection_formula {e : I → H} (ho : Orthonormal ℝ e)
    (he : ∀ i, e i ∈ E) (hd : finrank ℝ E = Fintype.card I) (x : H) :
    E.starProjection x = ∑ i, ⟪e i,x⟫ • e i := by
  let f : I → E := fun i => ⟨e i,he i⟩
  have hf : Orthonormal ℝ f :=
    ⟨fun i => ho.norm_eq_one i,fun _ _ hij => ho.inner_eq_zero hij⟩
  have hsp : ⊤ ≤ Submodule.span ℝ (range f) := by
    apply ge_of_eq
    apply Submodule.eq_of_le_of_finrank_eq le_top
    rw [finrank_span_eq_card hf.linearIndependent,finrank_top,hd]
  rw [Submodule.starProjection_apply,
    (OrthonormalBasis.mk hf hsp).orthogonalProjectionOnto_apply_eq_sum,Submodule.coe_sum]
  simp only [OrthonormalBasis.coe_mk,Submodule.coe_smul_of_tower,f]

theorem Converges.projection (V : Converges F G)
    (hm : ∀ i, ∀ᶠ n in atTop, Mode (F n) (val n i) (v n i))
    (hr : ∀ i, Tendsto (fun n => val n i) atTop (𝓝 b))
    (ho : ∀ᶠ n in atTop, Orthonormal ℝ (fun i => (F n).lift (v n i)))
    (he : ∀ u, Mode G b u → G.lift u ∈ E) (hd : finrank ℝ E = Fintype.card I)
    {x : ℕ → H} {y : H} (hx : Tendsto x atTop (𝓝 y)) :
    Tendsto (fun n => ∑ i, ⟪(F n).lift (v n i),x n⟫ • (F n).lift (v n i))
      atTop (𝓝 (E.starProjection y)) := by
  rw [tendsto_def]
  intro s hs
  change ∀ᶠ n in atTop, (∑ i, ⟪(F n).lift (v n i),x n⟫ • (F n).lift (v n i)) ∈ s
  by_contra h
  obtain ⟨φ,hφ,hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp h)
  obtain ⟨ψ,u,hψ,hu,hv⟩ := V.extract_block hm hr ho hφ
  have hz := hx.comp (hφ.comp hψ).tendsto_atTop
  have hl := tendsto_finsetSum (Finset.univ : Finset I) fun i _ =>
    (((hv i).2.inner (𝕜 := ℝ) hz).smul (hv i).2)
  rw [projection_formula hu (fun i => he _ (hv i).1) hd] at hs
  obtain ⟨n,hn⟩ := (hl.eventually hs).exists
  exact hbad (ψ n) hn

#print axioms projection_formula
#print axioms Converges.projection
end NonLocalLib.Kernel.VariationalSpectrum
