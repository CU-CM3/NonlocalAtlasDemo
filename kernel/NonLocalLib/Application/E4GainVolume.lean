module

public import NonLocalLib.Application.E4GainAffine
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E4 · Change of variables with scalar Jacobian
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E4.Gain
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} {f g : X → ℝ} {w : Y → ℝ} {c A B : ℝ}
variable {T : X → X} {σ : Measure X}
structure Maps (T : X → X) (μ σ : Measure X) (c : ℝ) : Prop where
  pos : 0 < c
  emb : MeasurableEmbedding T
  push : MeasurePreserving T μ (ENNReal.ofReal c • σ)

theorem Maps.restrict (h : Maps T μ σ c) {S B : Set X} (hB : MeasurableSet B)
    (he : T ⁻¹' B = S) : Maps T (μ.restrict S) (σ.restrict B) c := by
  have ht := h.push.restrict_preimage hB
  rw [Measure.restrict_smul,he] at ht
  exact ⟨h.pos,h.emb,ht⟩

theorem Maps.square [SFinite μ] [SFinite σ] (h : Maps T μ σ c) :
    Maps (Prod.map T T) (μ.prod μ) (σ.prod σ) (c*c) := by
  have ht := h.push.prod h.push
  rw [Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,← ENNReal.ofReal_mul h.pos.le] at ht
  exact ⟨mul_pos h.pos h.pos,h.emb.prodMap h.emb,ht⟩

theorem Maps.int (h : Maps T μ σ c) (hf : Integrable f σ) :
    Integrable (fun x => f (T x)) μ :=
  h.push.integrable_comp_of_integrable (hf.smul_measure ENNReal.ofReal_ne_top)

theorem Maps.eval (h : Maps T μ σ c) (f : X → ℝ) :
    (∫ x, f (T x) ∂μ) = c*∫ y, f y ∂σ := by
  rw [h.push.integral_comp h.emb,integral_smul_measure,ENNReal.toReal_ofReal h.pos.le,smul_eq_mul]

theorem Maps.ae (h : Maps T μ σ c) {P : X → Prop} (hp : ∀ᵐ x ∂σ, P x) :
    ∀ᵐ x ∂μ, P (T x) := h.push.quasiMeasurePreserving.ae ((Measure.ae_smul_measure_le _) hp)

end NonLocalLib.Application.E4.Gain
