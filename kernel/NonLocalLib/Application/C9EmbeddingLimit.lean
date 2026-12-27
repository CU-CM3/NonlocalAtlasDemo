module

public import NonLocalLib.Application.C9EmbeddingRepresentation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Passing uniform weighted estimates to the entire graph completion
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C9.Embedding
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped FourierTransform RealInnerProductSpace ComplexConjugate SchwartzMap
open NonLocalLib.Kernel

variable {n : ℕ} {s a b c C t r : ℝ}
local notation "X" => Space n

open Scale Dirichlet Rotation
open C10.Inversion hiding riesz
open scoped ContDiff

variable {u f v : Space n → ℝ} {z w : Space n → ℂ} {p q : ℝ≥0∞}

open C10.Average

variable {U V W : Field n} {T : Field n →L[ℝ] Field n}


theorem lower {F : ℕ → X → ℝ} {B : ℕ → ℝ} (ha : 0 < a)
    (h : ∀ᵐ x, Tendsto (fun i => F i x) atTop (𝓝 (f x)))
    (hf : AEStronglyMeasurable f volume) (hi : ∀ i, InP a (F i))
    (hb : ∀ i, size a (F i) ≤ B i) (ht : Tendsto B atTop (𝓝 b)) :
    InP a f ∧ size a f ≤ b := by
  have hb' : 0 ≤ b := ge_of_tendsto ht (Eventually.of_forall fun i =>
    (size_nn _ _).trans (hb i))
  have he : eLpNorm f (ENNReal.ofReal a) volume ≤ ENNReal.ofReal b := by
    have hc : Tendsto ENNReal.ofReal (𝓝[>] b) (𝓝 (ENNReal.ofReal b)) :=
      ENNReal.continuous_ofReal.continuousWithinAt
    refine ge_of_tendsto hc ?_
    filter_upwards [self_mem_nhdsWithin] with c hc'
    refine Lp.eLpNorm_le_of_ae_tendsto ?_ (fun i => (hi i).aestronglyMeasurable) hf h
    filter_upwards [ht.eventually (gt_mem_nhds hc')] with i hi'
    have hu := ENNReal.ofReal_le_ofReal ((hb i).trans hi'.le)
    rwa [size,ENNReal.ofReal_toReal (hi i).eLpNorm_ne_top] at hu
  refine ⟨(memLp_iff_eLpNorm_of_ne_zero (ENNReal.ofReal_pos.mpr ha).ne').mpr
    (he.trans_lt ENNReal.ofReal_lt_top),?_⟩
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans_eq (ENNReal.toReal_ofReal hb')

variable [Fact (1 ≤ ENNReal.ofReal r)]

theorem graph_sequence {z : Graph n r} (h : XS s z) :
    ∃ Z : ℕ → Graph n r, (∀ i, Test s (Z i)) ∧ Tendsto Z atTop (𝓝 z) ∧
      ∀ᵐ x, Tendsto (fun i => (Z i).fst x) atTop (𝓝 (z.fst x)) := by
  obtain ⟨F,hF,hL⟩ := mem_closure_iff_seq_limit.mp h
  have hf : Tendsto (fun i => (F i).fst) atTop (𝓝 z.fst) :=
    ((WithLp.continuous_fst _ _ _).tendsto z).comp hL
  obtain ⟨σ,hσ,he⟩ := (tendstoInMeasure_of_tendsto_Lp hf).exists_seq_tendsto_ae
  exact ⟨F ∘ σ,fun i => hF _,hL.comp hσ.tendsto_atTop,he⟩

theorem pass_weight (ha : 0 < a) (hw : Measurable v)
    (hb : ∀ z : Graph n r, Test s z →
      InP a (fun x => v x * z.fst x) ∧ size a (fun x => v x * z.fst x) ≤ C * ‖z.snd‖)
    {z : Graph n r} (h : XS s z) :
    InP a (fun x => v x * z.fst x) ∧ size a (fun x => v x * z.fst x) ≤ C * ‖z.snd‖ := by
  obtain ⟨Z,hZ,ht,he⟩ := graph_sequence h
  have ht' : Tendsto (fun i => (Z i).snd) atTop (𝓝 z.snd) :=
    ((WithLp.continuous_snd _ _ _).tendsto z).comp ht
  refine lower (F:=fun i x => v x * (Z i).fst x) ha ?_
    (hw.aestronglyMeasurable.mul (Lp.memLp _).aestronglyMeasurable)
    (fun i => (hb (Z i) (hZ i)).1) (fun i => (hb (Z i) (hZ i)).2)
    (tendsto_const_nhds.mul ht'.norm)
  filter_upwards [he] with x hx
  exact tendsto_const_nhds.mul hx

end NonLocalLib.Application.C9.Embedding
