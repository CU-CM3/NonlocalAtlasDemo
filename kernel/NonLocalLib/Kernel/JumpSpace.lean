module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Hilbert space of square-integrable projected jumps

Pair each L² field with the scalar two-point field obtained by applying
a prescribed bond functional to its difference. The graph is closed:
an L²-convergent sequence has a common subsequence with almost-everywhere
convergence of the edge field and of the displacement at both endpoints.
This argument needs no integrability of the edge coefficient itself.
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology RealInnerProductSpace

noncomputable section

namespace NonLocalLib.Kernel.JumpSpace

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev Ambient (μ : Measure X) (E : Type*) [NormedAddCommGroup E] :=
  WithLp 2 (Lp E 2 μ × Lp ℝ 2 (μ.prod μ))

/-- The vector coefficient can include a square root of a scalar weight. -/
def jump (a : X × X → E) (u : X → E) (p : X × X) := ⟪u p.1 - u p.2, a p⟫

variable {μ : Measure X}

theorem endpoints {P : X → Prop} (h : ∀ᵐ x ∂μ, P x) :
    ∀ᵐ p ∂μ.prod μ, P p.1 ∧ P p.2 :=
  (Measure.quasiMeasurePreserving_fst.ae h).and (Measure.quasiMeasurePreserving_snd.ae h)

def graph (μ : Measure X) (a : X × X → E) :
    Submodule ℝ (Ambient μ E) where
  carrier := {z | ∀ᵐ p ∂μ.prod μ, z.snd p = jump a z.fst p}
  zero_mem' := by
    change ∀ᵐ p ∂μ.prod μ, (0 : Lp ℝ 2 (μ.prod μ)) p = jump a (0 : Lp E 2 μ) p
    filter_upwards [Lp.coeFn_zero ℝ 2 (μ.prod μ), endpoints (Lp.coeFn_zero E 2 μ)]
      with p hp hx
    rw [hp, jump, hx.1, hx.2]
    simp
  add_mem' := by
    intro z w hz hw
    change ∀ᵐ p ∂μ.prod μ, (z.snd + w.snd) p = jump a ((z.fst + w.fst) : Lp E 2 μ) p
    filter_upwards [hz, hw, Lp.coeFn_add z.snd w.snd,
      endpoints (Lp.coeFn_add z.fst w.fst)] with p hz' hw' hp hx
    rw [hp, Pi.add_apply, hz', hw', jump, jump, jump, hx.1, hx.2,
      Pi.add_apply, Pi.add_apply, add_sub_add_comm, inner_add_left]
  smul_mem' := by
    intro r z hz
    change ∀ᵐ p ∂μ.prod μ, (r • z.snd) p = jump a ((r • z.fst) : Lp E 2 μ) p
    filter_upwards [hz, Lp.coeFn_smul r z.snd,
      endpoints (Lp.coeFn_smul r z.fst)] with p hz' hp hx
    rw [hp, Pi.smul_apply, hz', jump, jump, hx.1, hx.2, Pi.smul_apply, Pi.smul_apply,
      ← smul_sub, real_inner_smul_left, smul_eq_mul]

theorem graph_closed (μ : Measure X) (a : X × X → E) :
    IsClosed (graph μ a : Set (Ambient μ E)) := by
  apply IsSeqClosed.isClosed
  intro z w hm hz
  have h₁ : Tendsto (fun n => (z n).fst) atTop (𝓝 w.fst) :=
    ((WithLp.continuous_fst 2 _ _).tendsto w).comp hz
  have h₂ : Tendsto (fun n => (z n).snd) atTop (𝓝 w.snd) :=
    ((WithLp.continuous_snd 2 _ _).tendsto w).comp hz
  obtain ⟨m, hm', hm₁⟩ := (tendstoInMeasure_of_tendsto_Lp h₁).exists_seq_tendsto_ae
  obtain ⟨l, hl, hl₂⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (h₂.comp hm'.tendsto_atTop)).exists_seq_tendsto_ae
  have hgraph : ∀ᵐ p ∂μ.prod μ, ∀ n, (z n).snd p = jump a (z n).fst p :=
    ae_all_iff.mpr fun n => hm n
  change ∀ᵐ p ∂μ.prod μ, w.snd p = jump a w.fst p
  filter_upwards [endpoints hm₁, hl₂, hgraph] with p hu hv hg
  have hj : Tendsto (fun i => jump a (z (m (l i))).fst p) atTop (𝓝 (jump a w.fst p)) :=
    ((hu.1.sub hu.2).inner tendsto_const_nhds).comp hl.tendsto_atTop
  apply tendsto_nhds_unique hv
  exact hj.congr (fun i => (hg (m (l i))).symm)

instance complete_graph [CompleteSpace E] (a : X × X → E) : CompleteSpace (graph μ a) := by
  let _ : IsClosed (graph μ a : Set (Ambient μ E)) := graph_closed μ a
  exact IsClosed.completeSpace_coe

theorem field_iff (a : X × X → E) (u : Lp E 2 μ) :
    MemLp (jump a u) 2 (μ.prod μ) ↔
      ∃! q : Lp ℝ 2 (μ.prod μ), WithLp.toLp 2 (u,q) ∈ graph μ a := by
  constructor
  · intro h
    refine ⟨h.toLp _, h.coeFn_toLp, ?_⟩
    intro q hq
    apply Lp.ext
    exact (show (q : X × X → ℝ) =ᵐ[μ.prod μ] jump a u from hq).trans h.coeFn_toLp.symm
  · rintro ⟨q,hq,_⟩
    have he : (q : X × X → ℝ) =ᵐ[μ.prod μ] jump a u := hq
    exact (memLp_congr_ae he).mp (Lp.memLp q)

theorem graph_norm (a : X × X → E) (z : graph μ a) :
    ‖z‖ ^ 2 = ‖z.val.fst‖ ^ 2 + ∫ p, jump a z.val.fst p ^ 2 ∂μ.prod μ := by
  change ‖z.val‖ ^ 2 = _
  rw [WithLp.prod_norm_sq_eq_of_L2, ← real_inner_self_eq_norm_sq z.val.snd, L2.inner_def]
  congr 1
  have hz : ∀ᵐ p ∂μ.prod μ, z.val.snd p = jump a z.val.fst p := z.property
  apply integral_congr_ae
  filter_upwards [hz] with p hp
  rw [hp, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

end NonLocalLib.Kernel.JumpSpace
