module

public import NonLocalLib.Kernel.OrderGap
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.Tactic.Linarith

/-!
# Extending positive-part contractions from a dense class of data

The ambient L¹ space includes equivalence classes modulo almost everywhere equality.
No pointwise representatives of the semigroup are required.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.ContractiveExtension

open MeasureTheory Set Filter Topology
open scoped NNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The usual L¹ ∩ L∞ data, as a subset of L¹. -/
def bounded (μ : Measure X) : Set (Lp ℝ 1 μ) := {u | MemLp u ⊤ μ}

theorem bounded_dense (μ : Measure X) : Dense (bounded μ) := by
  apply Dense.mono _ (Lp.simpleFunc.dense (μ := μ) (E := ℝ) (p := 1) ENNReal.one_ne_top)
  intro f hf
  let v : Lp.simpleFunc ℝ 1 μ := ⟨f,hf⟩
  exact MemLp.ae_eq (Lp.simpleFunc.toSimpleFunc_eq_toFun v) ((Lp.simpleFunc.toSimpleFunc v).memLp_top μ)

def directed (u v : Lp ℝ 1 μ) : ℝ := ‖Lp.posPart (u - v)‖

theorem integral (u v : Lp ℝ 1 μ) :
    directed u v = OrderGap.gap μ u v := by
  rw [directed, L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_posPart (u - v), Lp.coeFn_sub u v] with x hx h
  rw [hx, h, Real.norm_of_nonneg (le_max_right _ _)]

theorem split (u v : Lp ℝ 1 μ) :
    dist u v = directed u v + directed v u := by
  rw [integral, integral, ← OrderGap.sum (L1.integrable_coeFn u) (L1.integrable_coeFn v),
    dist_eq_norm, L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub u v] with x hx
  rw [hx, Real.norm_eq_abs]
  rfl

theorem ordered (u v : Lp ℝ 1 μ) : directed u v = 0 ↔ u ≤ v := by
  rw [integral, OrderGap.ordered (L1.integrable_coeFn u) (L1.integrable_coeFn v)]
  exact Lp.coeFn_le u v

theorem continuous_directed : Continuous (fun z : Lp ℝ 1 μ × Lp ℝ 1 μ => directed z.1 z.2) :=
  ((Lp.continuous_posPart (μ := μ) (p := 1)).comp
    (show Continuous (fun z : Lp ℝ 1 μ × Lp ℝ 1 μ => z.1 - z.2) from
      continuous_fst.sub continuous_snd)).norm

/-- Data on a dense subclass stable under the evolution. -/
structure Flow (D : Set (Lp ℝ 1 μ)) where
  dense : Dense D
  run : ℝ≥0 → D → D
  start : ∀ u, run 0 u = u
  compose : ∀ s t u, run (s + t) u = run s (run t u)
  contracts : ∀ t u v, directed (run t u).val (run t v).val ≤ directed u.val v.val

variable {D : Set (Lp ℝ 1 μ)}

namespace Flow

variable (T : Flow D)

def evolve (t : ℝ≥0) : Lp ℝ 1 μ → Lp ℝ 1 μ := T.dense.extend (fun u => (T.run t u).val)

include T in
theorem denseRange : DenseRange (fun u : D => u.val) := by
  change Dense (Set.range (Subtype.val : D → Lp ℝ 1 μ))
  rw [Subtype.range_val]
  exact T.dense

theorem restricted (t : ℝ≥0) :
    LipschitzWith 1 (fun u : D => (T.run t u).val) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [NNReal.coe_one, one_mul, Subtype.dist_eq, split, split]
  exact add_le_add (T.contracts t u v) (T.contracts t v u)

theorem lipschitz (t : ℝ≥0) : LipschitzWith 1 (T.evolve t) :=
  T.dense.lipschitzWith_extend (T.restricted t)

theorem agree (t : ℝ≥0) (u : D) : T.evolve t u.val = (T.run t u).val :=
  T.dense.extend_eq (T.restricted t).continuous u

theorem unique (t : ℝ≥0) {f : Lp ℝ 1 μ → Lp ℝ 1 μ} (hf : Continuous f)
    (h : ∀ u : D, f u.val = (T.run t u).val) : f = T.evolve t := by
  apply T.denseRange.equalizer hf (T.lipschitz t).continuous
  funext u
  exact (h u).trans (T.agree t u).symm

theorem zero (u : Lp ℝ 1 μ) : T.evolve 0 u = u := by
  have h : id = T.evolve 0 := T.unique 0 continuous_id (fun v => by rw [T.start]; rfl)
  exact congrFun h.symm u

theorem add (s t : ℝ≥0) (u : Lp ℝ 1 μ) :
    T.evolve (s + t) u = T.evolve s (T.evolve t u) := by
  have h : T.evolve s ∘ T.evolve t = T.evolve (s + t) := by
    apply T.unique _ ((T.lipschitz s).continuous.comp (T.lipschitz t).continuous)
    intro v
    rw [Function.comp_apply, T.agree, T.agree, T.compose]
  exact congrFun h.symm u

theorem contraction (t : ℝ≥0) (u v : Lp ℝ 1 μ) :
    directed (T.evolve t u) (T.evolve t v) ≤ directed u v := by
  obtain ⟨a,ha,ta⟩ := mem_closure_iff_seq_limit.mp (T.dense u)
  obtain ⟨b,hb,tb⟩ := mem_closure_iff_seq_limit.mp (T.dense v)
  have h := (T.lipschitz t).continuous
  have t₁ := (continuous_directed (μ := μ)).continuousAt.tendsto.comp
    ((h.continuousAt.tendsto.comp ta).prodMk_nhds (h.continuousAt.tendsto.comp tb))
  have t₂ := (continuous_directed (μ := μ)).continuousAt.tendsto.comp (ta.prodMk_nhds tb)
  refine le_of_tendsto_of_tendsto t₁ t₂ (Eventually.of_forall fun n => ?_)
  let x : D := ⟨a n,ha n⟩
  let y : D := ⟨b n,hb n⟩
  change directed (T.evolve t x.val) (T.evolve t y.val) ≤ directed x.val y.val
  rw [T.agree,T.agree]
  exact T.contracts t x y

theorem ordered_map (t : ℝ≥0) : Monotone (T.evolve t) := by
  intro u v huv
  rw [← ordered]
  exact le_antisymm ((T.contraction t u v).trans_eq ((ordered u v).mpr huv)) (norm_nonneg _)

theorem later {s t : ℝ≥0} (hst : s ≤ t) (u v : Lp ℝ 1 μ) :
    directed (T.evolve t u) (T.evolve t v) ≤ directed (T.evolve s u) (T.evolve s v) := by
  obtain ⟨r, rfl⟩ := exists_add_of_le hst
  rw [add_comm, T.add, T.add]
  exact T.contraction r _ _

theorem nonexpansive (t : ℝ≥0) (u v : Lp ℝ 1 μ) :
    dist (T.evolve t u) (T.evolve t v) ≤ dist u v := by
  simpa only [NNReal.coe_one, one_mul] using (T.lipschitz t).dist_le_mul u v

theorem uniform {u : Lp ℝ 1 μ} {v : ℕ → D}
    (hv : Tendsto (fun n => (v n).val) atTop (𝓝 u)) :
    TendstoUniformly (fun n t => (T.run t (v n)).val) (fun t => T.evolve t u) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hv ε hε] with n hn t
  rw [← T.agree,dist_comm]
  exact (T.nonexpansive t _ _).trans_lt hn

theorem time (h : ∀ v : D, Continuous (fun t => (T.run t v).val)) (u : Lp ℝ 1 μ) :
    Continuous (fun t => T.evolve t u) := by
  obtain ⟨v,hv,tv⟩ := mem_closure_iff_seq_limit.mp (T.dense u)
  let w : ℕ → D := fun n => ⟨v n,hv n⟩
  apply (T.uniform (v := w) tv).continuous
  exact (Eventually.of_forall (fun n => h (w n))).frequently

end Flow
end NonLocalLib.Kernel.ContractiveExtension
