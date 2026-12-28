module

public import NonLocalLib.Application.H7SideSpaceTime
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · An everywhere-defined accretive complex linear map has closed graph
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.Fifth
open NonLocalLib.Application.H7.OneSided
open Real Filter Topology Set MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate NNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {T U : E →ₗ[ℂ] E} {f g u v : E} {z w : ℂ} {K d θ α τ t R r φ : ℝ}

/-- Accretivity extends to the closure of the graph by continuity of the inner product. -/
theorem graph_accretive (hp : ∀ x, 0 ≤ (inner ℂ (T x) x).re)
    (p : E × E) (h : p ∈ T.graph.topologicalClosure) :
    0 ≤ (inner ℂ p.2 p.1).re := by
  let D := {q : E × E | 0 ≤ (inner ℂ q.2 q.1).re}
  have hc : IsClosed D := isClosed_le continuous_const
    (Complex.continuous_re.comp (continuous_snd.inner continuous_fst))
  have hg : (T.graph : Set (E × E)) ⊆ D := by
    intro q hq
    change 0 ≤ (inner ℂ q.2 q.1).re
    rw [(T.mem_graph_iff _).mp hq]
    exact hp _
  exact closure_minimal hg hc h

/-- A vertical vector in the closed graph would contradict accretivity on the
line through the graph point evaluated at its second component. -/
theorem vertical_zero (hp : ∀ x, 0 ≤ (inner ℂ (T x) x).re) {w : E}
    (h : ((0:E),w) ∈ T.graph.topologicalClosure) : w = 0 := by
  by_contra hn
  let a := ((inner ℂ (T w) w).re + 1) / ‖w‖^2
  have ha : a * ‖w‖^2 = (inner ℂ (T w) w).re + 1 :=
    div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hn))
  have hm : (w,T w) ∈ T.graph.topologicalClosure :=
    T.graph.le_topologicalClosure ((T.mem_graph_iff _).mpr rfl)
  have hh := graph_accretive hp _
    (T.graph.topologicalClosure.sub_mem hm (T.graph.topologicalClosure.smul_mem (a:ℂ) h))
  change 0 ≤ (inner ℂ (T w - (a:ℂ) • w) (w - (a:ℂ) • (0:E))).re at hh
  rw [smul_zero,sub_zero,inner_sub_left,inner_smul_left,inner_self_eq_norm_sq_to_K] at hh
  change 0 ≤ (inner ℂ (T w) w - conj (a:ℂ)*((‖w‖:ℂ)^2)).re at hh
  rw [Complex.conj_ofReal,← Complex.ofReal_pow,← Complex.ofReal_mul,Complex.sub_re,
    Complex.ofReal_re,ha] at hh
  linarith

theorem accretive_graph (hp : ∀ x, 0 ≤ (inner ℂ (T x) x).re) :
    IsClosed (T.graph : Set (E × E)) := by
  have hh : T.graph.topologicalClosure ≤ T.graph := by
    rintro ⟨x,y⟩ h
    have hm := T.graph.le_topologicalClosure
      ((T.mem_graph_iff (x,T x)).mpr rfl)
    have hc := T.graph.topologicalClosure.sub_mem h hm
    change (x-x,y-T x) ∈ T.graph.topologicalClosure at hc
    rw [sub_self] at hc
    exact (T.mem_graph_iff _).mpr (sub_eq_zero.mp (vertical_zero hp hc))
  rw [← le_antisymm hh T.graph.le_topologicalClosure]
  exact T.graph.isClosed_topologicalClosure

theorem sectorial_continuous [CompleteSpace E] (S : Sectorial T K) (hK : 0 < K) :
    Continuous T := by
  apply T.continuous_of_isClosed_graph
  apply accretive_graph
  intro x
  exact nonneg_of_mul_nonneg_right ((abs_nonneg _).trans (S x)) hK

#print axioms sectorial_continuous

end NonLocalLib.Application.H7.Fifth
