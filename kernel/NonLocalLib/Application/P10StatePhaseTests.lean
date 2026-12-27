module

public import NonLocalLib.Application.P10StateDuhamel
public import NonLocalLib.Application.P10StateBlock
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Loading the velocity equation and testing displacement
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P10.Periodic.State
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

variable {V U Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

variable {V' U' Z' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V']
  [NormedAddCommGroup U'] [NormedSpace ℝ U'] [NormedAddCommGroup Z'] [NormedSpace ℝ Z']

variable {R : Bridge U V Z} {T : Bridge U' V' Z'} {D : Pairing R T}
  {δ : Measure ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]

open NonLocalLib.Kernel.LinearEvolution NonLocalLib.Kernel.SecondOrder
variable {t : ℝ}
local notation "τ" => Measure.restrict (volume : Measure ℝ) (Icc 0 t)


def inject (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] : V →L[ℝ] V × V :=
  (0 : V →L[ℝ] V).prod (ContinuousLinearMap.id ℝ V)

theorem cross_inject (B : V →L[ℝ] V' →L[ℝ] ℝ) (x : V) (w : V' × V') :
    cross B (inject V x) w = B x w.1 := by
  change B 0 w.2 + B x w.1 = _
  rw [map_zero,clm_zero,zero_add]

theorem InTime.phase {a : ℕ → Lp V p τ} {u : Lp Z p τ} (h : InTime D q a u) :
    InTime D.phase q (fun n => (inject V).compLpL p τ (a n)) ((inject Z).compLpL p τ u) := by
  apply inTime_iff.mpr
  intro z
  let g := ContinuousLinearMap.fst ℝ U' U'
  let w := g.compLpL q τ z
  have hw : ⇑w =ᵐ[τ] fun r => (z r).1 := g.coeFn_compLpL z
  have h₁ : (∫ r in Icc 0 t, D.phase.limit ((inject Z).compLpL p τ u r) (z r)) =
      ∫ r in Icc 0 t, D.limit (u r) (w r) := by
    apply integral_congr_ae
    filter_upwards [(inject Z).coeFn_compLpL u,hw] with r hr hwr
    rw [hr,hwr]
    exact cross_inject D.limit _ _
  rw [h₁]
  refine (inTime_iff.mp h w).congr' (Eventually.of_forall fun n => ?_)
  apply integral_congr_ae
  filter_upwards [(inject V).coeFn_compLpL (a n),hw] with r hr hwr
  rw [hr,hwr]
  exact (cross_inject D.bulk (a n r) (T.phase.sample n (z r))).symm

theorem WeakPath.position {a : ℕ → ℝ → V × V} {u : ℝ → Z × Z}
    (h : WeakPath D.phase t a u) :
    WeakPath D t (fun n r => (a n r).1) (fun r => (u r).1) := by
  refine ⟨fun n => (h.physical n).fst,h.limit.fst,fun s hs => (h.tests s hs).position,?_⟩
  obtain ⟨c,hc⟩ := h.uniform
  refine ⟨c,fun n s hs => ContinuousLinearMap.opNorm_le_bound _
    ((norm_nonneg _).trans (hc n s hs)) ?_⟩
  intro z
  have hz := (D.phase.bulk (a n s)).le_of_opNorm_le (hc n s hs) (0,z)
  change ‖D.bulk (a n s).1 z + D.bulk (a n s).2 0‖ ≤ c * ‖((0:V'),z)‖ at hz
  simpa only [map_zero,add_zero,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)] using hz

theorem WeakPath.same {a a' : ℕ → ℝ → V} {u u' : ℝ → Z} (h : WeakPath D t a u)
    (ha : ∀ n, EqOn (a' n) (a n) (Icc 0 t)) (hu : EqOn u' u (Icc 0 t)) :
    WeakPath D t a' u' := by
  obtain ⟨c,hc⟩ := h.uniform
  refine ⟨fun n => (h.physical n).congr (ha n),h.limit.congr hu,?_,c,?_⟩
  · intro s hs
    rw [hu hs]
    have e : (fun n => a' n s) = fun n => a n s := funext fun n => ha n hs
    rw [e]
    exact h.tests _ hs
  · intro n s hs
    rw [ha n hs]
    exact hc _ _ hs

theorem WeakPath.in_time {a : ℕ → ℝ → V} {u : ℝ → Z} (h : WeakPath D t a u)
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q] :
    InTime D q (fun n => (path_mem (h.physical n) p).toLp _) ((path_mem h.limit p).toLp _) := by
  apply inTime_iff.mpr
  intro z
  have he : (∫ r in Icc 0 t, D.limit ((path_mem h.limit p).toLp _ r) (z r)) =
      ∫ r in Icc 0 t, D.limit (u r) (z r) := by
    apply integral_congr_ae
    filter_upwards [(path_mem h.limit p).coeFn_toLp] with r hr
    rw [hr]
  rw [he]
  refine (h.time z).congr' (Eventually.of_forall fun n => ?_)
  apply integral_congr_ae
  filter_upwards [(path_mem (h.physical n) p).coeFn_toLp] with r hr
  rw [hr]

end NonLocalLib.Application.P10.Periodic.State
