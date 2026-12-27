module

public import NonLocalLib.Application.P10StateTime
public import NonLocalLib.Application.P10StateMatrix
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weak convergence is preserved by the actual forces in space-time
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


theorem bounded_pairing {f : ℕ → V →L[ℝ] ℝ} [CompleteSpace V]
    (h : ∀ v, ∃ a : ℝ, Tendsto (fun n => f n v) atTop (𝓝 a)) :
    ∃ C : ℝ, ∀ n, ‖f n‖ ≤ C := by
  apply banach_steinhaus (g := f)
  intro v
  obtain ⟨a,ha⟩ := h v
  obtain ⟨c,hc⟩ := (Metric.isBounded_range_of_tendsto _ ha).exists_norm_le
  exact ⟨c,fun n => hc _ (mem_range_self n)⟩

theorem shift_pairing {f : ℕ → V →L[ℝ] ℝ} {a b : ℕ → V} {l : ℝ}
    (hf : ∃ C : ℝ, ∀ n, ‖f n‖ ≤ C) (h : Tendsto (fun n => a n - b n) atTop (𝓝 0))
    (hb : Tendsto (fun n => f n (b n)) atTop (𝓝 l)) :
    Tendsto (fun n => f n (a n)) atTop (𝓝 l) := by
  obtain ⟨c,hc⟩ := hf
  have ht : Tendsto (fun n => f n (a n - b n)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n => (f n).le_of_opNorm_le (hc n) _)
    simpa only [norm_zero,mul_zero] using h.norm.const_mul c
  simpa only [map_sub,sub_add_cancel,zero_add] using ht.add hb

theorem HasLift.vector (ht : HasLift T) (I : Type*) [Fintype I] : HasLift (T.vector I) := by
  obtain ⟨l,hl⟩ := ht
  exact ⟨component I l,fun n v => funext fun i => hl n (v i)⟩

theorem Tests.bounded [CompleteSpace V'] {a : ℕ → V} {u : Z}
    (h : Tests D a u) (ht : HasLift T) : ∃ C : ℝ, ∀ n, ‖D.bulk (a n)‖ ≤ C := by
  obtain ⟨l,hl⟩ := ht
  apply bounded_pairing
  intro v
  exact ⟨D.limit u (l v),(h (l v)).congr' (Eventually.of_forall fun n => by rw [hl])⟩

theorem InTime.bounded [CompleteSpace V'] {a : ℕ → Lp V p δ} {u : Lp Z p δ}
    (h : InTime D q a u) (ht : HasLift T) :
    ∃ C : ℝ, ∀ n, ‖D.bulk.lpPairing δ p q (a n)‖ ≤ C := by
  obtain ⟨l,hl⟩ := ht
  apply bounded_pairing
  intro v
  refine ⟨_, (h (l.compLpL q δ v)).congr' (Eventually.of_forall fun n => ?_)⟩
  apply congrArg (D.bulk.lpPairing δ p q (a n))
  apply Lp.ext
  filter_upwards [(T.sample n).coeFn_compLpL (l.compLpL q δ v),
    l.coeFn_compLpL v] with t hx hy
  rw [hx,hy,hl]

theorem Entry.time_transfer [CompleteSpace V'] [CompleteSpace Z] (A : Entry D)
    (hq : q ≠ ∞) (ht : HasLift T) {a : ℕ → Lp V p δ} {u : Lp Z p δ}
    (h : InTime D q a u) :
    InTime D q (fun n => (A.direct.micro n).compLpL p δ (a n))
      (A.direct.effective.compLpL p δ u) := by
  intro z
  have he : D.limit.lpPairing δ p q (A.direct.effective.compLpL p δ u) z =
      D.limit.lpPairing δ p q u (A.dual.regular.compLpL q δ z) := by
    rw [ContinuousLinearMap.lpPairing_eq_integral,ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [A.direct.effective.coeFn_compLpL u,A.dual.regular.coeFn_compLpL z]
      with t hx hy
    rw [hx,hy,A.limit_adjoint]
  rw [he]
  have hl := shift_pairing (h.bounded ht) (A.dual.time_strong hq z)
    (h (A.dual.regular.compLpL q δ z))
  refine hl.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  rw [ContinuousLinearMap.lpPairing_eq_integral,ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [(A.dual.micro n).coeFn_compLpL ((T.sample n).compLpL q δ z),
    (A.direct.micro n).coeFn_compLpL (a n)] with t hx hy
  rw [hx,hy,A.adjoint]

end NonLocalLib.Application.P10.Periodic.State
