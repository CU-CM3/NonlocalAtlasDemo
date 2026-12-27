module

public import NonLocalLib.Application.B7FlowDifference
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# B7 · Strong continuity in the pivot space, including at the initial time
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.B7.Flow
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace
open ContinuousLinearMap

variable {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T : ℝ}

variable {m L M : ℝ} {J : V →L[ℝ] H} {A : Paths T V →L[ℝ] Paths T V}

variable {u d : Paths T V} {x : H}


theorem Primitive.cauchy (hu : Primitive J x u d) (hj : Function.Injective J)
    (hx : x ∈ closure (range J)) :
    UniformCauchySeqOn (sample J x d) atTop univ := by
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  obtain ⟨a,A⟩ := Metric.cauchySeq_iff.mp (smoothH_tendsto J hx).cauchySeq (ε/2) (by positivity)
  obtain ⟨b,B⟩ := Metric.cauchySeq_iff.mp (smooth_paths hj u).cauchySeq (ε/2) (by positivity)
  obtain ⟨c,C⟩ := Metric.cauchySeq_iff.mp (smooth_paths hj d).cauchySeq (ε/2) (by positivity)
  refine ⟨max a (max b c),fun n hn m hm t _ => ?_⟩
  have ha := A n (by omega) m (by omega)
  have hb := B n (by omega) m (by omega)
  have hc := C n (by omega) m (by omega)
  have h := hu.distance n m t
  simp only [dist_eq_norm] at ha hb hc ⊢
  nlinarith only [h,pow_le_pow_left₀ (norm_nonneg _) ha.le 2,
    pow_le_pow_left₀ (norm_nonneg _) hb.le 2,pow_le_pow_left₀ (norm_nonneg _) hc.le 2,hε]

omit [CompleteSpace V] in
theorem past_interval (u : Paths T V) {t : ℝ} (ht : 0 ≤ t) :
    past u t = ∫ r in (0:ℝ)..t, u r ∂clock T := by
  rw [intervalIntegral.integral_of_le ht,past]
  unfold clock
  rw [Measure.restrict_restrict measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Ioc]
  congr 2
  ext r
  simp only [mem_inter_iff,mem_Iic,mem_Ioc]
  tauto

omit [CompleteSpace V] in
theorem past_zero (u : Paths T V) : past u 0 = 0 := by
  rw [past_interval _ le_rfl,intervalIntegral.integral_same]

omit [CompleteSpace V] in
theorem past_cont (u : Paths T V) : ContinuousOn (past u) (Icc 0 T) :=
  ((path_int u).continuous_primitive 0).continuousOn.congr (fun _ ht => past_interval _ ht.1)

theorem sample_cont (J : V →L[ℝ] H) (x : H) (d : Paths T V) (n : ℕ) :
    ContinuousOn (sample J x d n) (Icc 0 T) :=
  J.continuous.comp_continuousOn ((resolvent J n).continuous.comp_continuousOn
    (continuousOn_const.add (past_cont d)))

theorem Primitive.trace (hu : Primitive J x u d) (hj : Function.Injective J)
    (hx : x ∈ closure (range J)) :
    ∃ U : ℝ → H, ContinuousOn U (Icc 0 T) ∧ U 0 = x ∧
      (∀ᵐ t ∂clock T, U t = J (u t)) := by
  have hc := hu.cauchy hj hx
  have he (t : ℝ) := cauchySeq_tendsto_of_complete (hc.cauchySeq (mem_univ t))
  choose U hU using he
  have hh : TendstoUniformlyOn (sample J x d) U atTop univ :=
    hc.tendstoUniformlyOn_of_tendsto (fun t _ => hU t)
  refine ⟨U,(hh.mono (subset_univ _)).continuousOn
    (Frequently.of_forall fun n => sample_cont J x d n),?_,?_⟩
  · apply tendsto_nhds_unique (hU 0)
    simpa only [sample,past_zero,add_zero,smoothH,comp_apply] using smoothH_tendsto J hx
  filter_upwards [hu] with t ht
  apply tendsto_nhds_unique (hU t)
  simpa only [sample,← ht,smooth,comp_apply,Function.comp_def] using
    (J.continuous.tendsto _).comp (smooth_tendsto hj (u t))

#print axioms Primitive.trace

end NonLocalLib.Application.B7.Flow
