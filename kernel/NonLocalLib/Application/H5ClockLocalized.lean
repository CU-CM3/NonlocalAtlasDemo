module

public import NonLocalLib.Application.H5ClockOffsets
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H5 · Local approximation with a continuous drift
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {D : Set (Phase X)} {L : Family X} {f : Payoff X} {C s t : ℝ}

open ProbabilityTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω U : Type*} [mΩ : MeasurableSpace Ω] [mU : MeasurableSpace U]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Frozen X} {π : (X × ℝ) →L[ℝ] H} {r a : ℝ≥0} {m i : ℕ}
    {z : X × ℝ} {P : Measure (Path X)} {B R δ ε c : ℝ}
variable {M J : X × ℝ → Measure (X × ℝ)} {du : Measure ℝ≥0}
variable {V : Type*} [MeasurableSpace V] {ν : Measure V}
    {n p : ℕ} {e : Axes H n}
    {v : X × ℝ → X × ℝ} {σ : X × ℝ → Fin p → X × ℝ}
    {q : X × ℝ → V → X × ℝ}

variable {G : X × ℝ → H}

omit [MeasurableSpace X] [BorelSpace X] [NormedSpace ℝ X] [CompleteSpace H] [InnerProductSpace ℝ H] in
theorem ball_bound (h : Continuous G) (R : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖x‖ ≤ R → ‖G x‖ ≤ B := by
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : X × ℝ) R).exists_bound_of_continuousOn h.continuousOn
  exact ⟨max B 0,le_max_right ..,fun x hx =>
    (hB x (by simpa using hx)).trans (le_max_left ..)⟩

omit [MeasurableSpace X] [BorelSpace X] [NormedSpace ℝ X] [CompleteSpace H] [InnerProductSpace ℝ H] in
theorem ball_drift (h : Continuous G) (R : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R →
      ‖G x-G y‖ ≤ ε + C*‖x-y‖ := by
  obtain ⟨B,hB,hb⟩ := ball_bound h R
  obtain ⟨η,hη,hc⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0 : X × ℝ) R).uniformContinuousOn_of_continuous h.continuousOn) ε he
  refine ⟨2*B/η,by positivity,?_⟩
  intro x y hx hy
  by_cases hxy : dist x y < η
  · rw [← dist_eq_norm]
    exact (hc x (by simpa using hx) y (by simpa using hy) hxy).le.trans
      (le_add_of_nonneg_right (by positivity))
  have ht := le_of_not_gt hxy
  rw [dist_eq_norm] at ht
  refine (norm_sub_le _ _).trans ((add_le_add (hb x hx) (hb y hy)).trans ?_)
  have hh := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2*B/η)
  rw [div_mul_cancel₀ _ hη.ne'] at hh
  linarith

omit [CompleteSpace H] in
theorem prefix_continuous (h : Continuous (fun x => π (v x)))
    (hR : 0 < R) (m i : ℕ) {f : ℝ → X × ℝ} (hf : Measurable f) :
    IntegrableOn (fun s => π (v (radial R (f s)))) (prefixCell m i) := by
  obtain ⟨B,_,hb⟩ := ball_bound h R
  have hm := (h.comp (radial_continuous hR)).comp_stronglyMeasurable hf.stronglyMeasurable
  unfold prefixCell
  exact (integrable_const B).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun _ => hb _ (radial_bound hR _))

#print axioms ball_bound
#print axioms ball_drift
#print axioms prefix_continuous

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {D : Set (Phase X)} {L : Family X} {f : Payoff X} {C s t : ℝ}

open ProbabilityTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω U : Type*} [mΩ : MeasurableSpace Ω] [mU : MeasurableSpace U]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Frozen X} {π : (X × ℝ) →L[ℝ] H} {r a : ℝ≥0} {m i : ℕ}
    {z : X × ℝ} {P : Measure (Path X)} {B R δ ε c : ℝ}
variable {M J : X × ℝ → Measure (X × ℝ)} {du : Measure ℝ≥0}
variable {V : Type*} [MeasurableSpace V] {ν : Measure V}
    {n p : ℕ} {e : Axes H n}
    {v : X × ℝ → X × ℝ} {σ : X × ℝ → Fin p → X × ℝ}
    {q : X × ℝ → V → X × ℝ}

omit [CompleteSpace H] in
theorem drift_prefix (hv : Continuous (fun x => π (v x))) (hR : 0 < R)
    (he : 0 < ε) (hC : 0 ≤ C)
    (hc : ∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R →
      ‖π (v x)-π (v y)‖ ≤ ε+C*‖x-y‖)
    (hi : i ≤ m) (r : ℝ≥0) (Y : Path X) :
    ‖prefixMean π v R r m i (preJump r Y) - prefixMean π v R r m i (startStep r m Y)‖ ≤
      (r:ℝ)*ε + r*C*averageGap R r m Y := by
  let f := fun s => ε + C*weightError R r m Y s
  have ht : IntegrableOn (weightError R r m Y) (Ioc 0 1) := integrable_weight hR r m Y
  have hf : IntegrableOn f (Ioc 0 1) :=
    (integrable_const _).add (ht.const_mul C)
  have hn := setIntegral_mono_set hf
    (Eventually.of_forall fun s => add_nonneg he.le
      (mul_nonneg hC (weight_range hR r m Y s).1))
    (Eventually.of_forall (show ∀ s, s ∈ prefixCell m i → s ∈ Ioc (0:ℝ) 1 from
      fun _ hs => prefixCell_sub hi hs))
  have ha : (∫ s in Ioc (0:ℝ) 1, f s) = ε+C*averageGap R r m Y := by
    unfold f
    rw [integral_add (integrable_const _) (ht.const_mul C),integral_const_mul,
      setIntegral_const]
    simp [Real.volume_real_Ioc,averageGap,unitSpan]
  rw [ha] at hn
  rw [prefixMean,prefixMean,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (NNReal.coe_nonneg r),
    ← integral_sub (prefix_continuous hv hR m i (preJump_time r Y))
      (prefix_continuous hv hR m i (startStep_time r m Y)),mul_assoc,← mul_add]
  apply mul_le_mul_of_nonneg_left _ r.2
  refine le_trans (norm_integral_le_of_norm_le (hf.mono_set (prefixCell_sub hi)) ?_) hn
  filter_upwards with s
  exact (hc _ _ (radial_bound hR _) (radial_bound hR _)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (sq_nonneg _)) hC))

#print axioms drift_prefix

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {D : Set (Phase X)} {L : Family X} {f : Payoff X} {C s t : ℝ}

open ProbabilityTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω U : Type*} [mΩ : MeasurableSpace Ω] [mU : MeasurableSpace U]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Frozen X} {π : (X × ℝ) →L[ℝ] H} {r a : ℝ≥0} {m i : ℕ}
    {z : X × ℝ} {P : Measure (Path X)} {B R δ ε c : ℝ}
variable {M J : X × ℝ → Measure (X × ℝ)} {du : Measure ℝ≥0}
variable {V : Type*} [MeasurableSpace V] {ν : Measure V}
    {n p : ℕ} {e : Axes H n}
    {v : X × ℝ → X × ℝ} {σ : X × ℝ → Fin p → X × ℝ}
    {q : X × ℝ → V → X × ℝ}

variable {Y : Ω → Path X} {D : ItoPartition μ U ν v σ q a P r m}
    {b : X × ℝ → X × ℝ} (I : BoundedIntegrals D π Y z R)

theorem BoundedIntegrals.raw_cross (h : LipschitzNoise ν π b σ q C)
    (hY : Measurable Y) (hR : 0 < R) (hε : 0 < ε) :
    ε^2 * μ.real (crossEvent I.gap m ε) ≤
      r*C*(∫ ω, averageGap R r m (Y ω) ∂μ) := by
  refine (cross_second I.mart hε I.terminal).trans ?_
  change (∫ ω, ‖I.exactPart m ω - centeredStep D π R m ω‖^2 ∂μ) ≤ _
  rw [I.isometry]
  exact expected_stepCost_le h hY hR _ _

theorem BoundedIntegrals.continuous_grid (I : BoundedIntegrals D π Y z R)
    (h : LipschitzNoise ν π b σ q C)
    (hv : Continuous (fun x => π (v x))) (hB : 0 ≤ B) (he : 0 < ε) (he' : (r:ℝ)*ε ≤ δ/4)
    (hc : ∀ x y, ‖x‖ ≤ R → ‖y‖ ≤ R → ‖π (v x)-π (v y)‖ ≤ ε+B*‖x-y‖) (hπ : ∀ x, ‖x‖ ≤ ‖π x‖)
    (hY : Measurable Y) (hm : 0 < m) (hR : 0 < R) (hδ : 0 < δ)
    (hl : μ.real (along Y r R)ᶜ ≤ δ/3)
    (hn : r*C*(∫ ω, averageGap R r m (Y ω) ∂μ) ≤ (δ/2)^2 * (δ/3))
    (hd : r*B*(∫ ω, averageGap R r m (Y ω) ∂μ) ≤ (δ/4) * (δ/3)) :
    ∃ s : Set Ω, MeasurableSet s ∧ μ.real s ≤ δ ∧
      ∀ᵐ ω ∂μ, ω ∉ s → ∀ i ≤ m, ‖residual D.u D.k D.w z i ω - D.big i ω‖ ≤ δ := by
  have hη : 0 < δ/2 := by positivity
  obtain ⟨hdm,hd'⟩ := drift_risk (μ:=μ) hB hY hR r m (δ/4)
  have hd'' := le_of_mul_le_mul_left (hd'.trans hd) (by positivity : 0 < δ/4)
  have hn' := le_of_mul_le_mul_left ((I.raw_cross h hY hR hη).trans hn) (sq_pos_of_pos hη)
  refine ⟨(along Y r R)ᶜ ∪ (driftRisk Y B R r m (δ/4) ∪ crossEvent I.gap m (δ/2)),
    (along_meas hY r R).compl.union (hdm.union (cross_meas I.mart m _)),?_,?_⟩
  · exact (measureReal_union_le _ _).trans ((add_le_add hl
      ((measureReal_union_le _ _).trans (add_le_add hd'' hn'))).trans (by linarith))
  filter_upwards [I.identity hm hR] with ω ha
  intro hω i hi
  have hw : ω ∈ along Y r R := not_not.mp fun hu => hω (Or.inl hu)
  have h1 : ‖I.gap i ω‖ < δ/2 :=
    lt_of_not_ge fun hu => hω (Or.inr (Or.inr ⟨i,hi,hu⟩))
  have h2 : (r:ℝ)*B*averageGap R r m (Y ω) < δ/4 :=
    lt_of_not_ge fun hu => hω (Or.inr (Or.inl hu))
  apply (hπ _).trans
  rw [ha hw i hi]
  exact (norm_add_le _ _).trans ((add_le_add h1.le
    (drift_prefix hv hR he hB hc hi r (Y ω))).trans (by linarith))

#print axioms BoundedIntegrals.raw_cross
#print axioms BoundedIntegrals.continuous_grid

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {D : Set (Phase X)} {L : Family X} {f : Payoff X} {C s t : ℝ}

open ProbabilityTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω U : Type*} [mΩ : MeasurableSpace Ω] [mU : MeasurableSpace U]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Frozen X} {π : (X × ℝ) →L[ℝ] H} {r a : ℝ≥0} {m i : ℕ}
    {z : X × ℝ} {P : Measure (Path X)} {B R δ ε c : ℝ}
variable {M J : X × ℝ → Measure (X × ℝ)} {du : Measure ℝ≥0}
variable {V : Type*} [MeasurableSpace V] {ν : Measure V}
    {n p : ℕ} {e : Axes H n}
    {v : X × ℝ → X × ℝ} {σ : X × ℝ → Fin p → X × ℝ}
    {q : X × ℝ → V → X × ℝ}

variable {b : X × ℝ → X × ℝ}

def IntegralSolution.continuousEquation (W : IntegralSolution μ U ν π v σ q a z P)
    (h : LipschitzNoise ν π b σ q C) (hv : Continuous (fun x => π (v x)))
    (hπ : ∀ x, ‖x‖ ≤ ‖π x‖) :
    ItoEquation μ U ν v σ q a z P where
  mesh := W.mesh
  sums := by
    intro r δ hδ
    obtain ⟨R,hR,_,hl⟩ := localization (μ:=μ) W.measurable r
      (show 0 < δ/3 by positivity)
    let ε := δ/(4*((r:ℝ)+1))
    have he : 0 < ε := by unfold ε; positivity
    have he' : (r:ℝ)*ε ≤ δ/4 := by
      have hz : ε * (4*((r:ℝ)+1)) = δ := div_mul_cancel₀ _ (by positivity)
      linarith
    obtain ⟨B,hB,hb⟩ := ball_drift hv R he
    have ht (A : ℝ) : Tendsto (fun m => (r:ℝ)*A*(∫ ω, averageGap R r m (W.path ω) ∂μ))
        atTop (𝓝 0) := by
      simpa using (mean_gap_limit (μ:=μ) W.measurable hR r).const_mul ((r:ℝ)*A)
    have h1 := (ht C).eventually (ge_mem_nhds (show 0 < (δ/2)^2*(δ/3) by positivity))
    have h2 := (ht B).eventually (ge_mem_nhds (show 0 < (δ/4)*(δ/3) by positivity))
    filter_upwards [h1,h2] with m hm₁ hm₂
    intro hm
    exact (W.integrals r m hm R hR).continuous_grid h hv hB he he'
      hb hπ W.measurable hm hR hδ hl hm₁ hm₂

omit [CompleteSpace H] [BorelSpace X] [ProperSpace X] in
theorem SpatialData.drift_continuous (hd : SpatialData F ν π σ q J a C)
    (hl : Continuous (timeMoment ν q)) :
    Continuous (fun z => π (adjusted F ν q J a z)) := by
  simp only [horizontal_add, map_add,map_smul]
  exact (projected_continuous hd.raw).add (hl.smul continuous_const)

#print axioms SpatialData.drift_continuous

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {D : Set (Phase X)} {L : Family X} {f : Payoff X} {C s t : ℝ}

open ProbabilityTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω U : Type*} [mΩ : MeasurableSpace Ω] [mU : MeasurableSpace U]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Frozen X} {π : (X × ℝ) →L[ℝ] H} {r a : ℝ≥0} {m i : ℕ}
    {z : X × ℝ} {P : Measure (Path X)} {B R δ ε c : ℝ}
variable {M J : X × ℝ → Measure (X × ℝ)} {du : Measure ℝ≥0}
variable {V : Type*} [MeasurableSpace V] {ν : Measure V}
    {n p : ℕ} {e : Axes H n}
    {v : X × ℝ → X × ℝ} {σ : X × ℝ → Fin p → X × ℝ}
    {q : X × ℝ → V → X × ℝ}

variable {b : X × ℝ → X × ℝ} {γ : ℝ}

theorem IntegralSolution.localized (W : IntegralSolution μ U ν π v σ q a z P)
    (h : LipschitzNoise ν π b σ q C) (hv : Continuous (fun x => π (v x)))
    (hπ : ∀ x, ‖x‖ ≤ ‖π x‖) (r : ℝ≥0) (hγ : 0 < γ) :
    ∃ R : ℝ, ∀ δ > 0, ∀ᶠ m : ℕ in atTop,
      ∃ D : ItoPartition μ U ν v σ q a P r m, ∃ s : Set Ω, MeasurableSet s ∧
        μ.real s ≤ γ + (δ + (a:ℝ)*r) ∧
          ∀ᵐ ω ∂μ, ω ∉ s → ∀ i ≤ m, ‖D.u i ω‖ ≤ R ∧
            ‖residual D.u D.k D.w z i ω‖ ≤ δ := by
  obtain ⟨R,hR,hs,hl⟩ := localization (μ:=μ) W.measurable r hγ
  refine ⟨R,?_⟩
  intro δ hδ
  filter_upwards [(W.continuousEquation h hv hπ).sums r δ hδ,eventually_gt_atTop (0:ℕ)]
    with m hm hh
  let I := W.integrals r m hh R hR
  let D := W.mesh r m hh
  obtain ⟨s,hsm,hp,he⟩ := hm hh
  have hN := D.measurable
  have hc := D.poisson
  have hk := (measurableSet_singleton (0:ℕ)).compl
  have hq := some_mark (a*r)
  rw [← hc,measureReal_def,Measure.map_apply hN hk,NNReal.coe_mul] at hq
  refine ⟨D,(along W.path r R)ᶜ ∪ (s ∪ D.N ⁻¹' {0}ᶜ),
    hs.compl.union (hsm.union (hN hk)), (measureReal_union_le _ _).trans
      (add_le_add hl ((measureReal_union_le _ _).trans (add_le_add hp hq))),?_⟩
  filter_upwards [I.nodes,D.none,he] with ω ha hb hu
  intro hω i hi
  have hw : ω ∈ along W.path r R := not_not.mp fun hx => hω (Or.inl hx)
  have hn : D.N ω = 0 := by
    by_contra hx
    exact hω (Or.inr (Or.inr hx))
  constructor
  · change ‖(W.mesh r m hh).u i ω‖ ≤ R
    rw [ha i hi]
    exact hw _ (knot_le hi)
  have h₁ : ‖residual D.u D.k D.w z i ω - D.big i ω‖ ≤ δ :=
    hu (fun hx => hω (Or.inr (Or.inl hx))) i hi
  rw [hb hn i hi,sub_zero] at h₁
  exact h₁

#print axioms IntegralSolution.localized

end NonLocalLib.Application.H5Path
