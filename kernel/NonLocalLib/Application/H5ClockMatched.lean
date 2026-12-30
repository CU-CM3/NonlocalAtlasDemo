module

public import NonLocalLib.Application.H5ClockStopped
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H5 · Costs of replacing the clock at mesh times

Feed the predicted position and the current clock to a common block of
noise. The law of this walk is compared to the fixed transition using
the joint exponent. There is no requirement that the two mark groups
are separately invariant under time shifts.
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

variable {l : X × ℝ → ℝ} {η : ℝ}
variable (D : ItoPartition μ U ν v σ q a P r m)

theorem ItoPartition.transition (hw : ∀ y ξ, W.symbol y ξ = frozenPart ν (v y) (σ y) (q y) ξ)
    (hi : i < m) (y : X × ℝ) :
    (μ.map (D.w i)).map (fun u => D.k i y u+y) = W.step ((r:ℝ)/m) y := by
  have hh := (D.noise i hi).single y
  have hm := (D.noise i hi).eval y
  have := W.prob ((r:ℝ)/m) (by positivity) y
  rw [show (fun q => D.k i y q + y) = (fun x => x+y) ∘ D.k i y from rfl,
    ← Measure.map_map (show Measurable (fun x => x + y) from measurable_id.add_const _) hm]
  apply Measure.ext_of_charFunDual
  funext ξ
  rw [charFunDual_map_add_const,hh ξ,W.exponent _ (by positivity),hw,mul_comm]

theorem ItoPartition.shift_increment (hw : ∀ y ξ, W.symbol y ξ = frozenPart ν (v y) (σ y) (q y) ξ)
    (hj : JointExponent W J a) (hi : i < m)
    {g : X × ℝ → ℝ} (hg : Measurable g) (hB : 0 ≤ B) (hb : ∀ y, |g y| ≤ B) (x y : X × ℝ) :
    |(∫ w, g (D.k i (sameTime x y) w + y) ∂μ.map (D.w i)) - ∫ p, g p ∂W.step ((r:ℝ)/m) y| ≤
      4*(a:ℝ)*((r:ℝ)/m)*B := by
  let c' := y.2-x.2
  have hx : move c' (sameTime x y) = y := by ext <;> simp [move,c',sameTime]
  have hu (u : X × ℝ) : move c' (u+sameTime x y) = u+y := by
    ext <;> simp [move,c',sameTime]
  have h := hj.step_cost (NNReal.mk ((r:ℝ)/m) (by positivity)) c' (sameTime x y) hg hB hb
  have hm := ((D.noise i hi).eval (sameTime x y)).add_const (sameTime x y)
  rw [hx,NNReal.coe_mk,← D.transition hw hi (sameTime x y),integral_map (f:=fun v => g (move c' v)) hm.aemeasurable
    (hg.comp (move_meas c')).aestronglyMeasurable,abs_sub_comm] at h
  simp only [hu] at h
  exact h

#print axioms ItoPartition.transition
#print axioms ItoPartition.shift_increment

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

variable {l : X × ℝ → ℝ} {η : ℝ}
variable (D : ItoPartition μ U ν v σ q a P r m)

theorem ItoPartition.step_average (hw : ∀ y ξ, W.symbol y ξ = frozenPart ν (v y) (σ y) (q y) ξ)
    (hj : JointExponent W J a) (hi : i < m)
    {g : X × ℝ → ℝ} (hg : Measurable g) (hB : 0 ≤ B) (hb : ∀ y, |g y| ≤ B) (z : X × ℝ) :
    |(∫ ω, g (matched D.u D.k D.w z (i+1) ω) ∂μ) -
      ∫ ω, ∫ y, g y ∂W.step ((r:ℝ)/m) (matched D.u D.k D.w z i ω) ∂μ| ≤
        4*(a:ℝ)*((r:ℝ)/m)*B := by
  let S := fun ω => (D.u i ω,matched D.u D.k D.w z i ω)
  let F := fun p : ((X × ℝ) × X × ℝ) × U =>
    g (D.k i (sameTime p.1.1 p.1.2) p.2 + p.1.2)
  let G := fun p : (X × ℝ) × X × ℝ => ∫ y, g y ∂W.step ((r:ℝ)/m) p.2
  have hS : Measurable[D.ℱ i] S := (D.states i hi.le).prodMk (D.predicted z hi.le)
  have hs := hS.mono (D.ℱ.le _) le_rfl
  have hu := (D.blocks i hi).mono (D.ℱ.le _) le_rfl
  have hp := D.independent hi hS
  have hF : Measurable F := hg.comp (((D.noise i hi).jointly.comp
    ((measurable_fst.snd.fst.prodMk measurable_fst.fst.snd).prodMk measurable_snd)).add
      measurable_fst.snd)
  have hx : 0 ≤ (r:ℝ)/m := by positivity
  have hG : Measurable G := (meas_avg (W.meas _ hx) hg).comp measurable_snd
  have : IsProbabilityMeasure (μ.map S) :=
    (Measure.isProbabilityMeasure_map_iff hs.aemeasurable).mpr inferInstance
  have := D.law hi
  have hm : Integrable F ((μ.map S).prod (μ.map (D.w i))) :=
    avg_finite hF (B:=B) (fun y => hb _)
  change |(∫ ω, F (S ω,D.w i ω) ∂μ) - ∫ ω, G (S ω) ∂μ| ≤ _
  rw [← integral_map (f:=F) (hs.prodMk hu).aemeasurable hF.aestronglyMeasurable,
    hp.map_prod_eq_prod_map_map hs.aemeasurable hu.aemeasurable,
    integral_prod F hm,← integral_map hs.aemeasurable hG.aestronglyMeasurable]
  have hg' (y) : |G y| ≤ B := by
    have := W.prob _ hx y.2
    exact avg_bound hb
  exact avg_sub_bound hm.integral_prod_left (avg_finite hG hg')
    (fun p => D.shift_increment hw hj hi hg hB hb p.1 p.2)

#print axioms ItoPartition.step_average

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

variable {l : X × ℝ → ℝ} {η : ℝ}
variable (D : ItoPartition μ U ν v σ q a P r m)

theorem ItoPartition.grid_error (hw : ∀ y ξ, W.symbol y ξ = frozenPart ν (v y) (σ y) (q y) ξ)
    (hj : JointExponent W J a) (hi : i ≤ m) {g : X × ℝ → ℝ}
    (hg : Measurable g) (hB : 0 ≤ B) (hb : ∀ y, |g y| ≤ B) (z : X × ℝ) :
    |(∫ ω, g (matched D.u D.k D.w z i ω) ∂μ) -
      ∫ y, g y ∂W.grid ((r:ℝ)/m) z i| ≤ i*(4*a*((r:ℝ)/m)*B) := by
  induction i generalizing g with
  | zero =>
    have he : matched D.u D.k D.w z 0 = fun _ => z := rfl
    simp [he,Frozen.grid,integral_dirac]
  | succ i ih =>
    have ht : 0 ≤ (r:ℝ)/m := by positivity
    have hk := W.meas _ ht
    have hp := W.prob _ ht
    have hx := W.grid_prob ht z i
    let f := fun u => ∫ y, g y ∂W.step ((r:ℝ)/m) u
    have hf : Measurable f := meas_avg hk hg
    have hb' (u) : |f u| ≤ B := avg_bound hb
    have hc := ih ((Nat.le_succ i).trans hi) hf hb'
    have he := D.step_average hw hj hi hg hB hb z
    rw [Frozen.grid,mix_integral hk hp hg hb,Nat.cast_succ,add_mul,one_mul,add_comm ((i:ℝ)*_)]
    exact (abs_sub_le _ _ _).trans (add_le_add he hc)

theorem ItoPartition.end_grid (hw : ∀ y ξ, W.symbol y ξ = frozenPart ν (v y) (σ y) (q y) ξ)
    (hj : JointExponent W J a) (hm : 0 < m) (g : Phase X) (z : X × ℝ) :
    |(∫ ω, g (matched D.u D.k D.w z m ω) ∂μ) -
      ∫ y, g y ∂W.grid ((r:ℝ)/m) z m| ≤ 4*a*(r:ℝ)*‖g‖ := by
  refine (D.grid_error hw hj le_rfl (map_continuous g).measurable
    (norm_nonneg g) (phase_le g) z).trans_eq ?_
  field_simp

#print axioms ItoPartition.grid_error
#print axioms ItoPartition.end_grid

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

variable {l : X × ℝ → ℝ} {η : ℝ}

omit [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem clock_modulus (hl : Continuous l) (R : ℝ) (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ x y, ‖x‖ ≤ R → ‖x-y‖ ≤ 2*η → |l x-l y| ≤ ε := by
  let S := Metric.closedBall (0 : X × ℝ) (R+1)
  have hu : UniformContinuousOn l S :=
    (isCompact_closedBall _ _).uniformContinuousOn_of_continuous hl.continuousOn
  obtain ⟨s,hs,h⟩ := Metric.uniformContinuousOn_iff.mp hu ε he
  let η := min s 1 / 4
  have ha : 0 < η := by unfold η; positivity
  have hb : 2*η ≤ 1 := by unfold η; linarith [min_le_right s 1]
  have hc : 2*η < s := by unfold η; linarith [min_le_left s 1]
  refine ⟨η,ha,by linarith,?_⟩
  intro x y hx hxy
  have hx' : x ∈ S := by simpa [S] using (show ‖x‖ ≤ R+1 by linarith)
  have hy' : y ∈ S := by
    have hy := norm_sub_le x (x-y)
    rw [sub_sub_cancel] at hy
    simpa [S] using (show ‖y‖ ≤ R+1 by linarith)
  rw [← Real.dist_eq]
  exact (h x hx' y hy' (by rw [dist_eq_norm]; exact hxy.trans_lt hc)).le

def MatchedTest (g : Phase X) (l : X × ℝ → ℝ) (r : ℝ≥0) (R η ε : ℝ) : Prop :=
  ∃ τ : ℝ, (∀ x y, ‖x‖ ≤ R → ‖x-y‖ ≤ 2*η → |l x-l y| ≤ τ) ∧
    ∀ x y, ‖x-y‖ ≤ 2*η+(r:ℝ)*τ → |g x-g y| ≤ ε

omit [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] in
theorem matched_tolerance (g : Phase X) (hl : Continuous l) (r : ℝ≥0) (R : ℝ)
    (he : 0 < ε) : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ MatchedTest g l r R η ε := by
  obtain ⟨d,hd,hf⟩ := Metric.uniformContinuous_iff.mp
    (ZeroAtInftyContinuousMap.uniformContinuous g) ε he
  let τ := d/(2*((r:ℝ)+1))
  have ht : 0 < τ := by unfold τ; positivity
  have ht' : (r:ℝ)*τ < d/2 := by
    have he' : τ*(2*((r:ℝ)+1)) = d := div_mul_cancel₀ _ (by positivity)
    linarith
  obtain ⟨u,hu,hu',hk⟩ := clock_modulus hl R ht
  refine ⟨min u (d/4),by positivity,(min_le_left _ _).trans hu',τ,
    fun x y hx hxy => hk x y hx (hxy.trans (by gcongr; exact min_le_left ..)),?_⟩
  intro x y hxy
  rw [← Real.dist_eq]
  exact (hf (by rw [dist_eq_norm]; linarith [min_le_right u (d/4)])).le

#print axioms clock_modulus
#print axioms matched_tolerance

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

variable {l : X × ℝ → ℝ} {η : ℝ}
variable (D : ItoPartition μ U ν v σ q a P r m)

omit [ProperSpace X] [BorelSpace X] [IsProbabilityMeasure μ] [CompleteSpace H] in
theorem ItoPartition.score_cost (g : Phase X)
    (hπ : ∀ u, ‖u‖ ≤ ‖π u‖)
    (hη : 0 < η) (hη' : η ≤ 1) (hδ : δ ≤ η) (hm : 0 < m) (he : 0 < ε)
    (ht : MatchedTest g l r R η ε)
    {s : Set Ω} (ha : ∀ᵐ ω ∂μ, ω ∉ s → ∀ i ≤ m,
      ‖D.u i ω‖ ≤ R ∧ ‖residual D.u D.k D.w z i ω‖ ≤ δ) :
    ∀ᵐ ω ∂μ, ‖g (D.u m ω)-g (matched D.u D.k D.w z m ω)‖ ≤
      ε + (2*‖g‖/η^2)*score π (D.gap π l z δ η m ω) +
        s.indicator (fun _ => 2*‖g‖) ω := by
  filter_upwards [ha] with ω hw
  rw [Real.norm_eq_abs]
  have hpos : 0 ≤ 2*‖g‖/η^2 := by positivity
  by_cases hω : ω ∈ s
  · rw [indicator_of_mem hω]
    exact (phase_span _ _ _).trans (le_add_of_nonneg_left
      (add_nonneg he.le (mul_nonneg hpos (score_bounds _ _).1)))
  rw [indicator_of_notMem hω,add_zero]
  by_cases hg : ‖π (D.gap π l z δ η m ω)‖ ≤ η
  · obtain ⟨τ,hτ,hf⟩ := ht
    have hh := D.walk_close hπ hg (fun i hi => (hw hω i hi).2) hm
      (fun i hi => (hw hω i hi).1)
      (fun x y hx hxy => hτ x y hx (hxy.trans (by linarith)))
    exact (hf _ _ (hh.trans (by linarith))).trans
      (le_add_of_nonneg_right (mul_nonneg hpos (score_bounds _ _).1))
  have h₁ : η^2 ≤ score π (D.gap π l z δ η m ω) :=
    le_min (by simpa using pow_le_pow_left₀ hη.le hη' 2)
      (pow_le_pow_left₀ hη.le (not_le.mp hg).le 2)
  apply (phase_span _ _ _).trans
  apply le_add_of_nonneg_of_le he.le
  calc
    2*‖g‖ = 2*‖g‖/η^2 * η^2 := (div_mul_cancel₀ _ (by positivity : η^2 ≠ 0)).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left h₁ hpos

#print axioms ItoPartition.score_cost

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

variable {l : X × ℝ → ℝ} {η : ℝ}
variable (D : ItoPartition μ U ν v σ q a P r m)

theorem ItoPartition.walk_bias (g : Phase X) (hπ : ∀ v, ‖v‖ ≤ ‖π v‖) (hl : Continuous l)
    (hmom : ∀ i < m, BlockMoments π (neutral ((r:ℝ)/m) l (D.k i)) (μ.map (D.w i)) (C/m))
    (hC : 0 ≤ C) (hη : 0 < η) (hη' : η ≤ 1) (hδ : δ ≤ η) (hm : 0 < m) (he : 0 < ε)
    (ht : MatchedTest g l r R η ε)
    {s : Set Ω} (hs : MeasurableSet s) (ha : ∀ᵐ ω ∂μ, ω ∉ s → ∀ i ≤ m,
      ‖D.u i ω‖ ≤ R ∧ ‖residual D.u D.k D.w z i ω‖ ≤ δ) :
    |(∫ y, g y ∂P.map (obs r)) - ∫ ω, g (matched D.u D.k D.w z m ω) ∂μ| ≤
      ε + (2*‖g‖/η^2)*(δ^2 * Real.exp (5*C)) + μ.real s * (2*‖g‖) := by
  let v := matched D.u D.k D.w z m
  let e := D.gap π l z δ η m
  let B := 2*‖g‖/η^2
  have hB : 0 ≤ B := by unfold B; positivity
  have hg := (map_continuous g).measurable
  have hu := (D.states m le_rfl).mono (D.ℱ.le m) le_rfl
  have hv := (D.predicted z le_rfl).mono (D.ℱ.le m) le_rfl
  have h₁ : Integrable (fun p => g (D.u m p)) μ :=
    avg_finite (hg.comp hu) (B:=‖g‖) (fun _ => phase_le g _)
  have h₂ : Integrable (fun p => g (v p)) μ :=
    avg_finite (hg.comp hv) (B:=‖g‖) (fun _ => phase_le g _)
  have h₃ : Integrable (fun p => B * score π (e p)) μ :=
    (avg_finite ((score_meas π).comp ((D.gap_meas π hl z δ η le_rfl).mono (D.ℱ.le m) le_rfl)) (B:=1)
      (fun _ => (abs_of_nonneg (score_bounds _ _).1).le.trans (score_bounds _ _).2)).const_mul _
  have h₄ : Integrable (fun p => ε + B * score π (e p)) μ :=
    (integrable_const _).add h₃
  have h₅ : Integrable (s.indicator (fun _ => 2*‖g‖)) μ := (integrable_const _).indicator hs
  have hb := norm_integral_le_of_norm_le (f:=fun p => g (D.u m p) - g (v p))
    (h₄.add h₅) (D.score_cost g hπ hη hη' hδ hm he ht ha)
  rw [integral_sub h₁ h₂,Real.norm_eq_abs,integral_add' h₄ h₅,
    integral_add (integrable_const _) h₃,integral_const_mul,
    integral_const,probReal_univ,one_smul,integral_indicator hs,setIntegral_const,smul_eq_mul] at hb
  rw [← D.endpoint,
    integral_map hu.aemeasurable hg.aestronglyMeasurable]
  exact hb.trans (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (D.terminal_loss hl hmom hC hm z δ η) hB)) le_rfl)

#print axioms ItoPartition.walk_bias

end NonLocalLib.Application.H5Path
