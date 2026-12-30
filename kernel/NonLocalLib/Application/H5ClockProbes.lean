module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import NonLocalLib.Application.H5ClockContinuous
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H5 · Local clock tests of small amplitude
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

open Metric

/- At the base point the clock coordinate is read with unit slope.
The bound on the whole test also controls the finite-rate jump integral. -/
omit [MeasurableSpace X] [BorelSpace X] in
theorem small_clock (z : X × ℝ) (hB : 0 < B) :
    ∃ f : Phase X, Test2 f ∧ (∀ x, |f x| ≤ B) ∧
      ∀ x, ‖x-z‖ ≤ B/2 → f x = x.2-z.2 := by
  let : FiniteDimensional ℝ X := FiniteDimensional.of_locallyCompactSpace ℝ
  obtain ⟨χ,hd,hb,hs,he⟩ := exists_contDiff_support_eq_eq_one_iff (n:=2)
    (isOpen_ball (x:=z) (ε:=B)) (isClosed_closedBall (x:=z) (ε:=B/2))
    (closedBall_subset_ball (by linarith : B/2 < B))
  let G := fun x : X × ℝ => χ x * (x.2-z.2)
  have hc : ContDiff ℝ 2 G :=
    hd.mul (contDiff_snd.sub contDiff_const)
  have hzero (x) (hx : x ∉ closedBall z B) : G x = 0 := by
    have hχ : χ x = 0 := Function.notMem_support.mp (by
      rw [hs]; exact fun h => hx (ball_subset_closedBall h))
    simp [G,hχ]
  have hk := isCompact_closedBall z B
  have ht : Tendsto G (cocompact _) (𝓝 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [hk.compl_mem_cocompact] with x hx
      exact (hzero x hx).symm)
  let g : Phase X := ⟨⟨G,hc.continuous⟩,ht⟩
  refine ⟨g,⟨hc,HasCompactSupport.intro hk hzero⟩,?_,?_⟩
  · intro x
    change |G x| ≤ B
    by_cases hx : x ∈ closedBall z B
    · have hχ : χ x ∈ Icc 0 1 := hb (mem_range_self _)
      rw [mem_closedBall,dist_eq_norm] at hx
      unfold G
      rw [abs_mul,abs_of_nonneg hχ.1]
      have hu : |x.2-z.2| ≤ B := (norm_snd_le (x-z)).trans hx
      exact (mul_le_of_le_one_left (abs_nonneg _) hχ.2).trans hu
    rw [hzero x hx,abs_zero]; exact hB.le
  intro x hx
  have h₁ := (he x).mp (by rwa [mem_closedBall,dist_eq_norm])
  change G x = _
  simp only [G,h₁,one_mul]

#print axioms small_clock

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

variable {x : X × ℝ} {g : Phase X}

omit [MeasurableSpace X] [BorelSpace X] [ProperSpace X] in
theorem along_partial {f h : X × ℝ → ℝ}
    (he : f =ᶠ[𝓝 x] h) (y : X × ℝ) :
    partialAt f x y = partialAt h x y := by
  have hv : Tendsto (fun s : ℝ => x + s • y) (𝓝 0) (𝓝 x) := by
    simpa using (show Continuous (fun s : ℝ => x+s • y) by fun_prop).tendsto 0
  exact (he.comp_tendsto hv).deriv_eq

omit [MeasurableSpace X] [BorelSpace X] [ProperSpace X] in
theorem clock_partial (w x y : X × ℝ) :
    partialAt (fun t : X × ℝ => t.2-w.2) x y = y.2 := by
  simp [partialAt]

omit [BorelSpace X] [ProperSpace X] in
theorem read_clock (F : Coefficients X d)
    (hg : (⇑g) =ᶠ[𝓝 x] fun t => t.2-z.2) :
    formula F g x = F.γ x.1 + ∫ q, g (x+q)-g x ∂F.K x.1 := by
  have hp (y) : partialAt g x y = y.2 := (along_partial hg y).trans (clock_partial z x y)
  have hq (i j) : partialAt (fun y => partialAt g y (F.e j,0)) x (F.e i,0) = 0 := by
    have ha : (fun y => partialAt g y (F.e j,0)) =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [eventually_eventually_nhds.mpr hg] with y hy
      exact (along_partial hy _).trans (clock_partial z y _)
    rw [along_partial ha]
    simp [partialAt]
  simp [formula,hq,hp]

#print axioms along_partial
#print axioms clock_partial
#print axioms read_clock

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

variable {x y u w : X × ℝ} {g : Phase X} {κ : ℝ}

def clockRest (g : Phase X) (x u : X × ℝ) := g (x+u)-g x-u.2

omit [MeasurableSpace X] [BorelSpace X] [NormedSpace ℝ X] [ProperSpace X] in
theorem clock_zero (hz : ∀ p, ‖p-z‖ ≤ 3*κ → g p = p.2-z.2)
    (hx : ‖x-z‖ ≤ κ) (hu : ‖u‖ ≤ 2*κ) :
    clockRest g x u = 0 := by
  have hh : ‖x+u-z‖ ≤ 3*κ := by
    rw [add_sub_right_comm]
    exact (norm_add_le _ _).trans (by linarith)
  rw [clockRest,hz _ hh,hz _ (hx.trans (by linarith [norm_nonneg (x-z)])),Prod.snd_add]
  ring

theorem residual_cap {w d : ℝ} (hk : 0 < κ)
    (hw : κ ≤ w) (hB : 0 ≤ B) (hb : d ≤ 4*B+w) :
    d ≤ (4*B/κ^2+1/κ)*w^2 := by
  have h₁ : 1 ≤ (1/κ)*w := by rw [one_div,← div_eq_inv_mul]; exact (one_le_div hk).mpr hw
  have h₂ : 1 ≤ (1/κ^2)*w^2 := by
    rw [one_div,← div_eq_inv_mul]
    exact (one_le_div (by positivity)).mpr (pow_le_pow_left₀ hk.le hw 2)
  have h₃ := mul_le_mul_of_nonneg_left h₁ (hk.le.trans hw)
  have h₄ := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 4*B)
  rw [div_eq_mul_one_div (4*B)]
  linarith

omit [MeasurableSpace X] [BorelSpace X] [NormedSpace ℝ X] [ProperSpace X] in
theorem clock_cap (hz : ∀ p, ‖p-z‖ ≤ 3*κ → g p = p.2-z.2)
    (hb : ∀ p, |g p| ≤ B) (hB : 0 ≤ B) (hk : 0 < κ)
    (hx : ‖x-z‖ ≤ κ) (u : X × ℝ) :
    |clockRest g x u| ≤ (4*B/κ^2+1/κ)*‖u‖^2 := by
  by_cases h : ‖u‖ ≤ 2*κ
  · rw [clock_zero hz hx h,abs_zero]; positivity
  refine residual_cap hk (by linarith) hB ?_
  have hu : |u.2| ≤ ‖u‖ := norm_snd_le u
  exact (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans
    (add_le_add (hb _) (hb _))) hu).trans (by linarith))

#print axioms clock_zero
#print axioms residual_cap
#print axioms clock_cap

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

variable {x y u w : X × ℝ} {g : Phase X} {κ : ℝ}

omit [MeasurableSpace X] [BorelSpace X] [NormedSpace ℝ X] [ProperSpace X] in
theorem clock_change (hb : ∀ p, |g p| ≤ B)
    (x z u w : X × ℝ) :
    |clockRest g x u - clockRest g z w| ≤ 4*B+‖u-w‖ := by
  have hh : |u.2-w.2| ≤ ‖u-w‖ := norm_snd_le (u-w)
  have hf (p q) : |g p-g q| ≤ B+B := (abs_sub _ _).trans (add_le_add (hb _) (hb _))
  rw [clockRest,clockRest,sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans
    (add_le_add (hf _ _) (hf _ _))) hh).trans (by linarith))

omit [MeasurableSpace X] [BorelSpace X] [NormedSpace ℝ X] [ProperSpace X] in
theorem remainder_near (g : Phase X) (he : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ x z u w : X × ℝ, ‖x-z‖ ≤ δ → ‖u-w‖ ≤ δ →
      |clockRest g x u - clockRest g z w| ≤ ε := by
  obtain ⟨d,hd,hf⟩ := Metric.uniformContinuous_iff.mp
    (ZeroAtInftyContinuousMap.uniformContinuous g) (ε/3) (by positivity)
  let δ := min (d/3) (ε/3)
  refine ⟨δ,by unfold δ; positivity,?_⟩
  intro x z u w hx hu
  have ht : δ ≤ d/3 := min_le_left ..
  have hs : δ ≤ ε/3 := min_le_right ..
  have ha : dist (x+u) (z+w) < d := by
    rw [dist_eq_norm,add_sub_add_comm]
    exact (norm_add_le _ _).trans_lt (by linarith)
  have hb : dist x z < d := by rw [dist_eq_norm]; linarith
  have hc : |u.2-w.2| ≤ ε/3 := (norm_snd_le (u-w)).trans (hu.trans hs)
  have h₁ := hf ha
  have h₂ := hf hb
  rw [Real.dist_eq] at h₁ h₂
  have h := (abs_sub (g (x+u) - g (z+w)) (g x - g z)).trans (add_le_add h₁.le h₂.le)
  rw [clockRest,clockRest,sub_sub_sub_comm,sub_sub_sub_comm (g (x+u))]
  exact (abs_sub _ _).trans ((add_le_add h hc).trans (by linarith))

omit [MeasurableSpace X] [BorelSpace X] [NormedSpace ℝ X] [ProperSpace X] in
theorem two_weight_cap (hz : ∀ p, ‖p-z‖ ≤ 3*κ → g p = p.2-z.2)
    (hb : ∀ p, |g p| ≤ B) (hB : 0 ≤ B) (hk : 0 < κ) (he : 0 < ε) :
    ∃ δ > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ x u w : X × ℝ, ‖x-z‖ ≤ δ →
      |clockRest g x u - clockRest g z w| ≤ ε*‖w‖^2 + C*‖u-w‖^2 := by
  obtain ⟨d,hd,hf⟩ := remainder_near g (show 0 < ε*κ^2 by positivity)
  let δ := min d κ
  have hv : 0 < δ := by unfold δ; positivity
  let C := 4*B/δ^2+1/δ
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨δ,hv,C,hC,?_⟩
  intro x u w hx
  by_cases hu : ‖u-w‖ ≤ δ
  · by_cases hw : ‖w‖ ≤ κ
    · have hp : ‖u‖ ≤ 2*κ := (norm_le_norm_sub_add u w).trans
        (by linarith [hu.trans (show δ ≤ κ from min_le_right ..)])
      rw [clock_zero hz (hx.trans (min_le_right ..)) hp,clock_zero hz
        (by simp; positivity : ‖z-z‖ ≤ κ) (by linarith : ‖w‖ ≤ 2*κ)]
      simp only [sub_zero,abs_zero]; positivity
    exact (hf x z u w (hx.trans (min_le_left ..)) (hu.trans (min_le_left ..))).trans
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk.le (not_le.mp hw).le 2) he.le).trans
        (le_add_of_nonneg_right (by positivity)))
  exact le_add_of_nonneg_of_le (by positivity)
    (residual_cap hv (not_le.mp hu).le hB (clock_change hb x z u w))

#print axioms clock_change
#print axioms remainder_near
#print axioms two_weight_cap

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

variable {x : X × ℝ} {g : Phase X} {κ : ℝ}

def restValue (ν : Measure V) (q : X × ℝ → V → X × ℝ) (g : Phase X)
    (x : X × ℝ) := ∫ u, clockRest g x (q x u) ∂ν

omit [NormedSpace ℝ X] [ProperSpace X] in
theorem rest_int (hz : ∀ p, ‖p-z‖ ≤ 3*κ → g p = p.2-z.2)
    (hb : ∀ p, |g p| ≤ B) (hB : 0 ≤ B) (hk : 0 < κ) (hx : ‖x-z‖ ≤ κ)
    (hm : Measurable (q x)) (hi : Integrable (fun u => ‖q x u‖^2) ν) :
    Integrable (fun u => clockRest g x (q x u)) ν := by
  refine (hi.const_mul (4*B/κ^2+1/κ)).mono' ?_ ?_
  · have hc := (map_continuous g).measurable
    exact (((hc.comp (hm.const_add x)).sub_const (g x)).sub hm.snd).aestronglyMeasurable
  exact Eventually.of_forall fun u => clock_cap hz hb hB hk hx _

omit [CompleteSpace H] in
theorem rest_continuous (hz : ∀ p, ‖p-z‖ ≤ 3*κ → g p = p.2-z.2)
    (hb : ∀ p, |g p| ≤ B) (hB : 0 ≤ B) (hk : 0 < κ)
    (h : LipschitzNoise ν π v σ q C) (hπ : ∀ y, ‖y‖ ≤ ‖π y‖) :
    ContinuousAt (restValue ν q g) z := by
  have hi (x) (hx : ‖x-z‖ ≤ κ) :=
    rest_int hz hb hB hk hx (h.measurable x) (h.square x)
  apply Metric.continuousAt_iff'.mpr
  intro ε he
  let A := ∫ u, ‖q z u‖^2 ∂ν
  have hA : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  let α := ε/(2*(A+1))
  have ha : 0 < α := by unfold α; positivity
  obtain ⟨d,hd,K,hK,hh⟩ := two_weight_cap hz hb hB hk ha
  have ht : α*A < ε := by
    have he' : α*(2*(A+1)) = ε := div_mul_cancel₀ _ (by positivity)
    linarith [mul_nonneg ha.le hA]
  have hv : Continuous (fun y : X × ℝ => α*A + K*(C*‖y-z‖^2)) := by fun_prop
  have hw := (hv.tendsto z).eventually (gt_mem_nhds
    (show α*A + K*(C*‖z-z‖^2) < ε by simpa using ht))
  filter_upwards [hw, Metric.ball_mem_nhds z hd,Metric.ball_mem_nhds z hk]
    with x hc hx hx'
  rw [Metric.mem_ball,dist_eq_norm] at hx hx'
  have he' : (∫ u, ‖π (q x u-q z u)‖^2 ∂ν) ≤ C*‖x-z‖^2 :=
    (le_add_of_nonneg_left (Finset.sum_nonneg (fun _ _ => sq_nonneg _))).trans (h.energy x z)
  rw [dist_eq_norm,restValue,restValue,← integral_sub (hi _ hx'.le)
    (hi z (by simpa using hk.le))]
  have hm := mark_difference_int h x z
  have hu := ((h.square z).const_mul α).add (hm.const_mul K)
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le hu ?_) ?_
  · filter_upwards with u
    exact (hh x (q x u) (q z u) hx.le).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hπ _) 2) hK))
  rw [integral_add' ((h.square z).const_mul α) (hm.const_mul K),integral_const_mul,
    integral_const_mul]
  exact lt_of_le_of_lt (add_le_add le_rfl (mul_le_mul_of_nonneg_left he' hK)) hc

#print axioms rest_int
#print axioms rest_continuous

end NonLocalLib.Application.H5Path
