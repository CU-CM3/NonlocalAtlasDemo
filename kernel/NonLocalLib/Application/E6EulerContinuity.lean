module

public import NonLocalLib.Application.E6EulerConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Continuity in time of the Euler formula

A vanishing mesh may end at times merely approaching the specified
time. The same statement at time zero supplies continuity at the
initial datum.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6EulerContinuity
open MeasureTheory Real Filter Topology E6Mild
open E6EulerGrid E6EulerConvergence NonLocalLib.Kernel ContractiveExtension
open scoped NNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {κ : Measure (X × X)}
    {m : ℝ} {J : Resolver μ} {t : ℝ≥0}

structure Limit (J : Resolver μ) (U : ℝ≥0 → bounded μ → bounded μ) : Prop where
  start : ∀ f, U 0 f = f
  endpt : ∀ t > 0, ∀ f, Tendsto (fun n => run J t n f) atTop (𝓝 (U t f).val)

theorem produce (hm : 0 < m) (hJ : Stationary μ κ m J) (hd : Approx J) :
    ∃ U, Limit J U := by
  have ha (t : ℝ≥0) (f : bounded μ) :
      ∃ u : bounded μ, (t = 0 → u = f) ∧
        (0 < t → Tendsto (fun n => run J t n f) atTop (𝓝 u.val)) := by
    rcases (show 0 ≤ t from bot_le).eq_or_lt with ht|ht
    · exact ⟨f,fun _ => rfl,fun h => (ht.not_lt h).elim⟩
    obtain ⟨u,hu⟩ := endpoint hm hJ hd ht f
    exact ⟨u,fun h => (ht.ne' h).elim,fun _ => hu⟩
  choose U h₁ h₂ using ha
  exact ⟨U,fun f => h₁ _ f rfl,fun t ht f => h₂ t f ht⟩

variable {U : ℝ≥0 → bounded μ → bounded μ}

theorem near {a b : ℕ → Lp ℝ 1 μ} {u : Lp ℝ 1 μ}
    (ha : Tendsto a atTop (𝓝 u))
    (hb : Tendsto (fun n => dist (b n) (a n)) atTop (𝓝 0)) :
    Tendsto b atTop (𝓝 u) := by
  rw [tendsto_iff_dist_tendsto_zero] at ha ⊢
  apply squeeze_zero (fun _ => dist_nonneg) (fun n => dist_triangle _ (a n) _)
  simpa only [zero_add] using hb.add ha

theorem Limit.mesh (hU : Limit J U) (hm : 0 < m) (hJ : Stationary μ κ m J)
    (hd : Approx J) {a : ℕ → ℝ} {i : ℕ → ℕ} (ha : Mesh t a i) (f : bounded μ) :
    Tendsto (fun n => ((J (a n))^[i n] f).val) atTop (𝓝 (U t f).val) := by
  rcases (show 0 ≤ t from bot_le).eq_or_lt with ht|ht
  · subst t
    have hz : Mesh 0 a (fun _ => 0) :=
      ⟨ha.pos,ha.small,by simp only [Nat.cast_zero,zero_mul,NNReal.coe_zero]; exact tendsto_const_nhds⟩
    rw [hU.start,tendsto_iff_dist_tendsto_zero]
    have h := same hm hJ hd f ha hz
    simpa only [Function.iterate_zero_apply] using h
  have h := same hm hJ hd f ha (equal_grid ht)
  apply near (hU.endpt t ht f)
  unfold run
  exact h

theorem Limit.sample (hU : Limit J U) (t : ℝ≥0) (f : bounded μ)
    {ε : ℝ} (hε : 0 < ε) : ∃ h : ℝ, ∃ i : ℕ, 0 < h ∧ h < ε ∧ i*h = (t:ℝ) ∧
      dist (U t f).val ((J h)^[i] f).val < ε := by
  rcases (show 0 ≤ t from bot_le).eq_or_lt with ht|ht
  · subst t
    exact ⟨ε/2,0,by positivity,half_lt_self hε,by simp,by simpa [hU.start] using hε⟩
  obtain ⟨n,hw,hn⟩ := (((width_zero t).eventually (gt_mem_nhds hε)).and
    (Metric.tendsto_nhds.mp (hU.endpt t ht f) _ hε)).exists
  exact ⟨_,n+1,width_pos ht n,hw,exact_time t n,(dist_comm _ _).trans_lt hn⟩

theorem Limit.time (hU : Limit J U) (hm : 0 < m) (hJ : Stationary μ κ m J)
    (hd : Approx J) (f : bounded μ) : Continuous fun t => (U t f).val := by
  apply continuous_iff_seqContinuous.mpr
  intro s t ht
  choose h i hh hs he hb using fun n => hU.sample (s n) f (E6Dissipation.ε_pos n)
  have ht' : Tendsto (fun n => (s n:ℝ)) atTop (𝓝 (t:ℝ)) :=
    NNReal.continuous_coe.continuousAt.tendsto.comp ht
  have ha : Mesh t h i := ⟨hh,squeeze_zero (fun n => (hh n).le)
    (fun n => (hs n).le) E6Dissipation.ε_lim,
    ht'.congr' (Eventually.of_forall fun n => (he n).symm)⟩
  apply near (hU.mesh hm hJ hd ha f)
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => (hb n).le) E6Dissipation.ε_lim

theorem Limit.positive (hU : Limit J U) (hm : 0 < m) (hJ : Stationary μ κ m J)
    (t : ℝ≥0) (f g : bounded μ) :
    directed (U t f).val (U t g).val ≤ directed f.val g.val := by
  rcases (show 0 ≤ t from bot_le).eq_or_lt with ht|ht
  · subst t
    rw [hU.start,hU.start]
  apply le_of_tendsto (continuous_directed.continuousAt.tendsto.comp
    ((hU.endpt t ht f).prodMk_nhds (hU.endpt t ht g)))
  exact Eventually.of_forall fun n =>
    E6EulerConvergence.positive hm hJ (width_pos ht n) f g (n+1)

#print axioms Limit.time
#print axioms Limit.positive

end NonLocalLib.Application.E6EulerContinuity
