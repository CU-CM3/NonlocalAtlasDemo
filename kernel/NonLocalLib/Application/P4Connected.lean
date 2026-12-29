module

public import NonLocalLib.Application.P4Directions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P4 · Extending local control through a connected body

An open set where displacements vanish gives the first estimate.
A short-bond comparison propagates it, then a finite covering fixes
one constant for all displacements.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P4.Body

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

/-! ## Local quantitative control and unions -/

section

variable {s : Set V} {w : V → V → ℝ} {κ η : V → ℝ} {u v : V → V}
variable {a : V → ℝ} {r : ℝ} {W X : Set V}
variable {T : Set V} {A : (V → V) → Prop}

/-- The constant in a patch estimate is uniform over the whole family. -/
def Controlled (s : Set V) (w : V → V → ℝ) (A : (V → V) → Prop)
    (W : Set V) : Prop :=
  W ⊆ s ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ u, A u → MemLp u 2 (dom s) →
    squared W u ≤ C * longitudinal s w u

theorem local_sq (hu : MemLp u 2 (dom s)) (h : W ⊆ s) :
    Integrable (fun x => ‖u x‖ ^ 2) (dom W) :=
  ((memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu).mono_measure
    (Measure.restrict_mono_set _ h)

theorem longitudinal_nonneg (H : Material s w κ η) (u : V → V) :
    0 ≤ longitudinal s w u := integral_nonneg (strain_nonneg H u)

theorem Controlled.empty : Controlled s w A ∅ :=
  ⟨empty_subset s,0,le_rfl,fun _ _ _ => by simp [squared]⟩

theorem Controlled.subset (h : Controlled s w A W) (ht : T ⊆ W) : Controlled s w A T := by
  obtain ⟨hw,C,hC,h⟩ := h
  refine ⟨ht.trans hw,C,hC,fun u ha hu => ?_⟩
  exact (integral_mono_measure (Measure.restrict_mono_set _ ht)
    (ae_of_all _ fun _ => sq_nonneg _) (local_sq hu hw)).trans (h u ha hu)

theorem Controlled.union (h : Controlled s w A W) (h' : Controlled s w A T) :
    Controlled s w A (W ∪ T) := by
  obtain ⟨hw,C,hC,h⟩ := h
  obtain ⟨ht,D,hD,k⟩ := h'
  refine ⟨union_subset hw ht,C+D,add_nonneg hC hD,fun u ha hu => ?_⟩
  refine (integral_mono_measure (Measure.restrict_union_le W T)
    (ae_of_all _ fun _ => sq_nonneg _) ((local_sq hu hw).add_measure (local_sq hu ht))).trans ?_
  rw [integral_add_measure (local_sq hu hw) (local_sq hu ht),add_mul]
  exact add_le_add (h u ha hu) (k u ha hu)

/-- An open patch of prescribed zero displacement provides the initial estimate. -/
theorem zero_patch (hw : W ⊆ s) (hz : ∀ u, A u → ∀ᵐ y ∂dom W, u y = 0) :
    Controlled s w A W := by
  refine ⟨hw,0,le_rfl,fun u ha _ => ?_⟩
  rw [zero_mul,squared]
  refine le_of_eq ((integral_congr_ae (g:=fun _ => (0:ℝ)) ?_).trans (integral_zero _ _))
  filter_upwards [hz u ha] with y hy
  simp [hy]

theorem spread_estimate (H : Material s w κ η) (hw : W ⊆ s) (ho : IsOpen W)
    (hc : IsCompact X) (hx : ∀ x ∈ X, (W ∩ ball x H.r).Nonempty) :
    ∃ c > 0, ∀ u, MemLp u 2 (dom s) → ∀ᵐ x ∂dom s, x ∈ X →
      c * ‖u x‖ ^ 2 ≤ bondFactor H * strain (dom s) w (projected u) x +
        2 * H.r ^ 2 * squared W u := by
  have := H.rows.finite
  have hd : Damping W (fun _ => 1) :=
    ⟨aestronglyMeasurable_const,fun _ => one_pos,fun _ => le_rfl⟩
  obtain ⟨c,hc',h⟩ := sample_frame hd ho (H.rows.bounded.subset hw) H.rows.range_pos hc hx
  refine ⟨c,hc',fun u hu => ?_⟩
  have hi := jump_integrable H hu
  have hr : FiniteRows s w u := ((integrable_prod_iff hi.aestronglyMeasurable).mp hi).1
  filter_upwards [ae_restrict_mem (μ:=volume) H.rows.opened.measurableSet,hr] with x hxs he
  intro hxx
  have hk : Integrable (fun y => 1 * ‖u y‖ ^ 2) (dom W) := by simpa using local_sq hu hw
  simpa only [one_mul,squared] using
    (h x hxx (u x)).trans (spread_row H hd hw ho hxs he hk)

#print axioms local_sq
#print axioms longitudinal_nonneg
#print axioms Controlled.empty
#print axioms Controlled.subset
#print axioms Controlled.union
#print axioms zero_patch
#print axioms spread_estimate

end

/-! ## Propagation of control by an interaction radius -/

section

variable {s : Set V} {w : V → V → ℝ} {κ η : V → ℝ} {u v : V → V}
variable {a : V → ℝ} {r : ℝ} {W X : Set V}
variable {T : Set V} {A : (V → V) → Prop}

theorem Controlled.spread (H : Material s w κ η) (h : Controlled s w A W) (ho : IsOpen W)
    (hc : IsCompact X) (hx : ∀ x ∈ X, (W ∩ ball x H.r).Nonempty)
    (ht : T ⊆ s) (ht' : T ⊆ X) (hm : MeasurableSet T) :
    Controlled s w A T := by
  have := H.rows.finite
  have : IsFiniteMeasure (dom T) := isFiniteMeasure_restrict.mpr
    (H.rows.bounded.subset ht).measure_lt_top.ne
  obtain ⟨hw,C,hC,h⟩ := h
  obtain ⟨c,hc',hsp⟩ := spread_estimate H hw ho hc hx
  have hb := factor_nonneg H
  refine ⟨ht,(bondFactor H + volume.real T * (2 * H.r ^ 2 * C)) / c,by positivity,
    fun u ha hu => ?_⟩
  have hq : Integrable (strain (dom s) w (projected u)) (dom s) :=
    (jump_integrable H hu).integral_prod_left
  have hh := Measure.restrict_mono_set (volume : Measure V) ht
  have hk := (hq.mono_measure hh).const_mul (bondFactor H)
  have hj : Integrable (fun _ => 2 * H.r ^ 2 * squared W u) (dom T) := integrable_const _
  have hi := integral_mono_ae ((local_sq hu ht).const_mul c) (hk.add hj) (by
    filter_upwards [ae_restrict_mem (μ:=volume) hm,
      ae_restrict_of_ae_restrict_of_subset ht (hsp u hu)] with x hx' he
    exact he (ht' hx'))
  simp only [Pi.add_apply,integral_add hk hj,integral_const_mul] at hi
  rw [setIntegral_const,smul_eq_mul] at hi
  have hle := integral_mono_measure hh (ae_of_all _ (strain_nonneg H u)) hq
  rw [div_mul_eq_mul_div,le_div_iff₀' hc',add_mul]
  refine hi.trans (add_le_add (mul_le_mul_of_nonneg_left hle hb) ?_)
  rw [mul_assoc (volume.real T),mul_assoc (2 * H.r ^ 2) C,
    mul_left_comm (2 * H.r ^ 2) (volume.real T)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (h u ha hu) (by positivity : 0 ≤ 2 * H.r ^ 2)) measureReal_nonneg

theorem Controlled.ball (H : Material s w κ η) (h : Controlled s w A W) (ho : IsOpen W)
    {y : V} (hy : y ∈ W) : Controlled s w A (s ∩ Metric.ball y (H.r/2)) := by
  apply Controlled.spread H h ho (isCompact_closedBall y (H.r/2)) _ inter_subset_left
    (inter_subset_right.trans ball_subset_closedBall)
    (H.rows.opened.measurableSet.inter measurableSet_ball)
  intro x hx
  refine ⟨y,hy,mem_ball.mpr ?_⟩
  rw [dist_comm]
  exact (mem_closedBall.mp hx).trans_lt (half_lt_self H.rows.range_pos)

/-- Set of centres which have already been reached. -/
def reached (s : Set V) (w : V → V → ℝ) (A : (V → V) → Prop) : Set V :=
  {x | ∃ W, IsOpen W ∧ Controlled s w A W ∧ x ∈ W}

theorem reached_open : IsOpen (reached s w A) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro x ⟨W,ho,hw,hx⟩
  exact ⟨W,fun y hy => ⟨W,ho,hw,hy⟩,ho,hx⟩

theorem nearby (H : Material s w κ η) {y : V} (hy : y ∈ reached s w A) :
    Controlled s w A (s ∩ Metric.ball y (H.r/2)) := by
  obtain ⟨W,ho,hw,h⟩ := hy
  exact hw.ball H ho h

theorem unreached_open (H : Material s w κ η) : IsOpen (s \ reached s w A) := by
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  refine ⟨s ∩ Metric.ball x (H.r/2),?_, H.rows.opened.inter isOpen_ball,
    hx.1, mem_ball_self (half_pos H.rows.range_pos)⟩
  intro y hy
  refine ⟨hy.1, fun hr => hx.2 ?_⟩
  exact ⟨_,H.rows.opened.inter isOpen_ball,nearby H hr,hx.1,
    mem_ball.mpr ((dist_comm x y).trans_lt (mem_ball.mp hy.2))⟩

theorem reach_all (H : Material s w κ η) (hs : IsPreconnected s) (h : Controlled s w A W)
    (ho : IsOpen W) (hne : W.Nonempty) : s ⊆ reached s w A := by
  obtain ⟨y,hy⟩ := hne
  rcases isPreconnected_iff_subset_of_disjoint.mp hs (reached s w A) _ reached_open
      (unreached_open (A:=A) H) (fun x hx => or_iff_not_imp_left.mpr fun hn => ⟨hx,hn⟩) (eq_empty_of_forall_notMem fun _ hx => hx.2.2.2 hx.2.1)
    with hr|hr
  · exact hr
  exact (False.elim ((hr (h.1 hy)).2 ⟨W,ho,h,hy⟩))

#print axioms Controlled.spread
#print axioms Controlled.ball
#print axioms reached_open
#print axioms nearby
#print axioms unreached_open
#print axioms reach_all

end

/-! ## From one nonempty open patch to the whole body -/

section

variable {s : Set V} {w : V → V → ℝ} {κ η : V → ℝ} {u v : V → V}
variable {a : V → ℝ} {r : ℝ} {W X : Set V}
variable {T : Set V} {A : (V → V) → Prop}

/-- Compactness is only used for the finite patch argument. Thus the
constant obtained here is independent of every admissible u. -/
theorem global_control (H : Material s w κ η) (hs : IsPreconnected s)
    (h : Controlled s w A W) (ho : IsOpen W) (hne : W.Nonempty) :
    Controlled s w A s := by
  have ha := reach_all H hs h ho hne
  have hp : Controlled s w A (s ∩ closure s) := by
    apply H.rows.bounded.isCompact_closure.induction_on
      (p := fun T => Controlled s w A (s ∩ T))
    · simpa using (Controlled.empty (s:=s) (w:=w) (A:=A))
    · intro U T hut ht
      exact ht.subset (inter_subset_inter_right s hut)
    · intro U T hu ht
      rw [inter_union_distrib_left]
      exact hu.union ht
    intro x hx
    obtain ⟨y,hy,hd⟩ := Metric.mem_closure_iff.mp hx _ (half_pos H.rows.range_pos)
    exact ⟨Metric.ball y (H.r/2), mem_nhdsWithin_of_mem_nhds
      (isOpen_ball.mem_nhds (mem_ball.mpr hd)),nearby H (ha hy)⟩
  exact hp.subset (subset_inter (Subset.refl _) subset_closure)

theorem energy_nonneg (H : Material s w κ η) (hs : s.Nonempty) (h : EnergyClass s w κ η u) :
    0 ≤ energy s w κ η u := by
  obtain ⟨F⟩ := factors H hs
  exact (mul_nonneg F.pos.le (longitudinal_nonneg H u)).trans (lower_energy H F h).2

theorem to_energy (H : Material s w κ η) (hs : s.Nonempty) (hc : Controlled s w A s) :
    ∃ C > 0, ∀ u, A u → EnergyClass s w κ η u →
      MemLp u 2 (dom s) ∧ squared s u ≤ C * energy s w κ η u := by
  obtain ⟨_,B,hb,h⟩ := hc
  obtain ⟨F⟩ := factors H hs
  have hp := F.pos
  refine ⟨(B+1)/F.L,by positivity,fun u ha hu => ?_⟩
  have hi := energy_memLp H hs hu
  refine ⟨hi, (h u ha hi).trans ?_⟩
  rw [div_mul_eq_mul_div,mul_div_assoc]
  exact mul_le_mul (by linarith) ((le_div_iff₀' hp).mpr (lower_energy H F hu).2)
    (longitudinal_nonneg H u) (by positivity)

#print axioms global_control
#print axioms energy_nonneg
#print axioms to_energy

end

/-! ## Volumes fixed at zero and the physical energy norm -/

section

variable {s : Set V} {w : V → V → ℝ} {κ η : V → ℝ} {u v : V → V}

def L2size (s : Set V) (u : V → V) := Real.sqrt (squared s u)

def elasticNorm (s : Set V) (w : V → V → ℝ) (κ η : V → ℝ) (u : V → V) :=
  Real.sqrt (energy s w κ η u)

def fixedOn (I : Set V) (u : V → V) := ∀ᵐ x ∂dom I, u x = 0

theorem root_bound {C x y : ℝ} (hc : 0 < C) (h : x ≤ C * y) :
    Real.sqrt x ≤ Real.sqrt C * Real.sqrt y :=
  (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_mul hc.le y)

/-- The space U in (18), with membership expressed by finite
Lebesgue integrals, and with its volume-constrained subspace still to be
specified. In particular the lower statement is not conditional on L². -/
theorem energy_iff (H : Material s w κ η) (hs : s.Nonempty) (u : V → V) :
    EnergyClass s w κ η u ↔ MemLp u 2 (dom s) := by
  obtain ⟨F⟩ := factors H hs
  exact ⟨energy_memLp H hs,fun h => (upper_energy H F h).1⟩

-- claim: P4-result-5@1
/-- (31) with the homogeneous volume constraint. The constant does not
depend on the displacement or on a pre-assumed spectral gap. -/
theorem korn_fixed (H : Material s w κ η) (hs : IsConnected s)
    (I : Set V) (hi : I ⊆ s) (ho : (interior I).Nonempty) :
    ∃ c > 0, ∀ u, fixedOn I u → EnergyClass s w κ η u →
      c * L2size s u ≤ elasticNorm s w κ η u := by
  have h₀ : Controlled s w (fixedOn I) (interior I) :=
    zero_patch (interior_subset.trans hi) (fun _ hz =>
      ae_restrict_of_ae_restrict_of_subset interior_subset hz)
  have h₁ := global_control H hs.isPreconnected h₀ isOpen_interior ho
  obtain ⟨C,hC,h⟩ := to_energy H hs.nonempty h₁
  refine ⟨(Real.sqrt C)⁻¹,by positivity, fun u hf hu => ?_⟩
  exact (inv_mul_le_iff₀ (by positivity : 0 < Real.sqrt C)).mpr
    (root_bound hC (h u hf hu).2)

/-- The upper bound holds on all of L². -/
theorem upper_norm (H : Material s w κ η) (hs : s.Nonempty) :
    ∃ C > 0, ∀ u, MemLp u 2 (dom s) → elasticNorm s w κ η u ≤ C * L2size s u := by
  obtain ⟨D,hD,h⟩ := squared_upper H hs
  exact ⟨Real.sqrt D,by positivity,fun u hu => root_bound hD (h u hu).2⟩

#print axioms root_bound
#print axioms energy_iff
#print axioms korn_fixed
#print axioms upper_norm

end

end NonLocalLib.Application.P4.Body
