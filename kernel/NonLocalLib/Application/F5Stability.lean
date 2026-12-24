module

public import NonLocalLib.Application.F5RoundTwo
public import NonLocalLib.Kernel.Fractional
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F5 · Stability under local L¹ convergence

Caffarelli, Roquejoffre and Savin, arXiv:0905.1183v1, Theorem 3.3.
Control the cross interaction by translating the unit ball and bounding
the volume lost in each translation. Extract almost-everywhere limits
with a summable local symmetric-difference estimate.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5Stability
open MeasureTheory NonLocalLib.Application.F5 NonLocalLib.Kernel.Fractional Filter Topology Set Metric
open scoped ENNReal

variable {n : ℕ} [NeZero n] {B E : Set (Space n)} {s : ℝ} {A : ℕ → Set (Space n)}

local notation "vol" => (volume : Measure (Space n))

/-- The L¹ difference of two indicator functions on a ball is the
volume of their symmetric difference inside that ball. -/
def localL1 (A : ℕ → Set (Space n)) (E : Set (Space n)) : Prop :=
  ∀ r : ℝ, 0 < r → Tendsto
    (fun i => vol (ball 0 r ∩ symmDiff (A i) E)) atTop (𝓝 0)

omit [NeZero n] in
private theorem extract (h : localL1 A E) : ∃ f : ℕ → ℕ, setLimit (A ∘ f) E := by
  have he (i : ℕ) : ∃ j, vol (ball 0 ((i:ℝ)+1) ∩ symmDiff (A j) E) ≤ (2:ℝ≥0∞)⁻¹ ^ i :=
    (ENNReal.tendsto_nhds_zero.mp (h ((i:ℝ)+1) (by positivity)) _
      (pos_iff_ne_zero.mpr (pow_ne_zero i (ENNReal.inv_pos.mpr (by norm_num : (2:ℝ≥0∞) ≠ ∞)).ne'))).exists
  choose f hf using he
  have hsum : (∑' i : ℕ, vol (ball 0 ((i:ℝ)+1) ∩ symmDiff (A (f i)) E)) ≠ ∞ := by
    apply ne_top_of_le_ne_top _ (tsum_le_tsum hf)
    rw [ENNReal.tsum_geometric_two]
    finiteness
  refine ⟨f, ?_⟩
  filter_upwards [ae_eventually_notMem hsum] with x hx
  have hx' := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop ‖x‖)
  filter_upwards [hx, hx'] with i hi hi'
  have hm : x ∈ ball (0 : Space n) ((i:ℝ)+1) := by
    rw [mem_ball, dist_zero_right]
    linarith
  have hmem : x ∉ symmDiff (A (f i)) E := fun h => hi ⟨hm,h⟩
  rw [mem_symmDiff] at hmem
  exact ⟨fun a => Classical.byContradiction fun b => hmem (.inl ⟨a,b⟩),
    fun b => by_contra fun a => hmem (.inr ⟨b,a⟩)⟩

def lost (B : Set (Space n)) (z : Space n) := {x | x ∈ B ∧ x + z ∉ B}

private theorem shell (z : Space n) :
    let V := (vol).real (ball 0 1)
    vol (lost (ball 0 1) z) ≤ ENNReal.ofReal
      (if ‖z‖ ≤ 1 then (n:ℝ) * V * ‖z‖ else 2 * V) := by
  intro V
  have hv : 0 ≤ V := ENNReal.toReal_nonneg
  split
  next hz =>
    let B : Set (Space n) := ball 0 1
    let I : Set (Space n) := ball 0 (1-‖z‖)
    have hi : I ⊆ B := ball_subset_ball (sub_le_self _ (norm_nonneg _))
    have hsub : lost B z ⊆ B \ I := by
      rintro x ⟨hx,hz'⟩
      refine ⟨hx, fun h => hz' ?_⟩
      have h' : ‖x‖ < 1 - ‖z‖ := by simpa [I] using h
      rw [show B = ball (0 : Space n) 1 from rfl, mem_ball, dist_zero_right]
      linarith only [h', norm_add_le x z]
    have hm : (vol).real I = (1-‖z‖)^n * V := by
      unfold I V Measure.real
      rw [(vol).addHaar_ball 0 (sub_nonneg.mpr hz), ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr hz) _)]
      simp [Space]
    refine (measure_mono hsub).trans ?_
    rw [ENNReal.le_ofReal_iff_toReal_le (ne_top_of_le_ne_top measure_ball_lt_top.ne
      (measure_mono sdiff_subset)) (by positivity)]
    change (vol).real (B \ I) ≤ _
    rw [measureReal_sdiff hi measurableSet_ball measure_ball_lt_top.ne, hm]
    have ha := one_add_mul_le_pow (show -2 ≤ -‖z‖ by linarith) n
    rw [← sub_eq_add_neg] at ha
    change V - _ ≤ _
    linarith only [mul_le_mul_of_nonneg_right ha hv]
  next =>
    refine (measure_mono (show lost (ball 0 1) z ⊆ ball 0 1 from fun _ h => h.1)).trans ?_
    rw [ENNReal.le_ofReal_iff_toReal_le measure_ball_lt_top.ne (by positivity)]
    change V ≤ _
    linarith

/-- Finite cross energy follows from a linear bound on the volume lost
under small translations and a constant bound under large ones. -/
theorem finite_perimeter (hs : 0 < s) (hs' : s < 1) (hb : MeasurableSet B)
    {L V : ℝ} (hl : 0 ≤ L) (hv : 0 ≤ V)
    (bound : ∀ z : Space n, vol (lost B z) ≤
      ENNReal.ofReal (if ‖z‖ ≤ 1 then L * ‖z‖ else 2 * V)) :
    perimeter s B B ≠ ∞ := by
  have h := majorant_integrable (E := Space n) (μ := vol) hs hs' 1 L V
  have hn : Module.finrank ℝ (Space n) = n := by simp [Space]
  rw [hn] at h
  have hm := pairMeasurable s hb hb
  rw [perimeter, lintegral_prod _ hm.aemeasurable]
  let G := fun x z : Space n => pairs s B B (x, x + z)
  have hG : Measurable (Function.uncurry G) :=
    hm.comp (measurable_fst.prodMk (measurable_fst.add measurable_snd))
  have he (x : Space n) : (∫⁻ y, pairs s B B (x, y) ∂vol) = ∫⁻ z, G x z ∂vol :=
    (lintegral_add_left_eq_self (fun y => pairs s B B (x,y)) x).symm
  simp_rw [he]
  rw [lintegral_lintegral_swap hG.aemeasurable]
  refine ne_top_of_le_ne_top h.hasFiniteIntegral.ne (lintegral_mono fun z => ?_)
  let w := ‖z‖ ^ (-(n:ℝ) - s)
  let b := if ‖z‖ ≤ 1 then L * ‖z‖ else 2 * V
  have hw : 0 ≤ w := by unfold w; positivity
  have hb' : 0 ≤ b := by unfold b; split <;> positivity
  have hmeas : MeasurableSet (lost B z) :=
    hb.inter (hb.compl.preimage (measurable_id.add measurable_const))
  have heq : (fun x => G x z) = (lost B z).indicator (fun _ => ENNReal.ofReal w) := by
    funext x
    by_cases hx : x ∈ B <;> by_cases hy : x + z ∈ B <;>
      simp [G, pairs, lost, indicator, w, hx, hy]
  change (∫⁻ x, G x z ∂vol) ≤ ‖majorant n 1 s L V ‖z‖‖ₑ
  rw [heq, lintegral_indicator_const hmeas, majorant, one_mul,
    Real.eNorm_eq_ofReal (mul_nonneg hb' hw), ENNReal.ofReal_mul hb', mul_comm]
  exact mul_le_mul_left (bound z) _

theorem finite_cross (hs : 0 < s) (hs' : s < 1) :
    (∫⁻ p, cross s (ball (0 : Space n) 1) p ∂(vol).prod vol) ≠ ∞ := by
  classical
  let B := ball (0 : Space n) 1
  have hb : MeasurableSet B := measurableSet_ball
  have hv : 0 ≤ (vol).real B := ENNReal.toReal_nonneg
  have hf : perimeter s B B ≠ ∞ :=
    finite_perimeter hs hs' hb (mul_nonneg (Nat.cast_nonneg n) hv) hv shell
  have he : pairs s B Bᶜ = fun p => pairs s B B p.swap := by
    funext p
    by_cases hx : p.1 ∈ B <;> by_cases hy : p.2 ∈ B <;>
      simp [pairs, indicator, hx, hy, norm_sub_rev p.2 p.1]
  change (∫⁻ p, pairs s B B p + pairs s B Bᶜ p ∂(vol).prod vol) ≠ ∞
  rw [lintegral_add_left (pairMeasurable s hb hb), he, lintegral_prod_swap]
  exact ENNReal.add_ne_top.mpr ⟨hf,hf⟩

-- claim: F5-t3-3@1
/-- Theorem 3.3 on p. 5. Minima on the unit ball with varying exterior
data are stable under local convergence of the indicator functions in L¹.
Both optimality of the limit and convergence of the perimeters follow. -/
theorem stability (hs : 0 < s) (hs' : s < 1) (he : MeasurableSet E)
    (ha : ∀ j, MeasurableSet (A j)) (h : localL1 A E)
    (hmin : ∀ j, IsMinOn (perimeter s (ball 0 1)) (admissible (ball 0 1) (A j)) (A j)) :
    IsMinOn (perimeter s (ball 0 1)) (admissible (ball 0 1) E) E ∧
      Tendsto (fun j => perimeter s (ball 0 1) (A j)) atTop
        (𝓝 (perimeter s (ball 0 1) E)) := by
  have hb : MeasurableSet (ball (0 : Space n) 1) := measurableSet_ball
  have hf := finite_cross (n := n) hs hs'
  constructor
  · obtain ⟨φ, hφ⟩ := extract h
    exact (limitMinimizer s hb he (fun j => ha (φ j)) hφ hf (fun j => hmin (φ j))).1
  apply tendsto_of_subseq_tendsto
  intro f hf'
  have h' : localL1 (A ∘ f) E := fun r hr => (h r hr).comp hf'
  obtain ⟨φ, hφ⟩ := extract h'
  exact ⟨φ, (limitMinimizer s hb he (fun j => ha (f (φ j))) hφ hf
    (fun j => hmin (f (φ j)))).2⟩

#print axioms stability

end NonLocalLib.Application.F5Stability
