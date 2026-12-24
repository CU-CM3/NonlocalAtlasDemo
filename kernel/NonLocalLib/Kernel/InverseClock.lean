module
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-!
# Occupation under an independent inverse clock

For increasing right-continuous paths the sublevel sets of the inverse
clock are explicit intervals. This gives its averaged occupation measure
from first moments, with no density formula and no continuity assumption
across jumps from the left. All integrands can be nonnegative extended reals.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.InverseClock
open MeasureTheory Set Filter Topology
open scoped ENNReal

structure Path (S : ℝ → ℝ) : Prop where
  start : S 0 = 0
  rising : StrictMonoOn S (Ici 0)
  right : ∀ r ≥ 0, ContinuousWithinAt S (Ici r) r
  unbounded : ∀ t, ∃ r > 0, t < S r

/-- First strict passage into the open upper half-line. -/
def inverse (S : ℝ → ℝ) (t : ℝ) : ℝ := sInf {r | 0 < r ∧ t < S r}

variable {S : ℝ → ℝ} {r t : ℝ}

theorem Path.inverse_nonneg (h : Path S) (t : ℝ) : 0 ≤ inverse S t :=
  le_csInf (h.unbounded t) fun _ hr => hr.1.le

/-- Right continuity handles strict passage. Strict increase handles
the possible equality between t and the level S r. -/
theorem Path.inverse_le_iff (h : Path S) (hr : 0 ≤ r) :
    inverse S t ≤ r ↔ t ≤ S r := by
  constructor
  · intro hi
    by_contra! ht
    obtain ⟨δ, hδ, hd⟩ := Metric.continuousWithinAt_iff.mp (h.right r hr) (t - S r)
      (sub_pos.mpr ht)
    have hxy : r < r + δ / 2 := lt_add_of_pos_right _ (half_pos hδ)
    have hs := hd (show r + δ/2 ∈ Ici r from hxy.le) (by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]
      linarith)
    rw [Real.dist_eq] at hs
    have hu : S (r + δ/2) < t := by linarith [(abs_lt.mp hs).2]
    have hl : r + δ/2 ≤ inverse S t := by
      refine le_csInf (h.unbounded t) (fun x hx => ?_)
      exact le_of_not_gt fun hlt =>
        hu.not_ge (hx.2.le.trans (h.rising hx.1.le (hr.trans hxy.le) hlt).le)
    exact hxy.not_ge (hl.trans hi)
  · intro ht
    apply le_of_forall_pos_le_add
    intro ε he
    have he' := lt_add_of_pos_right r he
    exact csInf_le ⟨0, fun _ hx => hx.1.le⟩
      ⟨hr.trans_lt he', ht.trans_lt (h.rising hr (hr.trans he'.le) he')⟩

theorem Path.inverse_pos (h : Path S) (ht : 0 < t) : 0 < inverse S t := by
  rw [← not_le, h.inverse_le_iff le_rfl, h.start]
  exact ht.not_ge

theorem Path.inverse_monotone (h : Path S) : Monotone (inverse S) := by
  intro s t hst
  exact (h.inverse_le_iff (h.inverse_nonneg t)).mpr
    (hst.trans ((h.inverse_le_iff (h.inverse_nonneg t)).mp le_rfl))

theorem Path.inverse_measurable (h : Path S) : Measurable (inverse S) :=
  h.inverse_monotone.measurable

variable {Ω : Type*} [MeasurableSpace Ω] {U : Ω → ℝ → ℝ} {P : Measure Ω} {m : ℝ≥0∞}

abbrev time : Measure ℝ := volume.restrict (Ioi 0)

def read (U : Ω → ℝ → ℝ) (p : Ω × ℝ) := inverse (U p.1) p.2

structure Model (P : Measure Ω) (U : Ω → ℝ → ℝ) (m : ℝ≥0∞) : Prop where
  paths : ∀ ω, Path (U ω)
  measurable : ∀ r ≥ 0, Measurable (fun ω => U ω r)
  finite : m ≠ ∞
  mean : ∀ r ≥ 0, (∫⁻ ω, ENNReal.ofReal (U ω r) ∂P) = m * ENNReal.ofReal r

/-- Linear first moments follow from stationary increments in law.
Independence of increments is unnecessary for this step. -/
theorem Model.of_stationary (hp : ∀ ω, Path (U ω))
    (hU : ∀ r ≥ 0, Measurable (fun ω => U ω r))
    (hstat : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      P.map (fun ω => U ω (s+t) - U ω s) = P.map (fun ω => U ω t))
    (hf : (∫⁻ ω, ENNReal.ofReal (U ω 1) ∂P) ≠ ∞) :
    Model P U (∫⁻ ω, ENNReal.ofReal (U ω 1) ∂P) := by
  let M := fun r => ∫⁻ ω, ENNReal.ofReal (U ω r) ∂P
  have mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : M s ≤ M t :=
    lintegral_mono fun ω => ENNReal.ofReal_le_ofReal
      ((hp ω).rising.monotoneOn hs (hs.trans hst) hst)
  have hadd {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : M (s+t) = M s + M t := by
    have hm : Measurable (fun ω => U ω (s+t) - U ω s) := (hU (s+t) (add_nonneg hs ht)).sub (hU s hs)
    have hinc : (∫⁻ ω, ENNReal.ofReal (U ω (s+t) - U ω s) ∂P) = M t := by
      have he : Measurable ENNReal.ofReal := measurable_id.ennreal_ofReal
      unfold M
      rw [← lintegral_map he hm, hstat s t hs ht, lintegral_map he (hU t ht)]
    rw [← hinc]
    change _ = (∫⁻ ω, ENNReal.ofReal (U ω s) ∂P) + _
    rw [← lintegral_add_left (hU s hs).ennreal_ofReal]
    apply lintegral_congr
    intro ω
    have hs' : 0 ≤ U ω s := (hp ω).start ▸ (hp ω).rising.monotoneOn le_rfl hs hs
    have ht' := (hp ω).rising.monotoneOn hs (add_nonneg hs ht) (le_add_of_nonneg_right ht)
    rw [← ENNReal.ofReal_add hs' (sub_nonneg.mpr ht'), add_sub_cancel]
  have hmul (n : ℕ) (s : ℝ) (hs : 0 ≤ s) : M (n * s) = n * M s := by
    induction n with
    | zero => simp [M, fun ω => (hp ω).start]
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, hadd (mul_nonneg (Nat.cast_nonneg _) hs) hs,
        ih, Nat.cast_succ, add_mul, one_mul]
  have hn (n : ℕ) : M n = n * M 1 := by simpa using hmul n 1 zero_le_one
  have fin (s : ℝ) (hs : 0 ≤ s) : M s ≠ ∞ := by
    obtain ⟨n, h⟩ := exists_nat_gt s
    exact ((mono hs h.le).trans_lt (lt_top_iff_ne_top.mpr
      (by rw [hn]; exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hf))).ne
  refine ⟨hp, hU, hf, fun r hr => ?_⟩
  have he : (M r).toReal = (M 1).toReal * r := by
    apply sub_eq_zero.mp
    apply abs_eq_zero.mp
    refine le_antisymm (le_of_forall_pos_le_add (fun ε hε => ?_)) (abs_nonneg _)
    rw [zero_add]
    obtain ⟨n, hn'⟩ := exists_nat_gt ((M 1).toReal / ε)
    have hn0 : 0 < (n : ℝ) := (div_nonneg ENNReal.toReal_nonneg hε.le).trans_lt hn'
    have he' := (div_lt_iff₀ hε).mp hn'
    let l := ⌊(n:ℝ) * r⌋₊
    have hl : (l : ℝ) ≤ (n:ℝ) * r := Nat.floor_le (mul_nonneg hn0.le hr)
    have hu : (n:ℝ) * r < (l : ℝ) + 1 := Nat.lt_floor_add_one _
    have hlo := ENNReal.toReal_mono (fin _ (mul_nonneg hn0.le hr))
      (mono (Nat.cast_nonneg _) hl)
    have hhi := ENNReal.toReal_mono (fin ((l+1:ℕ) : ℝ) (Nat.cast_nonneg _))
      (mono (mul_nonneg hn0.le hr) (by simpa using hu.le))
    rw [hn, hmul n r hr, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_natCast, ENNReal.toReal_natCast] at hlo
    rw [hmul n r hr, hn, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_natCast, ENNReal.toReal_natCast, Nat.cast_succ] at hhi
    have ml := mul_le_mul_of_nonneg_right hl (ENNReal.toReal_nonneg (a := M 1))
    have mu := mul_le_mul_of_nonneg_right hu.le (ENNReal.toReal_nonneg (a := M 1))
    apply (mul_le_mul_iff_right₀ hn0).mp
    rw [← abs_of_pos hn0, ← abs_mul, abs_of_pos hn0]
    exact abs_le.mpr ⟨by linarith only [hlo, mu, he'], by linarith only [hhi, ml, he']⟩
  change M r = M 1 * ENNReal.ofReal r
  rw [← ENNReal.ofReal_toReal (fin r hr), he,
    ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hf]

theorem Model.read_measurable (a : Model P U m) : Measurable (read U) := by
  apply measurable_of_Iic
  intro r
  by_cases hr : 0 ≤ r
  · have he : read U ⁻¹' Iic r = {p : Ω × ℝ | p.2 ≤ U p.1 r} := by
      ext p
      exact (a.paths p.1).inverse_le_iff hr
    rw [he]
    exact measurableSet_le measurable_snd ((a.measurable r hr).comp measurable_fst)
  · have he : read U ⁻¹' Iic r = ∅ := Set.eq_empty_of_forall_notMem
      fun p hp => hr (((a.paths p.1).inverse_nonneg p.2).trans hp)
    rw [he]
    exact MeasurableSet.empty

theorem time_Iic (r : ℝ) : time (Iic r) = ENNReal.ofReal r := by
  rw [time, Measure.restrict_apply measurableSet_Iic, Iic_inter_Ioi, Real.volume_Ioc, sub_zero]

theorem Model.mass (a : Model P U m) (r : ℝ) :
    ((P.prod time).map (read U)) (Iic r) = m * ENNReal.ofReal r := by
  rw [Measure.map_apply a.read_measurable measurableSet_Iic,
    Measure.prod_apply (a.read_measurable measurableSet_Iic)]
  by_cases hr : 0 ≤ r
  · rw [← a.mean r hr]
    apply lintegral_congr
    intro ω
    have he : Prod.mk ω ⁻¹' (read U ⁻¹' Iic r) = Iic (U ω r) := by
      ext t
      exact (a.paths ω).inverse_le_iff hr
    rw [he, time_Iic]
  · rw [ENNReal.ofReal_of_nonpos (le_of_not_ge hr), mul_zero]
    have he (ω : Ω) : Prod.mk ω ⁻¹' (read U ⁻¹' Iic r) = ∅ :=
      Set.eq_empty_of_forall_notMem fun t ht => hr (((a.paths ω).inverse_nonneg t).trans ht)
    simp [he]

/-- The mean pushforward of positive Lebesgue time by the inverse clock. -/
theorem Model.occupation (a : Model P U m) :
    (P.prod time).map (read U) = m • time := by
  let A := (P.prod time).map (read U)
  let D := m • time
  have he (r : ℝ) : A (Iic r) = D (Iic r) := by
    rw [show A (Iic r) = _ from a.mass r, show D = m • time from rfl, smul_apply,
      time_Iic, smul_eq_mul]
  have hf (r : ℝ) : A (Iic r) ≠ ∞ := by
    rw [show A (Iic r) = _ from a.mass r]
    exact ENNReal.mul_ne_top a.finite ENNReal.ofReal_lt_top.ne
  apply Measure.ext_of_Ioc' A D
  · intro s r _
    exact ((measure_mono (show Ioc s r ⊆ Iic r from Ioc_subset_Iic_self)).trans_lt
      (lt_top_iff_ne_top.mpr (hf r))).ne
  · intro s r hsr
    have hs := Iic_subset_Iic.mpr hsr.le
    rw [← Iic_sdiff_Iic, measure_sdiff hs measurableSet_Iic.nullMeasurableSet (hf s),
      measure_sdiff hs measurableSet_Iic.nullMeasurableSet ((he s).symm ▸ hf s), he s, he r]

theorem Model.average (a : Model P U m) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ω, ∫⁻ t, f (inverse (U ω) t) ∂time ∂P) = m * ∫⁻ r, f r ∂time := by
  change (∫⁻ ω, ∫⁻ t, (f ∘ read U) (ω,t) ∂time ∂P) = _
  rw [← lintegral_prod _ (hf.comp a.read_measurable).aemeasurable]
  change (∫⁻ p, f (read U p) ∂P.prod time) = _
  rw [← lintegral_map hf a.read_measurable, a.occupation, lintegral_smul_measure, smul_eq_mul]

/-- The stopped identity uses the equality of sublevel sets, so a jump
of U at the stopping argument requires no change of variables for a
Stieltjes integral. -/
theorem Model.stopped (a : Model P U m) (hr : 0 ≤ r) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ ω, ∫⁻ t in Ioc 0 (U ω r), f (inverse (U ω) t) ∂volume ∂P) =
      m * ∫⁻ s in Ioc 0 r, f s := by
  have h := a.average (hf.indicator (measurableSet_Iic (a := r)))
  have hs (ω : Ω) : (fun t => (Iic r).indicator f (inverse (U ω) t)) =
      (Iic (U ω r)).indicator (fun t => f (inverse (U ω) t)) := by
    funext t
    simp only [indicator, mem_Iic, (a.paths ω).inverse_le_iff hr]
  simp_rw [hs, lintegral_indicator measurableSet_Iic, time,
    Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioi] at h
  exact h

end NonLocalLib.Kernel.InverseClock
