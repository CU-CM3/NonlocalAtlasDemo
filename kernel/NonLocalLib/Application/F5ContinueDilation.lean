module

public import NonLocalLib.Application.F5Control
public import NonLocalLib.Application.F5Density
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Positive dilations of the actual nonlocal perimeter

Rescaling the pair measure and the singular weight gives the power
n−s, with no boundedness assumption on the competing phases.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.Blowup
open MeasureTheory Set Filter Topology Metric
open NonLocalLib.Application.F5Stability NonLocalLib.Application.F5Density
open NonLocalLib.Application.F5Control NonLocalLib.Application.F5Layer
open scoped RealInnerProductSpace ENNReal Pointwise Classical

variable {n : ℕ} {s r R : ℝ} {B E F : Set (Space n)}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "π₂" => Measure.prod vol vol

theorem measurable_dilate (hr : 0 < r) (h : MeasurableSet E) : MeasurableSet (r • E) := by
  have eq : r • E = (fun z => r⁻¹ • z) ⁻¹' E := by
    ext z
    exact mem_smul_set_iff_inv_smul_mem₀ hr.ne' E z
  rw [eq]
  exact h.preimage (by fun_prop)

theorem dilate_ball (hr : 0 < r) (x : X) (R : ℝ) :
    r • ball x R = ball (r • x) (r*R) := by
  rw [_root_.smul_ball hr.ne',Real.norm_of_nonneg hr.le]

theorem dilate_unit (hr : 0 < r) (n : ℕ) :
    r • ball (0:Space n) 1 = ball 0 r := by
  rw [dilate_ball hr,smul_zero,mul_one]

theorem pairs_dilate (hr : 0 < r) (s : ℝ) (B E : Set X) (p : X × X) :
    pairs s (r • B) (r • E) (r • p) =
      ENNReal.ofReal (r ^ (-(n:ℝ)-s)) * pairs s B E p := by
  change pairs s (r • B) (r • E) (r • p.1,r • p.2) = _
  have h : ((r • p.1,r • p.2) ∈ {q : X × X | q.1 ∈ r • E ∧ q.2 ∉ r • E ∧
      (q.1 ∈ r • B ∨ q.2 ∈ r • B)}) ↔
      p ∈ {q : X × X | q.1 ∈ E ∧ q.2 ∉ E ∧ (q.1 ∈ B ∨ q.2 ∈ B)} := by
    simp [smul_mem_smul_set_iff₀ hr.ne']
  by_cases hp : p ∈ {q : X × X | q.1 ∈ E ∧ q.2 ∉ E ∧ (q.1 ∈ B ∨ q.2 ∈ B)}
  · rw [pairs,pairs,indicator_of_mem (h.mpr hp),indicator_of_mem hp,← smul_sub,
      norm_smul,Real.norm_of_nonneg hr.le,Real.mul_rpow hr.le (norm_nonneg _),
      ENNReal.ofReal_mul (Real.rpow_pos_of_pos hr _).le]
  rw [pairs,pairs,indicator_of_notMem (mt h.mp hp),indicator_of_notMem hp,mul_zero]

theorem perimeter_dilate (hr : 0 < r) (s : ℝ) (hb : MeasurableSet B) (he : MeasurableSet E) :
    perimeter s (r • B) (r • E) = ENNReal.ofReal (r ^ ((n:ℝ)-s)) * perimeter s B E := by
  let f : X × X → ℝ≥0∞ := pairs s (r • B) (r • E)
  have hm := pairMeasurable s (measurable_dilate hr hb) (measurable_dilate hr he)
  have h := lintegral_map (μ:=π₂) hm (show Measurable (fun p : X × X => r • p) by fun_prop)
  have hd : Module.finrank ℝ (X × X) = n+n := by simp [Module.finrank_prod,Space]
  rw [Measure.map_addHaar_smul π₂ hr.ne',hd,abs_of_pos (by positivity : 0 < (r^(n+n))⁻¹),
    lintegral_smul_measure,smul_eq_mul] at h
  simp only [pairs_dilate hr] at h
  rw [lintegral_const_mul _ (pairMeasurable s hb he)] at h
  have hp : ENNReal.ofReal ((r^(n+n))⁻¹) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  apply (ENNReal.mul_right_inj hp ENNReal.ofReal_ne_top).mp
  unfold perimeter
  rw [h,← mul_assoc,← ENNReal.ofReal_mul (by positivity)]
  have hh : (r^(n+n))⁻¹ * r^((n:ℝ)-s) = r^(-(n:ℝ)-s) := by
    rw [← Real.rpow_natCast r (n+n),← Real.rpow_neg hr.le,← Real.rpow_add hr]
    push_cast; ring_nf
  rw [hh]

theorem dilate_min (hr : 0 < r) (hb : MeasurableSet B) (he : MeasurableSet E)
    (h : Minimal s B E) : Minimal s (r • B) (r • E) := by
  constructor
  · rw [perimeter_dilate hr s hb he]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top h.1
  intro F hf
  let G := r⁻¹ • F
  have hg : MeasurableSet G := measurable_dilate (inv_pos.mpr hr) hf.1
  have e : r • G = F := smul_inv_smul₀ hr.ne' F
  have ha : G ∈ admissible B E := by
    refine ⟨hg,?_⟩
    intro z hz
    rw [← smul_mem_smul_set_iff₀ hr.ne' G z,e,hf.2 (r • z) (mt
      (smul_mem_smul_set_iff₀ hr.ne' B z).mp hz),smul_mem_smul_set_iff₀ hr.ne']
  change perimeter s (r • B) (r • E) ≤ perimeter s (r • B) F
  rw [← e,perimeter_dilate hr s hb he,perimeter_dilate hr s hb hg]
  exact mul_le_mul_right (h.2 ha) _

theorem dilate_boundary (hr : 0 < r) {x : X} (h : Boundary x E) :
    Boundary (r • x) (r • E) := by
  intro ρ hρ
  have hm := h (ρ/r) (div_pos hρ hr)
  have eq : (r • E)ᶜ = r • Eᶜ := by
    ext z
    simp only [mem_compl_iff,mem_smul_set_iff_inv_smul_mem₀ hr.ne']
  have eq' : ball (r • x) ρ = r • ball x (ρ/r) := by
    rw [dilate_ball hr,mul_div_cancel₀ _ hr.ne']
  rw [eq,eq',← smul_set_inter₀ hr.ne',← smul_set_inter₀ hr.ne',
    Measure.addHaar_smul_of_nonneg volume hr.le,Measure.addHaar_smul_of_nonneg volume hr.le]
  exact ⟨pos_iff_ne_zero.mpr (mul_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne' hm.1.ne'),
    pos_iff_ne_zero.mpr (mul_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne' hm.2.ne')⟩

/-- Minimizing perimeter in a ball implies minimizing in every
measurable subdomain. The cancellation uses finiteness only for E. -/
theorem shrink {D : Set X} (hb : MeasurableSet B) (he : MeasurableSet E) (h : Minimal s B E) (hs : D ⊆ B) :
    Minimal s D E := by
  refine ⟨ne_top_of_le_ne_top h.1 (F5Control.subset s hs E),?_⟩
  intro F hf
  have hf' : F ∈ admissible B E := ⟨hf.1, fun z hz => hf.2 z (mt (@hs z) hz)⟩
  have eq : perimeter s B F + perimeter s D E = perimeter s B E + perimeter s D F := by
    unfold perimeter
    rw [← lintegral_add_left (pairMeasurable s hb hf.1),
      ← lintegral_add_left (pairMeasurable s hb he)]
    refine lintegral_congr fun p => ?_
    by_cases ht : p.1 ∈ D ∨ p.2 ∈ D
    · have ht' := ht.imp (fun h => hs h) (fun h => hs h)
      simp [pairs,indicator,ht,ht',add_comm]
    have h₁ := hf.2 p.1 (fun h => ht (.inl h))
    have h₂ := hf.2 p.2 (fun h => ht (.inr h))
    simp [pairs,indicator,h₁,h₂]
  exact (ENNReal.add_le_add_iff_left h.1).mp ((add_le_add (h.2 hf') le_rfl).trans_eq eq)

theorem local_scale {A : ℕ → Set X} (hr : 0 < r) (h : localL1 A E) :
    localL1 (fun i => r • A i) (r • E) := by
  intro t ht
  have hh := ENNReal.Tendsto.const_mul (a:=ENNReal.ofReal (r^n)) (h (t/r) (div_pos ht hr))
    (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at hh
  apply hh.congr'
  filter_upwards with i
  have hsym : r • symmDiff (A i) E = symmDiff (r • A i) (r • E) := by
    ext x
    simp only [mem_smul_set_iff_inv_smul_mem₀ hr.ne',mem_symmDiff]
  rw [show r^n = r^(Module.finrank ℝ X) by simp [Space],← Measure.addHaar_smul_of_nonneg vol hr.le,
    smul_set_inter₀ hr.ne',hsym,dilate_ball hr,smul_zero,mul_div_cancel₀ _ hr.ne']

variable [NeZero n]

theorem unit_finite (hs : 0 < s) (hs' : s < 1) (he : MeasurableSet E)
    (h : IsMinOn (perimeter s (ball 0 1)) (admissible (ball 0 1) E) E) :
    Minimal s (ball 0 1) E := by
  let U := ball (0:X) 1
  have hf : E \ U ∈ admissible U E :=
    ⟨he.diff measurableSet_ball,fun _ hx => by simp [hx]⟩
  exact ⟨ne_top_of_le_ne_top (finite_ball hs hs' le_rfl)
    ((h hf).trans (outside s U E)),h⟩

theorem unit_stability {A : ℕ → Set X} (hs : 0 < s) (hs' : s < 1)
    (he : MeasurableSet E) (ha : ∀ᶠ j in atTop, MeasurableSet (A j))
    (h : localL1 A E) (hm : ∀ᶠ j in atTop, Minimal s (ball 0 1) (A j)) :
    Minimal s (ball 0 1) E := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ha.and hm)
  have ht (i : ℕ) := hN (N+i) (Nat.le_add_right _ _)
  have hshift : Tendsto (fun i : ℕ => N+i) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_add_left _ _) tendsto_id
  have h' : localL1 (fun i => A (N+i)) E := fun t ht => (h t ht).comp hshift
  exact unit_finite hs hs' he (stability hs hs' he (fun i => (ht i).1)
    h' (fun i => (ht i).2.2)).1

/-- Stability on any fixed ball for a sequence of expanding domains. -/
theorem exhaustion {A : ℕ → Set X} {L : ℕ → ℝ}
    (hs : 0 < s) (hs' : s < 1) (he : MeasurableSet E)
    (ha : ∀ᶠ j in atTop, MeasurableSet (A j))
    (h : localL1 A E) (hm : ∀ᶠ j in atTop, Minimal s (ball 0 (L j)) (A j))
    (hl : Tendsto L atTop atTop) (hr : 0 < r) : Minimal s (ball 0 r) E := by
  have hi := inv_pos.mpr hr
  have h₁ : ∀ᶠ j in atTop, Minimal s (ball 0 1) (r⁻¹ • A j) := by
    filter_upwards [ha,hm,hl.eventually (eventually_ge_atTop r)] with j hj hmj hlj
    have h' := dilate_min hi measurableSet_ball hj
      (shrink measurableSet_ball hj hmj (ball_subset_ball hlj))
    rwa [dilate_ball hi,smul_zero,inv_mul_cancel₀ hr.ne'] at h'
  have hu := unit_stability hs hs' (measurable_dilate hi he)
    (ha.mono fun _ hj => measurable_dilate hi hj) (local_scale hi h) h₁
  have h₂ := dilate_min hr measurableSet_ball (measurable_dilate hi he) hu
  rwa [dilate_unit hr,smul_inv_smul₀ hr.ne'] at h₂

-- claim: F5-t9-2@1
/-- Theorem 9.2, minimality of the blow-up limit. For measurable phases,
local L¹ convergence and unit-ball minimality give minimization in
every bounded measurable domain, using the exact scaling of the pair
interaction. The conical invariance assertion requires a separate
rigidity argument. -/
theorem minimal_limit {C : Set X} {L : ℕ → ℝ} (hs : 0 < s) (hs' : s < 1)
    (he : MeasurableSet E) (hc : MeasurableSet C)
    (h : IsMinOn (perimeter s (ball 0 1)) (admissible (ball 0 1) E) E)
    (hl : Tendsto L atTop atTop) (hz : localL1 (fun j => L j • E) C) :
    minimizes s C := by
  have hp := hl.eventually (eventually_gt_atTop 0)
  have hA : ∀ᶠ j in atTop, MeasurableSet (L j • E) :=
    hp.mono fun _ hj => measurable_dilate hj he
  have hB : ∀ᶠ j in atTop, Minimal s (ball 0 (L j)) (L j • E) := by
    filter_upwards [hp] with j hj
    rw [← dilate_unit hj]
    exact dilate_min hj measurableSet_ball he (unit_finite hs hs' he h)
  intro B _ hb F hf ext
  obtain ⟨R,hR⟩ := hb.subset_ball 0
  have hr : 0 < max 1 R := zero_lt_one.trans_le (le_max_left _ _)
  have m := exhaustion hs hs' hc hA hz hB hl hr
  exact (shrink measurableSet_ball hc m (hR.trans (ball_subset_ball (le_max_right 1 R)))).2
    (show F ∈ admissible B C from ⟨hf,ext⟩)

#print axioms minimal_limit

end NonLocalLib.Application.F5.Blowup
