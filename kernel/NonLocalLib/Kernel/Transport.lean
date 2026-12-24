module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Transport of finite-radius pair energies

The target may be atomic. The lifting map need not be injective. Both
coordinates are transported by the same map and the radius shift is
twice its essential displacement.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Transport
open MeasureTheory Set Filter Topology

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [SecondCountableTopology X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {T : X → X} {u : X → ℝ} {p : ℕ} {δ ε : ℝ}

def edge (r : ℝ) (p : ℕ) (u : X → ℝ) (z : X × X) :=
  if dist z.1 z.2 ≤ r then ‖u z.1 - u z.2‖ ^ p else 0

def raw (μ : Measure X) (r : ℝ) (p : ℕ) (u : X → ℝ) :=
  ∫ z, edge r p u z ∂μ.prod μ

def energy (μ : Measure X) (d p : ℕ) (r : ℝ) (u : X → ℝ) :=
  raw μ r p u / r ^ (d+p)

theorem integrable (hu : MemLp u p μ) (r : ℝ) : Integrable (edge r p u) (μ.prod μ) := by
  have h := ((hu.comp_fst μ).sub (hu.comp_snd μ)).integrable_norm_pow'
  exact h.indicator (measurableSet_le (measurable_fst.dist measurable_snd) measurable_const)

theorem pullback (ht : MeasurePreserving T μ ν) (hu : MemLp u p ν) (r : ℝ) :
    raw ν r p u = ∫ z : X × X, edge r p u (Prod.map T T z) ∂μ.prod μ := by
  have h := ht.prod ht
  unfold raw
  rw [← h.map_eq, integral_map h.measurable.aemeasurable]
  rw [h.map_eq]
  exact (integrable hu r).aestronglyMeasurable

omit [OpensMeasurableSpace X] [SecondCountableTopology X] [MeasurableSpace X] in
theorem geometry (x y : X) (hx : dist x (T x) ≤ δ) (hy : dist y (T y) ≤ δ) :
    dist (T x) (T y) ≤ dist x y + 2 * δ ∧ dist x y ≤ dist (T x) (T y) + 2 * δ := by
  have h1 := dist_triangle4_right (T x) (T y) x y
  rw [dist_comm (T x) x, dist_comm (T y) y] at h1
  constructor
  · linarith only [h1,hx,hy]
  · linarith only [dist_triangle4_right x y (T x) (T y),hx,hy]

theorem compare (ht : MeasurePreserving T μ ν) (hu : MemLp u p ν)
    (hd : ∀ᵐ x ∂μ, dist x (T x) ≤ δ) (r : ℝ) :
    raw μ (r-2*δ) p (u ∘ T) ≤ raw ν r p u ∧
      raw ν r p u ≤ raw μ (r+2*δ) p (u ∘ T) := by
  have hf : MeasurePreserving Prod.fst (μ.prod μ) μ := measurePreserving_fst
  have hs : MeasurePreserving Prod.snd (μ.prod μ) μ := measurePreserving_snd
  have h := ht.prod ht
  have hi := (h.integrable_comp (integrable hu r).aestronglyMeasurable).mpr (integrable hu r)
  have h' : ∀ᵐ z ∂μ.prod μ, edge (r-2*δ) p (u ∘ T) z ≤ edge r p u (Prod.map T T z) ∧
      edge r p u (Prod.map T T z) ≤ edge (r+2*δ) p (u ∘ T) z := by
    filter_upwards [hf.quasiMeasurePreserving.ae hd, hs.quasiMeasurePreserving.ae hd] with z hx hy
    obtain ⟨a,b⟩ := geometry z.1 z.2 hx hy
    have h1 : dist z.1 z.2 ≤ r - 2*δ → dist (T z.1) (T z.2) ≤ r := by
      intro le
      linarith only [a,le]
    have h2 : dist (T z.1) (T z.2) ≤ r → dist z.1 z.2 ≤ r + 2*δ := by
      intro le
      linarith only [b,le]
    simp only [edge, Function.comp_apply, Prod.map_fst, Prod.map_snd]
    split_ifs <;> first | exact ⟨le_rfl,le_rfl⟩ | exact ⟨le_rfl,by positivity⟩ |
      exact ⟨by positivity,le_rfl⟩ | grind
  rw [pullback ht hu]
  exact ⟨integral_mono_ae (integrable (hu.comp_measurePreserving ht) _) hi
      (h'.mono fun _ he => he.1),
    integral_mono_ae hi (integrable (hu.comp_measurePreserving ht) _)
      (h'.mono fun _ he => he.2)⟩

theorem sandwich (ht : MeasurePreserving T μ ν) (hu : MemLp u p ν)
    (hd : ∀ᵐ x ∂μ, dist x (T x) ≤ δ) (hδ : 0 ≤ δ) (he : 2 * δ < ε) (d : ℕ) :
    ((ε - 2*δ) / ε)^(d+p) * energy μ d p (ε-2*δ) (u ∘ T) ≤ energy ν d p ε u ∧
    energy ν d p ε u ≤ ((ε + 2*δ) / ε)^(d+p) * energy μ d p (ε+2*δ) (u ∘ T) := by
  have h : 0 < ε := by linarith
  have hr : 0 < ε - 2*δ := sub_pos.mpr he
  have hs : 0 < ε + 2*δ := by positivity
  have eq (r : ℝ) (hp : 0 < r) :
      (r / ε)^(d+p) * energy μ d p r (u ∘ T) = raw μ r p (u ∘ T) / ε^(d+p) := by
    rw [energy, div_pow]
    field_simp
  rw [eq _ hr, eq _ hs, energy]
  obtain ⟨a,b⟩ := compare ht hu hd ε
  exact ⟨div_le_div_of_nonneg_right a (by positivity),
    div_le_div_of_nonneg_right b (by positivity)⟩

omit [OpensMeasurableSpace X] [SecondCountableTopology X] [IsProbabilityMeasure μ] in
theorem nonneg (h : 0 < ε) (u : X → ℝ) (d p : ℕ) :
    0 ≤ energy μ d p ε u := by
  apply div_nonneg _ (by positivity)
  apply integral_nonneg
  intro z
  unfold edge
  split <;> positivity

omit [PseudoMetricSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
  [IsProbabilityMeasure μ] in
theorem norm_preserved (ht : MeasurePreserving T μ ν) (hu : MemLp u p ν) :
    (∫ x, ‖u (T x)‖^p ∂μ) = ∫ x, ‖u x‖^p ∂ν := by
  rw [← ht.map_eq, integral_map ht.measurable.aemeasurable]
  rw [ht.map_eq]
  exact hu.integrable_norm_pow'.aestronglyMeasurable

theorem factor_limit {e d : ℕ → ℝ} (he : ∀ n, 0 < e n)
    (hd : Tendsto (fun n => d n / e n) atTop (𝓝 0)) (c : ℝ) (k : ℕ) :
    Tendsto (fun n => ((e n + c * d n) / e n)^k) atTop (𝓝 1) := by
  have h : Tendsto (fun n => 1 + c * (d n / e n)) atTop (𝓝 1) := by
    simpa using (hd.const_mul c).const_add 1
  have h' := h.pow k
  rw [one_pow] at h'
  apply h'.congr
  intro n
  rw [add_div, div_self (he n).ne', mul_div_assoc]

omit [IsProbabilityMeasure ν] in
theorem close_cost (ht : MeasurePreserving T μ ν)
    (hd : ∀ᵐ x ∂μ, dist x (T x) ≤ δ) :
    (∫ x, dist x (T x) ∂μ) ≤ δ := by
  have hi : Integrable (fun x => dist x (T x)) μ :=
    (integrable_const δ).mono' (measurable_id.dist ht.measurable).aestronglyMeasurable
      (hd.mono fun x h => by simpa only [Real.norm_of_nonneg dist_nonneg] using h)
  simpa only [integral_const, probReal_univ, one_smul] using
    integral_mono_ae hi (integrable_const δ) hd

/-- A fixed bound passes to the smaller continuum radius. The factor
tends to one, so any fixed slack above one suffices eventually. -/
theorem uniform {e d : ℕ → ℝ} {ν : ℕ → Measure X} [∀ n, IsProbabilityMeasure (ν n)]
    {T : ℕ → X → X} {u : ℕ → X → ℝ} {m : ℕ} {C : ℝ}
    (he : ∀ n, 0 < e n) (hd : ∀ n, 0 ≤ d n)
    (rate : Tendsto (fun n => d n / e n) atTop (𝓝 0))
    (ht : ∀ n, MeasurePreserving (T n) μ (ν n))
    (disp : ∀ n, ∀ᵐ x ∂μ, dist x (T n x) ≤ d n)
    (hv : ∀ n, MemLp (u n) p (ν n)) (hc : ∀ n, energy (ν n) m p (e n) (u n) ≤ C) :
    ∀ᶠ n in atTop, 0 < e n - 2*d n ∧
      energy μ m p (e n - 2*d n) (u n ∘ T n) ≤ 2*C := by
  have s := factor_limit he rate (-2) (m+p)
  filter_upwards [rate.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2)),
    s.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))] with n h h'
  have hsmall : 2*d n < e n := by linarith only [(div_lt_iff₀ (he n)).mp h]
  have hp := sub_pos.mpr hsmall
  change 1/2 < ((e n + -2 * d n) / e n)^(m+p) at h'
  rw [neg_mul, ← sub_eq_add_neg] at h'
  have lo := (sandwich (ht n) (hv n) (disp n) (hd n) hsmall m).1.trans (hc n)
  exact ⟨hp, by linarith only [lo,
    mul_le_mul_of_nonneg_right h'.le (nonneg (μ := μ) hp (u n ∘ T n) m p)]⟩

end NonLocalLib.Kernel.Transport
