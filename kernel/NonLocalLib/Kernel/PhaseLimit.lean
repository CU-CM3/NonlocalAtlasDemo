module

public import NonLocalLib.Kernel.LocalFatou
public import NonLocalLib.Kernel.Penalty
public import NonLocalLib.Kernel.Fractional
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Subcritical phase energies

With a fixed nonnegative pair energy and a diverging double-well penalty,
the limiting functional restricts the interior to two phases. Exterior data
remain in the cross term.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace NonLocalLib.Kernel.PhaseLimit

open LocalFatou Gamma

/-- Only the zero set on admissible values matters for the hard constraint. -/
structure Wells (W : ℝ → ℝ) : Prop where
  continuous : Continuous W
  zero : ∀ t, |t| ≤ 1 → (W t ≤ 0 ↔ t = 1 ∨ t = -1)

variable {A : Type*} [MeasurableSpace A] {μ : Measure A} {Ω : Set A}
    {u : A → ℝ} {W : ℝ → ℝ}

/-- Pointwise phase classification up to a null set. -/
theorem potential_eq_zero (hw : Wells W) (hu : Measurable u)
    (hb : ∀ᵐ x ∂μ, |u x| ≤ 1) :
    potential μ W u = 0 ↔ ∀ᵐ x ∂μ, u x = 1 ∨ u x = -1 := by
  have hm : Measurable (fun x => ENNReal.ofReal (W (u x))) :=
    (hw.continuous.measurable.comp hu).ennreal_ofReal
  rw [potential, lintegral_eq_zero_iff hm]
  constructor
  · intro he
    filter_upwards [he, hb] with x hx hx'
    exact (hw.zero _ hx').mp (ENNReal.ofReal_eq_zero.mp hx)
  · intro he
    filter_upwards [he, hb] with x hx hx'
    exact ENNReal.ofReal_eq_zero.mpr ((hw.zero _ hx').mpr hx)

/-- Recover an actual measurable phase set inside the domain. -/
theorem phase_set (hw : Wells W) (hΩ : MeasurableSet Ω) (hu : Measurable u)
    (hb : ∀ᵐ x ∂μ.restrict Ω, |u x| ≤ 1) (hp : potential (μ.restrict Ω) W u = 0) :
    ∃ D ⊆ Ω, MeasurableSet D ∧ ∀ᵐ x ∂μ.restrict Ω,
      u x = D.indicator (fun _ => (1 : ℝ)) x - Dᶜ.indicator (fun _ => (1 : ℝ)) x := by
  let D := Ω ∩ {x | u x = 1}
  refine ⟨D, inter_subset_left, hΩ.inter (measurableSet_eq_fun hu measurable_const), ?_⟩
  filter_upwards [(potential_eq_zero hw hu hb).mp hp, ae_restrict_mem hΩ] with x hx hx'
  rcases hx with h | h
  · have he : x ∈ D := ⟨hx', h⟩
    simp [he, h]
  · have he : x ∉ D := fun ht => (neg_ne_self.mpr one_ne_zero) (h.symm.trans ht.2)
    simp [he, h]

/-- Phase identification only needs an interior L¹ limit and a bound on the
penalty part of the energy. Arbitrary other nonnegative terms may be present. -/
theorem bounded_phase {v : ℕ → A → ℝ} {a : ℕ → ℝ≥0∞} {M : ℝ≥0∞}
    (hw : Wells W) (hΩ : MeasurableSet Ω) (hu : Measurable u)
    (hb : ∀ᵐ x ∂μ.restrict Ω, |u x| ≤ 1) (hv : ∀ n, Measurable (v n))
    (ha : Tendsto a atTop (𝓝 ∞)) (hm : M < ∞)
    (hp : ∀ n, a n * potential (μ.restrict Ω) W (v n) ≤ M)
    (h : L1On (μ.restrict Ω) v u) :
    ∃ D ⊆ Ω, MeasurableSet D ∧ ∀ᵐ x ∂μ.restrict Ω,
      u x = D.indicator (fun _ => (1 : ℝ)) x - Dᶜ.indicator (fun _ => (1 : ℝ)) x := by
  apply phase_set hw hΩ hu hb
  let K := fun _ : A → ℝ => (0 : ℝ≥0∞)
  let P := potential (μ.restrict Ω) W
  have hl := penalty_lower (K := K) (P := P) (x := u) (v := v) ha (by exact zero_le)
    (potential_lower hw.continuous hv h)
  have hM : constrained K P u ≤ M := by
    refine hl.trans ((liminf_le_liminf (u := fun _ => M) ?_).trans_eq
      tendsto_const_nhds.liminf_eq)
    filter_upwards with n
    simpa [K, P, penalized] using hp n
  by_contra hn
  rw [constrained, ite_eq_right hn] at hM
  exact hm.not_ge hM

/-- A positive vanishing sequence produces a diverging power penalty. -/
def power (s : ℝ) (ε : ℕ → ℝ) (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (ε n ^ (-(2*s)))

theorem power_tendsto {s : ℝ} {ε : ℕ → ℝ} (hs : 0 < s)
    (hε : Tendsto ε atTop (𝓝[>] 0)) : Tendsto (power s ε) atTop (𝓝 ∞) :=
  ENNReal.tendsto_ofReal_atTop.comp
    ((tendsto_rpow_neg_nhdsGT_zero (neg_neg_of_pos (mul_pos two_pos hs))).comp hε)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Ordered interior pairs have weight one half, and pairs going from the
interior to the exterior have weight one. The reverse cross pair is omitted. -/
def coefficient (Ω : Set E) (s : ℝ) (p : E × E) : ℝ := by
  classical
  exact if p.1 ∈ Ω then (if p.2 ∈ Ω then 1/2 else 1) *
    Fractional.weight (2*s) (p.1 - p.2) else 0

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

theorem coefficient_measurable {Ω : Set E} (hΩ : MeasurableSet Ω) (s : ℝ) :
    Measurable (coefficient Ω s) := by
  unfold coefficient
  have hw : Measurable (Fractional.weight (2*s) : E → ℝ) := by
    unfold Fractional.weight
    fun_prop
  exact Measurable.ite (measurable_fst hΩ)
    ((Measurable.ite (measurable_snd hΩ) measurable_const measurable_const).mul
      (hw.comp (measurable_fst.sub measurable_snd)))
    measurable_const

end NonLocalLib.Kernel.PhaseLimit
