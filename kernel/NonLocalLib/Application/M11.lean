module

public import NonLocalLib.Kernel.CompactUpgrade
public import NonLocalLib.Kernel.ACGrowth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# M11 · Nonlocal-to-local convergence of Cahn–Hilliard equations

Davoli, Scarpa and Trussardi (2021), Neumann conditions. Strong convergence
is handled with the two-horizon inequality on continuous paths. Existence,
mean conservation, compactness in the dual space, and the PDE identities
are distinct inputs.
-/

public section
namespace NonLocalLib.Application.M11
open MeasureTheory Set Topology Filter NonLocalLib.Kernel

-- claim: M11-t3-1@1
/-- Theorem 3.1, uniqueness of the *phase* with matching data. D is the
squared dual difference plus the viscosity-weighted primal difference.
Assume the tested equation with the nonnegative monotone term discarded,
the zero-mean interpolation n² ≤ G d, and absolute continuity of D.
The estimate allows zero viscosity. Existence is outside this implication. -/
theorem localUniqueness {T L τ : ℝ} (ht : 0 ≤ T) (hl : 0 ≤ L) (hτ : 0 ≤ τ)
    (d n G : ℝ → ℝ) (init : d 0 = 0 ∧ n 0 = 0)
    (ac : AbsolutelyContinuousOnInterval (fun t => d t ^ 2 + τ * n t ^ 2) 0 T)
    (tested : ∀ᵐ t ∂volume.restrict (Ioc 0 T), n t ^ 2 ≤ G t * d t ∧
      deriv (fun s => d s ^ 2 + τ * n s ^ 2) t / 2 + G t ^ 2 ≤ L * n t ^ 2) :
    d T = 0 := by
  let D := fun t => d t ^ 2 + τ * n t ^ 2
  have rate : ∀ᵐ t ∂volume.restrict (Ioc 0 T), deriv D t ≤ L ^ 2 / (2 * 1) * D t := by
    filter_upwards [tested] with t h
    have mix : deriv D t / 2 + 1 * G t ^ 2 ≤ L * G t * d t := by
      rw [one_mul, mul_assoc]
      exact h.2.trans (mul_le_mul_of_nonneg_left h.1 hl)
    apply (ACGrowth.mixed zero_lt_one mix).trans
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (mul_nonneg hτ (sq_nonneg _))) (by positivity)
  have last := ACGrowth.gronwall ht ac rate
  have zero : d 0 ^ 2 + τ * n 0 ^ 2 = 0 := by simp [init.1, init.2]
  rw [zero, mul_zero] at last
  exact sq_eq_zero_iff.mp (le_antisymm ((le_add_of_nonneg_right
    (mul_nonneg hτ (sq_nonneg _))).trans last) (sq_nonneg _))

#print axioms localUniqueness

-- claim: M11-t3-2@1
/-- Section 4.4, p. 139. Y includes the squared dual distance, τ times
the squared H distance n² and four times the accumulated nonlocal energy.
F is the integrated squared source difference. Starting with the tested
balance, absorb the forcing and propagate all three terms. The resulting
rate depends on positive viscosity. It is not uniform at τ = 0. -/
theorem viscousDependence {T L τ : ℝ} (ht : 0 ≤ T) (hl : 0 ≤ L) (hτ : 0 < τ)
    (Y F n s : ℝ → ℝ) (ac : AbsolutelyContinuousOnInterval Y 0 T)
    (af : AbsolutelyContinuousOnInterval F 0 T) (fz : F 0 = 0)
    (tested : ∀ᵐ t ∂volume.restrict (Ioc 0 T), τ * n t ^ 2 ≤ Y t ∧
      F t ≤ F T ∧ deriv F t = s t ^ 2 ∧ deriv Y t / 2 ≤ s t * n t + L * n t ^ 2) :
    Y T ≤ Real.exp ((1 + 2 * L) / τ * T) * (Y 0 + F T) := by
  let c := (1 + 2 * L) / τ
  have hc : 0 ≤ c := by unfold c; positivity
  have ab : AbsolutelyContinuousOnInterval (fun t => c * t) 0 T := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    exact contDiffOn_const.mul contDiffOn_id
  apply ACGrowth.budget ht ac ab (mul_zero c) af fz
  filter_upwards [tested] with t h
  have hd : deriv (fun x => c * x) t = c := by
    simp
  rw [hd, h.2.2.1]
  refine ⟨h.2.1, hc, ?_⟩
  have h1 := mul_le_mul_of_nonneg_left h.1 hc
  have he : c * τ = 1 + 2 * L := div_mul_cancel₀ _ hτ.ne'
  rw [← mul_assoc, he] at h1
  nlinarith only [h1, h.2.2.2, sq_nonneg (s t - n t)]

#print axioms viscousDependence

variable {ι : Type*} {l : Filter ι}

-- claim: M11-t3-3@1
/-- Section 5, pp. 141 and 145. From weak-space path convergence, a uniform
energy bound and Lemma 3's two-radius estimate, obtain strong convergence
in C(T,H). The time domain T is compact, H is complete, and J is an
injective continuous embedding on paths. The two compactness inputs,
the limit equations and the other weak limits remain separate. -/
theorem phaseLimit [l.NeBot] {T H V : Type*} [TopologicalSpace T] [CompactSpace T]
    [MetricSpace H] [CompleteSpace H] [MetricSpace V]
    (u : ι → C(T, H)) (v : C(T, H)) (J : C(T, H) → C(T, V))
    (hc : Continuous J) (inj : Function.Injective J) (weak : Tendsto (J ∘ u) l (𝓝 (J v)))
    (E : ι → T → ℝ) {M : ℝ} (hm : 0 ≤ M) (bound : ∀ᶠ i in l, ∀ t, E i t ≤ M)
    (estimate : ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ p in l ×ˢ l, ∀ t,
      dist (u p.1 t) (u p.2 t) ^ 2 ≤ δ * (E p.1 t + E p.2 t) +
        K * dist (J (u p.1) t) (J (u p.2) t) ^ 2) :
    Tendsto u l (𝓝 v) := by
  apply CompactUpgrade.identify J hc inj (show 0 ≤ M + M by linarith) weak
  intro δ hδ
  obtain ⟨K, hk, h⟩ := estimate δ hδ
  refine ⟨K, ?_⟩
  filter_upwards [h, bound.prod_mk bound] with p hp b
  apply CompactUpgrade.supSquare (by positivity)
  intro t
  apply (hp t).trans
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add (b.1 t) (b.2 t)) hδ.le)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg
      (ContinuousMap.dist_apply_le_dist t) _) hk)

#print axioms phaseLimit

-- claim: M11-t3-3@1
/-- Vanishing-viscosity branch, (5.12). Take Z = L²(0,T;H), v the
time derivative. Assume only the weighted estimate from the energy balance. -/
theorem viscousTerm {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (τ : ι → ℝ) (v : ι → Z) {C : ℝ} (hτ : Tendsto τ l (𝓝 0))
    (bound : ∀ᶠ i in l, 0 ≤ τ i ∧ τ i * ‖v i‖ ^ 2 ≤ C) :
    Tendsto (fun i => τ i • v i) l (𝓝 0) :=
  CompactUpgrade.vanishingWeight τ v hτ bound

#print axioms viscousTerm

end NonLocalLib.Application.M11
