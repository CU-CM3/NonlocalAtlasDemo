module

public import NonLocalLib.Application.E6VariationOscillation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Row bounds and shrinking radii

Borel–Cantelli bounds the row energy by 2^k eventually along any fixed
subsequence. Choose radii small enough to compensate for this growth.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace


namespace Spectral
open E6Conservation E12Energy Module FourierTransform
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {σ c r : ℝ} {φ ψ : E → ℝ} {ξ z : E}

variable [Nontrivial E]

open E6TimePairing
variable {hσ : σ ∈ Ioo (0:ℝ) 2} {m a b : ℝ} {W : Sobolev E hσ}
    {P Q : Energy (bond E σ)} {w : E → ℝ}
    {f : Lp ℝ 1 (volume : Measure E)} {U : ℝ≥0 → Lp ℝ 1 (volume : Measure E)}

variable {J : Resolver (volume : Measure E)} {T : Flow (bounded (volume : Measure E))}
    {g : State E} {V : ℝ≥0 → State E}

open E6Dissipation E6Coercivity E6EulerSpatial
variable {h p q K B : ℝ}

namespace Variation
open Metric
variable {s d r₀ : ℝ} {S M H : ℕ → ℝ} {v : ℕ → E → ℝ}

omit [Nontrivial E] in
theorem row_growth (hi : ∀ n, Integrable (form (S n) (v n) (v n)) (volume.prod volume))
    (hk : ∀ n, E6Coercivity.cost (form (S n) (v n) (v n)) volume ≤ K) :
    ∀ᵐ x : E, ∀ᶠ n in atTop, row (S n) (v n) x ≤ 2^n := by
  let D := fun n : ℕ => {x | (2:ℝ)^n ≤ row (S n) (v n) x}
  have ha (n : ℕ) : Integrable (row (S n) (v n)) := (hi n).integral_prod_left
  have hb (n : ℕ) : ∫ x, row (S n) (v n) x ≤ K := by
    have h := hk n
    rw [E6Coercivity.cost,integral_prod _ (hi n)] at h
    exact h
  have hK := (integral_nonneg (row_nn _ _)).trans (hb 0)
  have hd (n : ℕ) : volume (D n) ≤ ENNReal.ofReal (K * (1/2:ℝ)^n) := by
    have hp : 0 < (2:ℝ)^n := by positivity
    have ht : volume (D n) ≠ ⊤ := ((ha n).measure_ge_lt_top hp).ne
    rw [← ENNReal.ofReal_toReal ht]
    apply ENNReal.ofReal_le_ofReal
    rw [div_pow,one_pow,← div_eq_mul_one_div,le_div_iff₀ hp,mul_comm]
    exact (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall (row_nn _ _))
      (ha n) _).trans (hb n)
  have hsum : (∑' n, volume (D n)) ≠ ⊤ := by
    apply ne_of_lt
    apply lt_of_le_of_lt (tsum_le_tsum hd)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
      ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num)).mul_left K)]
    exact ENNReal.ofReal_lt_top
  filter_upwards [ae_eventually_notMem hsum] with x hx
  filter_upwards [hx] with n hn
  exact le_of_not_ge hn

omit [Nontrivial E] in
theorem choose_radius (hs : 0 < s) (k : ℕ) :
    ∃ r : ℝ, 0 < r ∧ 2*r ≤ 1 ∧ scale E s r * 2^(k+1) ≤ ((1/2:ℝ)^k)^2 := by
  have ht : Tendsto (fun r => scale E s r * 2^(k+1)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h : Tendsto (fun r : ℝ => r^s) (𝓝[>] 0) (𝓝 ((0:ℝ)^s)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).rpow tendsto_const_nhds (Or.inr hs)
    rw [Real.zero_rpow hs.ne'] at h
    simpa only [scale,mul_zero,zero_mul] using
      (h.const_mul ((2:ℝ)^exponent E s / unitVol (volume : Measure E))).mul_const ((2:ℝ)^(k+1))
  have h₁ := ht.eventually (gt_mem_nhds (by positivity : (0:ℝ) < ((1/2:ℝ)^k)^2))
  have h₂ : ∀ᶠ r : ℝ in 𝓝[>] 0, r < 1/2 := nhdsWithin_le_nhds (gt_mem_nhds (by norm_num))
  refine (h₁.and (h₂.and self_mem_nhdsWithin)).exists.imp fun r hr => ?_
  exact ⟨hr.2.2,by linarith only [hr.2.1],hr.1.le⟩

theorem fast_limit {u : ℕ → ℝ} (h : ∀ᶠ k in atTop,
    dist (u k) (u (k+1)) ≤ 3 * (1/2:ℝ)^k) : CauchySeq u := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  apply (cauchySeq_shift N).mp
  apply cauchySeq_of_le_geometric (1/2:ℝ) (3*(1/2:ℝ)^N) (by norm_num)
  intro n
  rw [show n+1+N = n+N+1 by omega,mul_assoc,← pow_add,add_comm N n]
  exact hN _ (by omega)

theorem diagonal (N : ℕ → ℕ) : ∃ j : ℕ → ℕ, StrictMono j ∧ ∀ k, N k ≤ j k := by
  let j := Nat.rec (motive := fun _ => ℕ) (N 0) (fun n b => max (N (n+1)) (b+1))
  refine ⟨j,strictMono_nat_of_lt_succ (fun n => ?_),?_⟩
  · exact lt_of_lt_of_le (Nat.lt_succ_self (j n)) (le_max_right _ _)
  · rintro (_|k)
    · exact le_rfl
    · exact le_max_left _ _

end Variation

end Spectral

end NonLocalLib.Application.E6Continue
