module

public import NonLocalLib.Application.E6ChamberHalving
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Summing the geometric extinction times without a time regularity assumption
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder.Trajectories
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E5Harmonic E6Continue E6Continue.Spectral E5Physical Module
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension E6StepMoment
open scoped RealInnerProductSpace ContDiff Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {Ω : Set E} {σ m h c r B δ : ℝ} {hσ : σ ∈ Ioo (0:ℝ) 2}
    {u v : Space E → ℝ} {f g w : E → ℝ}
    {P Q : Bulk (volume : Measure E)} {A D : Layer.Dir E hσ}
    {W : Sobolev E hσ} {hb : Bornology.IsBounded Ω}
local notation "ν₀" => volume.restrict Ω


local notation "everywhere" => (univ : Set E)
variable {b : ℝ} {a : tests Ω}
local notation "𝕌" => (volume : Measure E)
open SignTest

variable {U : chamber (volume : Measure E) Ω hσ}

open E6Mild E6MildTests E5Tests OrderGap
open E6Continue.Clock (mu mu_pos)
variable {X Y : Lp ℝ 1 (volume : Measure E)} {G : Energy (bond E σ)}

open E6StepIteration E6StepRows E6EulerGrid E6EulerContinuity
variable {J : Resolver (volume.restrict Ω)} {K : Resolver (volume : Measure E)}
  {Z : ℝ → bounded (volume.restrict Ω) → chamber volume Ω hσ}
  {T : ℝ≥0 → bounded (volume.restrict Ω) → bounded (volume.restrict Ω)}
  {p : ℝ} {t s : ℝ≥0}

variable {R : Flow (bounded (volume.restrict Ω))} {x y : Lp ℝ 1 (volume.restrict Ω)}

theorem Dynamics.countdown (hr : Dynamics hb hσ m R) (ho : IsOpen Ω) (hm : 0 < m)
    (hm' : m < 1) (hp : 1 ≤ p) (hβ : 0 < decay E m p σ) :
    ∃ A > (0:ℝ), ∀ n : ℕ, ∀ B > (0:ℝ), ∀ x : Lp ℝ 1 (volume.restrict Ω), Cap ν₀ x B →
      ∀ t : ℝ≥0, A * B^(1-m) ≤ (t:ℝ) → Cap ν₀ (R.evolve t x) (B * (1/2:ℝ)^n) := by
  obtain ⟨D,hD,hd⟩ := hr.half ho hm hp hβ
  let q := (1/2:ℝ)^(1-m)
  have hq : q < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr hm')
  let A := D / (1-q)
  have hA : 0 < A := div_pos hD (sub_pos.mpr hq)
  have ha : A * (1-q) = D := div_mul_cancel₀ D (sub_pos.mpr hq).ne'
  refine ⟨A,hA,?_⟩
  intro n
  induction n with
  | zero =>
    intro B hB x hx t _
    rw [pow_zero,mul_one]
    exact hr.cap ho hm hB.le hx t
  | succ n ih =>
    intro B hB x hx t ht
    let s : ℝ≥0 := ⟨D*B^(1-m),by positivity⟩
    have he : A * (B/2)^(1-m) + (s:ℝ) = A * B^(1-m) := by
      rw [show B/2 = B*(1/2) by ring,mul_rpow hB.le (by norm_num),
        show (s:ℝ) = D * B^(1-m) from rfl,← ha]
      unfold q
      ring
    have hst : s ≤ t := NNReal.coe_le_coe.mp (by
      rw [← he] at ht
      exact le_trans (le_add_of_nonneg_left (by positivity)) ht)
    have hx' := hd B hB x hx s rfl
    have htime : A * (B/2)^(1-m) ≤ ((t-s:ℝ≥0):ℝ) := by
      rw [NNReal.coe_sub hst,le_sub_iff_add_le,he]
      exact ht
    have h := ih (B/2) (half_pos hB) _ hx' (t-s) htime
    rw [← R.add,tsub_add_cancel_of_le hst] at h
    rw [show B*(1/2:ℝ)^(n+1) = B/2*(1/2:ℝ)^n by rw [pow_succ]; ring]
    exact h

theorem Dynamics.vanish (hr : Dynamics hb hσ m R) (ho : IsOpen Ω) (hm : 0 < m)
    (hm' : m < 1) (hp : 1 ≤ p) (hβ : 0 < decay E m p σ) (hB : 0 < B)
    (hx : Cap ν₀ x B) : ∃ T > (0:ℝ≥0), ∀ t ≥ T, R.evolve t x = 0 := by
  obtain ⟨A,hA,ha⟩ := hr.countdown ho hm hm' hp hβ
  refine ⟨⟨A * B^(1-m),by positivity⟩,NNReal.coe_pos.mp (mul_pos hA (rpow_pos_of_pos hB _)),
    fun t ht => ?_⟩
  apply Lp.ext
  have hh : ∀ᵐ y ∂ν₀, ∀ n : ℕ, |R.evolve t x y| ≤ B * (1/2:ℝ)^n :=
    ae_all_iff.mpr (fun n => ha n B hB x hx t ht)
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
    (by norm_num)).const_mul B
  rw [mul_zero] at hl
  filter_upwards [hh,Lp.coeFn_zero ℝ 1 (volume.restrict Ω)] with y hy hz
  rw [hz,Pi.zero_apply]
  exact abs_nonpos_iff.mp (ge_of_tendsto hl (Eventually.of_forall hy))

end NonLocalLib.Application.E6Cylinder.Trajectories
