module

public import NonLocalLib.Application.E6ChamberMassOne
public import NonLocalLib.Application.E6ChamberPower
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Every power of the absolute value decreases on the implicit grid
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder.Trajectories
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E6Continue E6Continue.Spectral E5Physical Module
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

theorem moment_step (ho : IsOpen Ω) (hu : Weak hb m h g U)
    (hm : 0 < m) (hh : 0 < h) (hp : 1 ≤ p)
    (hc : Cap ν₀ (response (tr volume hb hσ) m U) B) {D : ℝ} (hd : Cap ν₀ g D) :
    mass ν₀ p (response (tr volume hb hσ) m U) ≤ mass ν₀ p g := by
  rcases hp.eq_or_lt with he|he
  · rw [← he]; exact at_one ho hu hm hh
  let f := response (tr volume hb hσ) m U
  have h₀ := zero_lt_one.trans he
  have hi := finite_power hp hu.finite hc
  have hj := finite_power hp hu.data hd
  obtain ⟨hk,ht⟩ := power_test ho hb hm hh hu.balance (response_meas _ _ _) hc
    (Eventually.of_forall fun _ => (invert hm _).symm) (sub_pos.mpr he)
  rw [← sub_nonpos,mass,mass,← integral_sub hi hj]
  refine le_trans ?_ (mul_nonpos_of_nonneg_of_nonpos h₀.le ht)
  rw [← integral_const_mul]
  apply integral_mono (hi.sub hj) (hk.const_mul p)
  intro x
  have h := ImplicitFlow.support (sub_pos.mpr he) (f x) (g x)
  rw [potential,potential,sub_add_cancel,← sub_div,div_le_iff₀ h₀] at h
  simp only [Pi.sub_apply]
  exact h.trans_eq (by unfold f; ring)

theorem moment_resolvent (ho : IsOpen Ω) (hm : 0 < m)
    (hJ : Resolves volume hb hσ m J Z) (hh : 0 < h) (hp : 1 ≤ p)
    (a : bounded (volume.restrict Ω)) :
    mass ν₀ p (J h a).val ≤ mass ν₀ p a.val := by
  obtain ⟨hu,he⟩ := hJ _ hh a
  obtain ⟨D,_,hd⟩ := E6StepMoment.bound a
  obtain ⟨B,_,hc⟩ := E6StepMoment.bound (J h a)
  have h' : Cap ν₀ (response (tr volume hb hσ) m (Z h a)) B := by
    filter_upwards [he,hc] with x hx hy
    rwa [← hx]
  refine le_trans ?_ (moment_step ho hu hm (mul_pos hh (mu_pos hσ)) hp h' hd)
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [he] with x hx
  rw [hx]

theorem moment_grid (ho : IsOpen Ω) (hm : 0 < m)
    (hJ : Resolves volume hb hσ m J Z) (hh : 0 < h) (hp : 1 ≤ p)
    (a : bounded (volume.restrict Ω)) (i : ℕ) :
    mass ν₀ p ((J h)^[i] a).val ≤ mass ν₀ p a.val := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (moment_resolvent ho hm hJ hh hp _).trans ih

end NonLocalLib.Application.E6Cylinder.Trajectories
