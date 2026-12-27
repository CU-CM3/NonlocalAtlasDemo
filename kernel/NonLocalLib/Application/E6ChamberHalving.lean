module

public import NonLocalLib.Application.E6ChamberDecay
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A scale-dependent time to halve any finite supremum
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

theorem half_time {A C β q : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hβ : 0 < β) (hq : 0 < q) (he : β = m-1 + q) :
    ∃ D > (0:ℝ), ∀ B > (0:ℝ), ∀ M ∈ Icc 0 (C*B),
      A * (D * B^(1-m))^(-β⁻¹) * M^(q*β⁻¹) ≤ B / 2 := by
  have ht := ((tendsto_rpow_neg_atTop (inv_pos.mpr hβ)).const_mul A).mul_const (C^(q*β⁻¹))
  rw [mul_zero,zero_mul] at ht
  obtain ⟨D,hD,hd⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (ht.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)))).exists
  refine ⟨D,hD,fun B hB M hM => ?_⟩
  refine le_trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow hM.1 hM.2 (by positivity : 0 ≤ q*β⁻¹)) (by positivity)) ?_
  rw [mul_rpow hD.le (by positivity),← rpow_mul hB.le,
    mul_rpow hC hB.le]
  have h : B^((1-m)* -β⁻¹)*B^(q*β⁻¹) = B := by
    rw [← rpow_add hB,show (1-m)* -β⁻¹ + q*β⁻¹ = 1 by
      rw [show (1-m)* -β⁻¹ + q*β⁻¹ = β * β⁻¹ by rw [he]; ring,mul_inv_cancel₀ hβ.ne'],
      rpow_one]
  calc
    _ = (A * D^(-β⁻¹) * C^(q*β⁻¹)) * (B^((1-m)* -β⁻¹)*B^(q*β⁻¹)) := by ring
    _ ≤ _ := by rw [h]; linarith only [mul_le_mul_of_nonneg_right hd.le hB.le]

theorem Dynamics.half (hr : Dynamics hb hσ m R) (ho : IsOpen Ω) (hm : 0 < m)
    (hp : 1 ≤ p) (hβ : 0 < decay E m p σ) :
    ∃ D > (0:ℝ), ∀ B > (0:ℝ), ∀ x : Lp ℝ 1 (volume.restrict Ω), Cap ν₀ x B →
      ∀ t : ℝ≥0, (t:ℝ) = D * B^(1-m) → Cap ν₀ (R.evolve t x) (B/2) := by
  let _ : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hn : 0 < (finrank ℝ E:ℝ) := by exact_mod_cast finrank_pos (R := ℝ) (M := E)
  have hq := mul_pos (zero_lt_one.trans_le hp) (div_pos hσ.1 hn)
  obtain ⟨D,hD,hd⟩ := half_time (regularity_pos (hσ := hσ) hm hβ).le
    (rpow_nonneg (measureReal_nonneg (μ := volume.restrict Ω) (s := univ)) p⁻¹)
    hβ hq (m := m) rfl
  refine ⟨D,hD,fun B hB x hx t ht => ?_⟩
  have h₀ : 0 < t := NNReal.coe_pos.mp (ht.symm ▸ mul_pos hD (rpow_pos_of_pos hB _))
  have hy := hr.regularize ho hm hp hβ (finite_power hp (L1.integrable_coeFn x) hx) h₀
  rw [ht] at hy
  have hm' : 0 ≤ mass ν₀ p x := integral_nonneg fun _ => by positivity
  exact hy.mono fun _ hy' => hy'.trans (hd B hB _ ⟨rpow_nonneg hm' _,norm_bound hp hB hx⟩)

end NonLocalLib.Application.E6Cylinder.Trajectories
