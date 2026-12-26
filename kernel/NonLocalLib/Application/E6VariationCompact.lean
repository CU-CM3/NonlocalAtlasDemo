module

public import NonLocalLib.Application.E6VariationRows
public import NonLocalLib.Application.E6VariationSamples
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Compactness for bounded pressures with moving fractional order

The proof uses pointwise control of jump rows and finitely many averages
at each scale. There is no integrability or tightness assumption on the
pressures at infinity.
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
theorem compact (hs : 0 < s) (hσ : ∀ n, s ≤ S n)
    (hw : ∀ n, Measurable (v n)) (hb : ∀ n, ∀ᵐ x, |v n x| ≤ B)
    (hi : ∀ n, Integrable (form (S n) (v n) (v n)) (volume.prod volume))
    (hk : ∀ n, E6Coercivity.cost (form (S n) (v n) (v n)) volume ≤ K) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ ∃ w : E → ℝ, Measurable w ∧
      ∀ᵐ x, Tendsto (fun n => v (j n) x) atTop (𝓝 (w x)) := by
  choose R hR using choose_radius (E := E) hs
  obtain ⟨l,hl,hL⟩ := samples R (fun n => (hR n).1) hb
  choose N hN using hL
  obtain ⟨i,hj,hj'⟩ := diagonal N
  let j := l ∘ i
  have hrows := row_growth (fun n => hi (j n)) (fun n => hk (j n))
  have hrow : ∀ᵐ x : E, ∀ n, Integrable (fun y => form (S n) (v n) (v n) (x,y)) :=
    ae_all_iff.mpr (fun n => (hi n).prod_right_ae)
  have hc : ∀ᵐ x : E, CauchySeq (fun n => v (j n) x) := by
    filter_upwards [hrows,hrow] with x hx hy
    obtain ⟨k₀,hk₀⟩ := exists_nat_gt (dist x 0)
    apply fast_limit
    filter_upwards [hx,(tendsto_add_atTop_nat 1).eventually hx,eventually_ge_atTop k₀]
      with k h₁ h₂ h₃
    have hxk : x ∈ closedBall (0:E) k :=
      mem_closedBall.mpr (hk₀.le.trans (Nat.cast_le.mpr h₃))
    obtain ⟨z,hz,hz'⟩ := hN k (i k) (hj' k) (i (k+1))
      ((hj' k).trans (hj.monotone (Nat.le_succ _))) x hxk
    have haux : ∀ n, row (S n) (v n) x ≤ 2^(k+1) →
        dist (v n x) (avg (v n) z (R k)) ≤ (1/2:ℝ)^k := by
      intro n hn
      have h := osc_row hs (hσ n) (hR k).1 (hR k).2.1 (hw n) (hb n) x z hz (hy n)
      have h' := h.trans ((mul_le_mul_of_nonneg_left hn (scale_pos s (hR k).1).le).trans
        (hR k).2.2)
      rw [Real.dist_eq]
      exact (sq_le_sq.mp h').trans_eq (abs_of_pos (by positivity))
    have h₁' := haux (j k) (h₁.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)))
    have h₂' := haux (j (k+1)) h₂
    apply (dist_triangle _ (avg (v (j k)) z (R k)) _).trans
    apply (add_le_add h₁' (dist_triangle _ (avg (v (j (k+1))) z (R k)) _)).trans
    rw [dist_comm (avg (v (j (k+1))) z (R k)) (v (j (k+1)) x)]
    exact (add_le_add le_rfl (add_le_add hz' h₂')).trans_eq (by ring)
  let u := fun x => limUnder atTop (fun n => v (j n) x)
  have hu : ∀ᵐ x, Tendsto (fun n => v (j n) x) atTop (𝓝 (u x)) :=
    hc.mono fun _ h => tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete h)
  have hm := aemeasurable_of_tendsto_metrizable_ae atTop (fun n => (hw (j n)).aemeasurable) hu
  refine ⟨j,hl.comp hj,hm.mk u,hm.measurable_mk,?_⟩
  filter_upwards [hu,hm.ae_eq_mk] with x hx hx'
  rwa [← hx']

end Variation

end Spectral

end NonLocalLib.Application.E6Continue
