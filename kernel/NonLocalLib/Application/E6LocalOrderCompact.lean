module

public import NonLocalLib.Application.E6LocalOrderBad
public import NonLocalLib.Application.E6LocalOrderDeviation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Almost everywhere subsequences uniform up to the second order
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue.Spectral.LocalOrder
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open E6Conservation E12Energy Module FourierTransform
open scoped ContDiff RealInnerProductSpace
open E6TimePairing E6Dissipation E6Coercivity E6EulerSpatial
open Variation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {σ c r m a b h p q K B s d δ ε A D : ℝ} {φ ψ w v u g f : E → ℝ} {ξ z : E}
    {S M H : ℕ → ℝ} {V : ℕ → E → ℝ}

variable {R : ℕ → ℝ}
theorem extract (hm : ∀ i, Measurable (V i)) (hi : ∀ i, Integrable (V i))
    (hb : ∀ i, ∀ᵐ x, |V i x| ≤ B) (h : Modulus V) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ ∃ w : E → ℝ, Measurable w ∧
      ∀ᵐ x, Tendsto (fun n => V (j n) x) atTop (𝓝 (w x)) := by
  obtain ⟨R,hR,he⟩ := radii hm hi h
  obtain ⟨l,hl,hL⟩ := samples R hR hb
  choose N hN using hL
  obtain ⟨i,hj,hj'⟩ := diagonal N
  let j := l ∘ i
  have hc : ∀ᵐ x : E, CauchySeq (fun n => V (j n) x) := by
    filter_upwards [he j,he (fun k => j (k+1))] with x hx hy
    obtain ⟨k₀,hk₀⟩ := exists_nat_gt (dist x 0)
    apply fast_limit
    filter_upwards [hx,hy,eventually_ge_atTop k₀] with k h₁ h₂ h₃
    have hxk : x ∈ closedBall (0:E) k :=
      mem_closedBall.mpr (hk₀.le.trans (Nat.cast_le.mpr h₃))
    obtain ⟨z,hz,hz'⟩ := hN k (i k) (hj' k) (i (k+1))
      ((hj' k).trans (hj.monotone (Nat.le_succ _))) x hxk
    have h₁' := (deviation (hi (j k)) (hR k) hz).trans h₁
    have h₂' := (deviation (hi (j (k+1))) (hR k) hz).trans h₂
    apply (dist_triangle _ (avg (V (j k)) z (R k)) _).trans
    apply (add_le_add h₁' (dist_triangle _ (avg (V (j (k+1))) z (R k)) _)).trans
    rw [dist_comm (avg (V (j (k+1))) z (R k)) (V (j (k+1)) x)]
    exact (add_le_add le_rfl (add_le_add hz' h₂')).trans_eq (by ring)
  let u := fun x => limUnder atTop (fun n => V (j n) x)
  have hu : ∀ᵐ x, Tendsto (fun n => V (j n) x) atTop (𝓝 (u x)) :=
    hc.mono fun _ h => tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete h)
  have hm := aemeasurable_of_tendsto_metrizable_ae atTop (fun n => (hm (j n)).aemeasurable) hu
  refine ⟨j,hl.comp hj,hm.mk u,hm.measurable_mk,?_⟩
  filter_upwards [hu,hm.ae_eq_mk] with x hx hx'
  rwa [← hx']

end NonLocalLib.Application.E6Continue.Spectral.LocalOrder
