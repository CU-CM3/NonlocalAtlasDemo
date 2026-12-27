module

public import NonLocalLib.Application.F1EndpointRadius
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform fractional energy of a separating layer
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F1.Endpoint
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

variable {d : ℕ} {p s q θ r a b c x y z t : ℝ} {k n : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {X Y : E}
variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
open Module
namespace Region
variable {D : Region E}

def constant (D : Region E) := 128*D.diameter^((finrank ℝ E:ℝ)+1)

omit [BorelSpace E] [FiniteDimensional ℝ E] in
theorem constant_pos (D : Region E) : 0 < D.constant := by
  have h := zero_lt_one.trans_le D.one
  unfold constant
  positivity

theorem capacity (g : Orders (finrank ℝ E) s p) (h : D.FiniteEnergy s p f)
    {U V : Set E} (hU : MeasurableSet U) (hV : MeasurableSet V)
    (ha : a ∈ Ioc (0:ℝ) 1)
    (hi : a/4 ≤ D.μ.real U) (lo : D.μ.real V ≤ a/2)
    (hu : 0 ≤ b) (hs : ∀ x ∈ U, ∀ y ∉ V, |f x-f y| = b) :
    a^ratio (finrank ℝ E) s p * b^p ≤ D.constant * (1-s)*D.energy s p f := by
  let t := radius (finrank ℝ E) a
  let r := t*D.diameter
  let A := weight (finrank ℝ E) s p
  let R := (r^A)⁻¹
  have ht : t ∈ Ioc (0:ℝ) 1 := rad_mem ha _
  have rt := rad_pow ha.1 g.dim_pos
  change t^finrank ℝ E = a at rt
  have hr := mul_pos ht.1 (zero_lt_one.trans_le D.one)
  have hR : 0 ≤ R := (inv_pos.mpr (Real.rpow_pos_of_pos hr _)).le
  have l := h.layer hR
  have m := h.layer (show 0 ≤ R/2^A by positivity)
  have h₁ := occupancy hU hV hi lo ⟨ht.1.le,ht.2⟩ (by rw [rt];linarith [ha.1])
    (show 0 ≤ R/2*b^p by positivity) (m.sub l)
    (fun _ => cut_diff hr g.range)
    (fun x hx y hy hl => by
      rw [← hs x hx y hy]
      exact cut_scale hr g.pos g.range hl)
  rw [rt] at h₁
  have k := h₁.trans (h.budget g hR)
  have hb := zero_lt_one.trans_le D.one
  rw [← match_volume (x := b^p) g ha.1 D.one]
  apply (mul_le_mul_of_nonneg_left k (show 0 ≤ 16*D.diameter^A by positivity)).trans
  have y := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le D.one g.scale)
    (mul_nonneg g.drop.le (D.energy_nn s p f))
  unfold constant
  change 16*D.diameter^weight (finrank ℝ E) s p * _ ≤ _
  linarith

#print axioms capacity
end Region

end NonLocalLib.Application.F1.Endpoint
