module

public import NonLocalLib.Application.S10Mass
public import NonLocalLib.Kernel.SupportedShift
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# S10 · Uniform stability in the reconstructed norm

Leng, Tian, Trask and Foster, arXiv:1907.12031v3, (2.4), (4.3)–(4.9).
The input identities are the Fourier representations in Lemmas 4.2–4.3.
A finite-width estimate supplies Galerkin coercivity; the mass floor
is applied to both input and restricted output.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.S10.Stability
open Real MeasureTheory Set Filter NonLocalLib.Kernel.SupportedShift

variable {d : ℕ} {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

def cBound (d : ℕ) (R D : ℝ) := (d:ℝ) / (R+D)^2

structure Physical (μ : Measure (Space d)) (v : Space d → ℝ)
    (R D m A : ℝ) : Prop where
  diam : Narrow v R
  support : ∀ᵐ z ∂μ, ‖z‖ ≤ D
  second : Integrable (fun z => ‖z‖^2) μ
  moment : (∫ z, ‖z‖^2 ∂μ) = 2 * (d:ℝ)
  i0 : Integrable (fun x => (v x)^2)
  ij : ∀ᵐ z ∂μ, Integrable (edge v z)
  int : Integrable (jumps volume v) μ
  mass : massSq volume v = m^2
  energy : (∫ z, jumps volume v z ∂μ) = 2 * A

theorem coercivity {μ : Measure (Space d)} {v : Space d → ℝ} {R D m A : ℝ}
    (p : Physical μ v R D m A) (hR : 0 < R) (hD : 0 ≤ D) :
    cBound d R D * m^2 ≤ A := by
  have h := poincare volume hR.le p.diam p.support p.second p.i0 p.ij p.int
  rw [p.moment,p.mass,p.energy] at h
  unfold cBound
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < (R+D)^2)]
  linarith only [h]

variable {ν : Measure (Frequency d)} {w : Frequency d → Alias d → ℝ}
    {u Au : X} {c m n : ℝ}

theorem transfer (hc : 0 ≤ c) (hm : 0 ≤ m) (hn : 0 ≤ n)
    (hz : u = 0 → m = 0)
    {F G : Frequency d → ℝ} (pin : Parseval ν F ‖u‖ m) (pout : Parseval ν G ‖Au‖ n)
    (hw : ∀ ξ j, 0 ≤ w ξ j) (hs : ∀ ξ, Summable (aliasRow w 1 ξ))
    (hi : ∀ k ∈ ({1,2} : Set ℕ), Integrable (fun ξ => ∑' j, aliasRow w k ξ j) ν)
    (gal : c*m^2 ≤ ∫ ξ, ∑' j, aliasRow w 2 ξ j ∂ν)
    (coll : (∫ ξ, ∑' j, aliasRow w 1 ξ j ∂ν) = inner ℝ u Au) :
    c * (floorFactor d)^2 * m ≤ n := by
  by_cases he : u = 0
  · rw [hz he,mul_zero]
    exact hn
  have pos := norm_pos_iff.mpr he
  have ga : (c*m*floorFactor d/‖u‖) * ‖u‖^2 ≤ ∫ ξ, ∑' j, aliasRow w 2 ξ j ∂ν := by
    apply le_trans _ gal
    rw [sq ‖u‖, ← mul_assoc,div_mul_cancel₀ _ pos.ne',mul_assoc]
    exact (mul_le_mul_of_nonneg_left (lower_norm pin hm) (mul_nonneg hc hm)).trans_eq
      (by ring)
  have b := norm_stability ν u Au _ hw hs hi ga coll
  rw [div_mul_cancel₀ _ pos.ne'] at b
  apply le_trans _ (lower_norm pout hn)
  apply le_trans _ (mul_le_mul_of_nonneg_left b (floor_pos d).le)
  exact le_of_eq (by ring)

end NonLocalLib.Application.S10.Stability
