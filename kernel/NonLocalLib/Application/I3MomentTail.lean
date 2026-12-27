module

public import NonLocalLib.Application.I3MomentMajorant
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integrable domination on a neighborhood of each observation point
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I3.Moment
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace FourierTransform
open NonLocalLib.Kernel

variable {n : ℕ} {s a d r R B t : ℝ} {k : ℕ}
local notation "X" => Space n

variable {u g : Space n → ℝ} {w f : Space n → ℂ}
variable {x y v c : Space n} {Ω : Set (Space n)}

theorem decay {L T b q : ℝ} (hL : 0 < L) (hT : 0 < T)
    (hb : T ≤ L * b) (hq : 0 ≤ q) :
    b^(-q) ≤ L^q * T^(-q) := by
  have hb' := pos_of_mul_pos_right (hT.trans_le hb) hL.le
  have hh := rpow_le_rpow hT.le hb hq
  rw [mul_rpow hL.le hb'.le] at hh
  rw [rpow_neg hb'.le,rpow_neg hT.le]
  have ht := rpow_pos_of_pos hT q
  have hp := rpow_pos_of_pos hb' q
  field_simp
  exact hh.trans_eq (mul_comm _ _)

theorem dominate (hu : Gap u Ω) (hx : x ∈ Ω) (v : X) (hd : (n:ℝ) < d-k) :
    ∃ M : X → ℝ, Integrable M ∧ ∀ᶠ z in 𝓝 x, ∀ y, ‖term u d k v z y‖ ≤ M y := by
  obtain ⟨L,hL,hz⟩ := local_distance hu hx
  obtain ⟨B,hB⟩ := hu.bound
  have hbn : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hh := integrable_one_add_norm (E:=X) (μ:=volume)
    (show (Module.finrank ℝ X:ℝ) < d-k by simpa [Space] using hd)
  have hp := (Nat.cast_nonneg n).trans hd.le
  refine ⟨_,(hh.const_mul (L^(d-(k:ℝ)))).const_mul (B*‖v‖^k),?_⟩
  filter_upwards [hz] with z hz' y
  by_cases he : u y = 0
  · simp only [term,he,zero_mul,norm_zero]
    positivity
  have ht : 0 < 1+‖y‖ := by positivity
  have h₁ := hz' y he
  have h₂ := pos_of_mul_pos_right (ht.trans_le h₁) hL.le
  exact (term_bound (hB y) h₂ v d k).trans
    (mul_le_mul_of_nonneg_left (decay hL ht h₁ hp) (by positivity))

theorem term_int (hu : Gap u Ω) (hx : x ∈ Ω) (v : X) (hd : (n:ℝ) < d-k) :
    Integrable (term u d k v x) := by
  obtain ⟨M,hM,hN⟩ := dominate hu hx v hd
  exact hM.mono' (term_meas hu.cont d k v x).aestronglyMeasurable
    (ae_of_all _ hN.self_of_nhds)

end NonLocalLib.Application.I3.Moment
