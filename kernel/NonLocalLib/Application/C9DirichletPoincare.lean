module

public import NonLocalLib.Application.C9DirichletGraph
public import NonLocalLib.Application.C9DirichletIncrement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A zero-exterior Poincaré estimate by a single separating translation
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C9.Dirichlet
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped FourierTransform RealInnerProductSpace ComplexConjugate SchwartzMap
open NonLocalLib.Kernel

variable {n : ℕ} {s a b c C t r : ℝ}
local notation "X" => Space n


variable {Ω : Set (Space n)}

theorem separated [NeZero n] (hb : Bornology.IsBounded Ω) :
    ∃ z : X, ∀ x ∈ Ω, x+z ∉ Ω := by
  obtain ⟨R,hR⟩ := hb.exists_norm_le
  obtain ⟨z,hz⟩ := NormedSpace.exists_lt_norm ℝ X (2*R)
  refine ⟨z,?_⟩
  intro x hx he
  have h := norm_sub_le (x+z) x
  rw [add_sub_cancel_left] at h
  linarith only [h,hz,hR _ hx,hR _ he]

theorem lower (ho : IsOpen Ω) {u : Field n}
    (hu : (u : X → ℝ) =ᵐ[volume.restrict Ωᶜ] 0)
    {z : X} (hz : ∀ x ∈ Ω, x+z ∉ Ω) :
    ‖u‖^2 ≤ ‖shift z (embed n u)-embed n u‖^2 := by
  have he : ∀ᵐ x ∂volume, x ∈ Ωᶜ → u x = 0 :=
    (ae_restrict_iff' ho.measurableSet.compl).mp hu
  have ha := (measurePreserving_add_right volume z).quasiMeasurePreserving
  rw [sq_real,sq_real]
  apply integral_mono_ae (integrable_sq u) (integrable_sq _)
  filter_upwards [he,ha.ae he,embed_ae u,ha.ae (embed_ae u),shift_ae z (embed n u),
    Lp.coeFn_sub (shift z (embed n u)) (embed n u)] with x h h' ex ex' ht hh
  rw [hh,Pi.sub_apply,ht,ex,ex']
  by_cases hx : x ∈ Ω
  · simp [h' (hz x hx)]
  rw [h hx,norm_zero]
  simpa using sq_nonneg ((‖(u (x+z):ℂ)‖))

theorem poincare [NeZero n] (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hs : 0 < s) (hl : s < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ w : Field n,
      (J n s w : X → ℝ) =ᵐ[volume.restrict Ωᶜ] 0 → c*‖w‖^2 ≤ ‖D n s w‖^2 := by
  obtain ⟨z,hz⟩ := separated hb
  refine ⟨((2+‖z‖)^2+1)⁻¹,by positivity,?_⟩
  intro w hw
  rw [inv_mul_le_iff₀ (by positivity)]
  have h := (lower ho hw hz).trans (increment hs hl.le (gradient hs.le w) z)
  linarith only [h,graph_le hs hl.le w]



#print axioms NonLocalLib.Application.C9.Dirichlet.poincare

end NonLocalLib.Application.C9.Dirichlet
