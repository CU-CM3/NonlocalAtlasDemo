module

public import NonLocalLib.Application.E5RawInput
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E5 · Spatial comparison by clipped pressure differences

The full unbounded pressure need not be integrable against the
boundary difference. The compact-test extension is applied to each
bounded truncation. A single nonzero clipping level suffices for
strict identification when the primitive vanishes.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E5Raw
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace

open E5Harmonic

open E6Continue E6Continue.Spectral E6TimePairing Module FourierTransform
open scoped ContDiff ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {m a b r s : ℝ} {φ ψ : E → ℝ} {ξ z : E}
    {f g : State E} {U V : ℝ≥0 → State E}
    {J : Resolver (volume : Measure E)} {T : Flow (bounded (volume : Measure E))}


open E5Physical E5Velocity E6Continue.Distribution E6Continue.Density
variable {P Q : ℝ → Energy (bond E 1)} {W : ℝ → Dir E} {t : ℝ}

variable {A B X : Energy (bond E 1)} {u v : State E}


theorem clipped (hm : 0 < m)
    (h : SmoothIdentity volume (bond E 1) (⇑u-⇑v) X)
    (n : ℕ) (hw : Test (bond E 1) (clip n ∘ ImplicitFlow.trace m u v) A) :
    E5Tests.dual volume (⇑u-⇑v) (clip n ∘ ImplicitFlow.trace m u v) = ⟪X,A⟫ := by
  obtain ⟨D,hD⟩ := hw.bound
  let F := fun r : ℝ × ℝ => clip n (pressure m r.1 - pressure m r.2)
  have hF : Continuous F :=
    ((((pcontinuous hm).comp continuous_fst).sub ((pcontinuous hm).comp continuous_snd)).max
      continuous_const).min continuous_const
  have hz : F (0,0) = 0 := by
    change clip n (pressure m 0-pressure m 0) = 0
    rw [sub_self,clip_same n (by simp)]
  have hu := L1.integrable_coeFn u
  have hv := L1.integrable_coeFn v
  exact extended oneOrder (coefficient_pos oneOrder) h (hu.sub hv) hw.toLift
    (fun x => (Real.norm_eq_abs _).symm.trans_le (hD x)) hF.continuousAt hz hu hv
    (Eventually.of_forall fun _ => rfl)

theorem clipped_nonnegative (hm : 0 < m) (n : ℕ) (r s : ℝ) :
    0 ≤ (r-s) * clip n (pressure m r - pressure m s) := by
  have hp : Monotone (clip n) := fun _ _ h => min_le_min (max_le_max h le_rfl) le_rfl
  have hz : clip n 0 = 0 := clip_same n (by simp)
  rcases le_total s r with he|he
  · exact mul_nonneg (sub_nonneg.mpr he)
      (hz.symm.trans_le (hp (sub_nonneg.mpr ((pressure_strict hm).monotone he))))
  exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr he)
    ((hp (sub_nonpos.mpr ((pressure_strict hm).monotone he))).trans_eq hz)

theorem clipped_strict (hm : 0 < m) {r s : ℝ}
    (h : (r-s) * clip 1 (pressure m r - pressure m s) = 0) : r = s := by
  rcases lt_trichotomy r s with h'|h'|h'
  · have hn : clip 1 (pressure m r - pressure m s) < 0 :=
      lt_of_le_of_lt (min_le_left _ _) (max_lt (sub_neg.mpr (pressure_strict hm h')) (by norm_num))
    exact ((mul_pos_of_neg_of_neg (sub_neg.mpr h') hn).ne' h).elim
  · exact h'
  have hp : 0 < clip 1 (pressure m r - pressure m s) :=
    lt_min (lt_max_of_lt_left (sub_pos.mpr (pressure_strict hm h'))) (by norm_num)
  exact ((mul_pos (sub_pos.mpr h') hp).ne' h).elim

theorem monotone (hm : 0 < m) (hu : Power (bond E 1) m u A)
    (hv : Power (bond E 1) m v B)
    (h : SmoothIdentity volume (bond E 1) (⇑u-⇑v) X) :
    0 ≤ ⟪X,A-B⟫ := by
  choose H hH using clip_test (hu.sub hv)
  apply ge_of_tendsto (clip_limit (hu.sub hv) X hH)
  exact Eventually.of_forall fun n =>
    (integral_nonneg (μ := (volume : Measure E))
      (fun x => clipped_nonnegative hm n (u x) (v x))).trans_eq (clipped hm h n (hH n))

theorem strict (hm : 0 < m) (hu : Power (bond E 1) m u A)
    (hv : Power (bond E 1) m v B)
    (h : SmoothIdentity volume (bond E 1) (⇑u-⇑v) 0) :
    u = v := by
  obtain ⟨H,hH⟩ := clip_test (hu.sub hv) 1
  have h₀ := clipped hm h 1 hH
  rw [inner_zero_left] at h₀
  have hi := hH.pair ((L1.integrable_coeFn u).sub (L1.integrable_coeFn v))
  have he := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall (fun x => clipped_nonnegative hm 1 (u x) (v x))) hi).mp h₀
  exact Lp.ext (he.mono fun x hx => clipped_strict hm hx)

#print axioms monotone
#print axioms strict

end NonLocalLib.Application.E5Raw
