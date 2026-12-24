module

public import NonLocalLib.Application.S15CartesianGrid
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith

/-!
# S15 · The continuum moment from the raw radial profile

Du, Tao, Tian and Yang (2019), pp. 610 and 612–613.
https://doi.org/10.1093/imanum/dry011
-/

@[expose] public section

noncomputable section
namespace NonLocalLib.Application.S15.Cartesian
open MeasureTheory Set NonLocalLib.Kernel NonLocalLib.Kernel.SymmetricMoments

variable {d N : ℕ} {h R : ℝ}

/-! ## The radial continuum measure

A real profile on the open radial interval may be arbitrarily singular at
zero. Values at zero and beyond the horizon are immaterial. The Euclidean
radius below is the square root of the sum of squared coordinates. It is
never the default infinity norm of a Pi type.
-/

variable {ρ : ℝ → ℝ}

def profile (R : ℝ) (ρ : ℝ → ℝ) (r : ℝ) : ℝ :=
  if r ∈ Ioo 0 R then ρ r else 0

def density (R : ℝ) (ρ : ℝ → ℝ) (y : Fin d → ℝ) : ENNReal :=
  ENNReal.ofReal (profile R ρ (Real.sqrt (lengthSq y)))

def radial (d : ℕ) (R : ℝ) (ρ : ℝ → ℝ) : Measure (Fin d → ℝ) :=
  volume.withDensity (density R ρ)

lemma profile_measurable (hρ : AntitoneOn ρ (Ioo 0 R)) : Measurable (profile R ρ) := by
  apply measurable_of_restrict_of_restrict_compl (s := Ioo 0 R) measurableSet_Ioo
  · have hf : (Ioo 0 R).domRestrict (profile R ρ) = fun r => ρ r.val := by
      funext r
      exact ite_eq_left r.property
    rw [hf]
    exact (antitoneOn_iff_antitone.mp hρ).measurable
  · have hf : ((Ioo 0 R)ᶜ).domRestrict (profile R ρ) = fun _ => 0 := by
      funext r
      exact ite_eq_right (show r.val ∉ Ioo 0 R from r.property)
    rw [hf]
    exact measurable_const

lemma density_measurable (hρ : AntitoneOn ρ (Ioo 0 R)) :
    Measurable (density (d := d) R ρ) :=
  ((profile_measurable hρ).comp lengthSq_measurable.sqrt).ennreal_ofReal

lemma radial_support (hρ : AntitoneOn ρ (Ioo 0 R)) (hR : 0 < R) :
    ∀ᵐ y ∂radial d R ρ, lengthSq y < R ^ 2 := by
  refine (ae_withDensity_iff (density_measurable hρ)).2 (Filter.Eventually.of_forall ?_)
  intro y hy
  by_contra he
  have hn : Real.sqrt (lengthSq y) ∉ Ioo 0 R :=
    fun hr => he ((Real.sqrt_lt' hR).mp hr.2)
  simp [density, profile, hn] at hy

lemma zero_of_lengthSq {y : Fin d → ℝ} (hy : lengthSq y = 0) : y = 0 := by
  funext j
  have h := coord_sq_le y j
  change y j = 0
  nlinarith

/-- An integral in the radial measure is precisely the ordinary weighted ball
integral for functions vanishing at zero, including all increments below. -/
theorem integral_radial (hR : 0 < R) (hρ : AntitoneOn ρ (Ioo 0 R))
    (hn : ∀ r ∈ Ioo 0 R, 0 ≤ ρ r) (f : (Fin d → ℝ) → ℝ) (hf : f 0 = 0) :
    (∫ y, f y ∂radial d R ρ) =
    ∫ y in {y : Fin d → ℝ | lengthSq y < R ^ 2}, ρ (Real.sqrt (lengthSq y)) * f y := by
  rw [radial, integral_withDensity_eq_integral_toReal_smul (density_measurable hρ)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    ← integral_indicator (measurableSet_lt lengthSq_measurable measurable_const)]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall ?_
  intro y
  by_cases hz : lengthSq y = 0
  · have hfy : f y = 0 := by rw [zero_of_lengthSq hz, hf]
    simp [Set.indicator, hfy]
  by_cases hy : lengthSq y < R ^ 2
  · have hr : Real.sqrt (lengthSq y) ∈ Ioo 0 R :=
      ⟨Real.sqrt_pos.mpr (lt_of_le_of_ne (lengthSq_nonneg y) (Ne.symm hz)),
      (Real.sqrt_lt' hR).mpr hy⟩
    simp [Set.indicator, hy, density, profile, hr, ENNReal.toReal_ofReal (hn _ hr)]
  · have hr : Real.sqrt (lengthSq y) ∉ Ioo 0 R :=
      fun he => hy ((Real.sqrt_lt' hR).mp he.2)
    simp [Set.indicator, hy, density, profile, hr]

/-- Measure-preserving changes of coordinates that preserve the sum of
squares also preserve radial integration. -/
lemma integral_symmetry (hρ : AntitoneOn ρ (Ioo 0 R))
    (e : (Fin d → ℝ) ≃ᵐ (Fin d → ℝ)) (he : MeasurePreserving e volume volume)
    (hs : ∀ y, lengthSq (e y) = lengthSq y) (f : (Fin d → ℝ) → ℝ) :
    (∫ y, f (e y) ∂radial d R ρ) = ∫ y, f y ∂radial d R ρ := by
  have ht : ∀ᵐ y ∂(volume : Measure (Fin d → ℝ)), density R ρ y < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  simp only [radial, integral_withDensity_eq_integral_toReal_smul (density_measurable hρ) ht]
  simpa only [density, hs] using he.integral_comp' (fun y => (density R ρ y).toReal • f y)

def flip (k : Fin d) : (Fin d → ℝ) ≃ᵐ (Fin d → ℝ) :=
  MeasurableEquiv.piCongrRight
    (fun j => if j = k then MeasurableEquiv.neg ℝ else MeasurableEquiv.refl ℝ)

def exchange (k l : Fin d) : (Fin d → ℝ) ≃ᵐ (Fin d → ℝ) :=
  MeasurableEquiv.piCongrLeft (fun _ => ℝ) (Equiv.swap k l)

lemma flip_apply (k : Fin d) (y : Fin d → ℝ) (j : Fin d) :
    flip k y j = if j = k then -y j else y j := by
  change (if j = k then MeasurableEquiv.neg ℝ else MeasurableEquiv.refl ℝ) (y j) = _
  split <;> rfl

lemma exchange_apply (k l : Fin d) (y : Fin d → ℝ) (j : Fin d) :
    exchange k l y j = y (Equiv.swap k l j) := by
  simpa only [exchange, Equiv.swap_apply_self] using
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ)
      (Equiv.swap k l) y (Equiv.swap k l j)

lemma flip_volume (k : Fin d) : MeasurePreserving (flip k) volume volume := by
  let f (j : Fin d) := (if j = k then MeasurableEquiv.neg ℝ else MeasurableEquiv.refl ℝ)
  apply volume_preserving_pi (f := fun j => ⇑(f j))
  intro j
  unfold f
  split
  · exact Measure.measurePreserving_neg (volume : Measure ℝ)
  · exact MeasurePreserving.id _

lemma exchange_volume (k l : Fin d) : MeasurePreserving (exchange k l) volume volume :=
  volume_measurePreserving_piCongrLeft (fun _ => ℝ) (Equiv.swap k l)

lemma lengthSq_flip (k : Fin d) (y : Fin d → ℝ) :
    lengthSq (flip k y) = lengthSq y := by
  apply Finset.sum_congr rfl
  intro j _
  rw [flip_apply]
  split <;> simp

lemma lengthSq_exchange (k l : Fin d) (y : Fin d → ℝ) :
    lengthSq (exchange k l y) = lengthSq y := by
  simp only [lengthSq, exchange_apply]
  exact Equiv.sum_comp (Equiv.swap k l) (fun j => (y j) ^ 2)

lemma oneNorm_flip (k : Fin d) (y : Fin d → ℝ) :
    oneNorm (flip k y) = oneNorm y := by
  apply Finset.sum_congr rfl
  intro j _
  rw [flip_apply]
  split <;> simp

lemma oneNorm_exchange (k l : Fin d) (y : Fin d → ℝ) :
    oneNorm (exchange k l y) = oneNorm y := by
  simp only [oneNorm, exchange_apply]
  exact Equiv.sum_comp (Equiv.swap k l) (fun j => |y j|)

lemma product_integrable {μ : Measure (Fin d → ℝ)} (hi : Integrable lengthSq μ)
    (k l : Fin d) : Integrable (fun y => y k * y l) μ := by
  refine hi.mono' ((measurable_pi_apply k).mul (measurable_pi_apply l)).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun y => ?_
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith [coord_sq_le y k, coord_sq_le y l,
    sq_nonneg (y k + y l), sq_nonneg (y k - y l)]

/-- Isotropy and the scalar normalization yield the identity moment matrix.
A nonzero real integral already entails integrability in Lean. -/
theorem identity_moment (hρ : AntitoneOn ρ (Ioo 0 R))
    (hm : (∫ y, lengthSq y ∂radial d R ρ) = (d : ℝ)) :
    IdentityMoment (radial d R ρ) := by
  have hint (k : Fin d) : Integrable lengthSq (radial d R ρ) := by
    by_contra h
    have hd : (0 : ℝ) < d := by exact_mod_cast (Nat.zero_le k.val).trans_lt k.isLt
    exact hd.ne (by rw [← hm, integral_undef h])
  refine ⟨fun k l => product_integrable (hint k) k l, ?_⟩
  intro k l
  by_cases he : k = l
  · subst l
    rw [ite_eq_left rfl]
    have hd : (0 : ℝ) < d := by exact_mod_cast (Nat.zero_le k.val).trans_lt k.isLt
    have heq (j : Fin d) :
        (∫ y, y j * y j ∂radial d R ρ) = ∫ y, y k * y k ∂radial d R ρ := by
      symm
      simpa only [exchange_apply, Equiv.swap_apply_left] using
        integral_symmetry hρ (exchange j k) (exchange_volume j k)
          (lengthSq_exchange j k) (fun y => y j * y j)
    simp only [lengthSq, sq] at hm
    rw [integral_finsetSum _ (fun j _ => product_integrable (hint k) j j)] at hm
    simp only [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hm
    apply mul_left_cancel₀ hd.ne'
    simpa only [mul_one] using hm
  · rw [ite_eq_right he, ← self_eq_neg]
    symm
    simpa only [flip_apply, ite_true, ite_eq_left rfl, ite_eq_right (Ne.symm he), neg_mul,
      integral_neg] using integral_symmetry hρ (flip k) (flip_volume k)
        (lengthSq_flip k) (fun y => y k * y l)

#print axioms integral_radial
#print axioms identity_moment

end NonLocalLib.Application.S15.Cartesian
