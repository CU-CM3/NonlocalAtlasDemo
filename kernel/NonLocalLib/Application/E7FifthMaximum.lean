module

public import NonLocalLib.Application.E7FifthContact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E7 · Attaining a weighted maximum in space and time

Caffarelli and Vázquez, arXiv:1001.0410v2 (2010), pp. 10–20.
The barrier is positive, and its quadratic term localizes a violation.
The maximum may occur at the upper endpoint of the time interval.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E7Fifth
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {a T t A C L η : ℝ}
    {x e : E} {U : ℝ → E → ℝ}

theorem left_derivative {f : ℝ → ℝ} {d : ℝ} (ht : 0 < t)
    (hf : HasDerivAt f d t) (hu : ∀ r ∈ Icc 0 t, f r ≤ f t) : 0 ≤ d := by
  refine ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hf).1 ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht)]
    with r hr hr'
  have ht' : r < t := hr
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hu _ ⟨(show 0 < r from hr').le,ht'.le⟩))
    (sub_nonpos.mpr ht'.le)

omit [FiniteDimensional ℝ E] in
theorem height (hA : 0 < A) (hη : 0 < η) (a : ℝ) (e x : E) :
    η*‖x‖ ≤ barrier a A η e x := by
  apply le_add_of_nonneg_of_le (by positivity)
  apply mul_le_mul_of_nonneg_left _ hη.le
  linarith only [sq_nonneg (‖x‖-1),norm_nonneg x]

theorem touching (ha : 0 < a) (hA : 0 < A) (hη : 0 < η) (he : ‖e‖ ≤ 1)
    (hC : 0 ≤ C) (hT : 0 ≤ T)
    (hc : ContinuousOn (fun p : ℝ × E => U p.1 p.2) (Ici 0 ×ˢ univ))
    (hL : ∀ t, 0 ≤ t → ∀ z, U t z ≤ L)
    (h₀ : ∀ z, U 0 z ≤ A * exp (-a*‖z‖))
    (h : exp (C*T) * barrier a A η e x < U T x) :
    ∃ t > 0, ∃ z : E, ∃ K > (1:ℝ),
      U t z = K * barrier a A η e z ∧
      (∀ w, U t w ≤ K * barrier a A η e w) ∧
      (∀ v, HasDerivAt (fun s => U s z) v t → C * U t z ≤ v) := by
  let := FiniteDimensional.proper ℝ E
  let B := barrier a A η e
  let R := max ‖x‖ (L/η)
  let S := Icc (0:ℝ) T ×ˢ closedBall (0:E) R
  let Q := fun p : ℝ × E => U p.1 p.2 / (exp (C*p.1)*B p.2)
  have hp (w : E) : 0 < B w := hη.trans_le (barrier_floor hA hη _ _ _)
  have hp' (s : ℝ) (w : E) : 0 < exp (C*s)*B w := mul_pos (exp_pos _) (hp _)
  have hcont : ContinuousOn Q S := by
    refine ContinuousOn.div (hc.mono ?_) ?_ ?_
    · intro p h
      exact ⟨h.1.1,mem_univ _⟩
    · exact (Continuous.mul (by fun_prop : Continuous (fun p : ℝ × E => exp (C*p.1)))
        ((barrier_continuous a A η e).comp continuous_snd)).continuousOn
    · exact fun _ _ => (hp' _ _).ne'
  have hmem : (T,x) ∈ S := ⟨⟨hT,le_rfl⟩,mem_closedBall.mpr
    (by rw [dist_zero_right]; exact le_max_left _ _)⟩
  obtain ⟨⟨t,z⟩,⟨ht,_⟩,hmax⟩ :=
    (isCompact_Icc.prod (isCompact_closedBall (0:E) R)).exists_isMaxOn ⟨_,hmem⟩ hcont
  let q := Q (t,z)
  have hq : 1 < q := ((one_lt_div (hp' T x)).mpr h).trans_le (hmax hmem)
  have ht₀ : 0 < t := by
    rcases (show 0 ≤ t from ht.1).eq_or_lt with ht'|ht'
    · subst t
      apply False.elim (not_le_of_gt hq _)
      unfold q Q
      simp only [mul_zero,exp_zero,one_mul]
      exact (div_le_one (hp z)).mpr ((h₀ z).trans (initial ha hA hη he _))
    exact ht'
  have hglobal (s : ℝ) (hs : s ∈ Icc 0 t) (w : E) :
      U s w ≤ q * exp (C*s) * B w := by
    rw [mul_assoc]
    apply (div_le_iff₀ (hp' s w)).mp
    by_cases hw : w ∈ closedBall (0:E) R
    · exact hmax (show (s,w) ∈ S from ⟨⟨hs.1,hs.2.trans ht.2⟩,hw⟩)
    have hr : R < ‖w‖ := by simpa [mem_closedBall] using hw
    have hl : L ≤ η * ‖w‖ := by
      rw [mul_comm]
      exact (div_le_iff₀ hη).mp ((le_max_right _ _).trans hr.le)
    apply le_trans _ hq.le
    apply (div_le_one (hp' s w)).mpr
    exact (hL _ hs.1 _).trans (hl.trans ((height hA hη a e w).trans
      (le_mul_of_one_le_left (hp w).le (one_le_exp (mul_nonneg hC hs.1)))))
  have heq : U t z = q * exp (C*t) * B z := by
    rw [mul_assoc]
    exact ((div_eq_iff (hp' t z).ne').mp rfl)
  refine ⟨t,ht₀,z,q * exp (C*t),hq.trans_le
    (le_mul_of_one_le_right (zero_lt_one.trans hq).le (one_le_exp (mul_nonneg hC ht₀.le))),
    heq,hglobal t ⟨ht₀.le,le_rfl⟩,?_⟩
  intro v hv
  have hd := hv.sub (((((hasDerivAt_id' t).const_mul C).exp).const_mul q).mul_const (B z))
  have hdt := left_derivative ht₀ hd (by
    intro s hs
    simp only [Pi.sub_apply,heq,sub_self]
    exact sub_nonpos.mpr (hglobal s hs z))
  rw [heq]
  linarith only [hdt]

#print axioms touching

end NonLocalLib.Application.E7Fifth
