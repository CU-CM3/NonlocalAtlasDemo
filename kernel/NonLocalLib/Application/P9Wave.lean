module

public import NonLocalLib.Application.P9
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section
open Set MeasureTheory Filter Topology NonLocalLib.Kernel.SecondOrder
open scoped ENNReal RealInnerProductSpace

namespace NonLocalLib.Application.P9.Linear

/-!
# P9 · The hyperbolic-cosine bound for unit density

Norm comparison for the Volterra system uses the sharp two component
majorant. Taking a maximum over the two C¹ components gives (2.13),
including the case of a zero bond operator and merely integrable load.
-/

section Comparison

variable {L T a b t : ℝ}

private theorem interval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContinuousOn f (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    IntervalIntegrable f volume 0 t := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le ht.1]
  exact hf.mono (Icc_subset_Icc_right ht.2)

private theorem vanishes {f : ℝ → ℝ} (c : ContinuousOn f (Icc 0 T))
    (h : ∀ t ∈ Icc 0 T, f t ≤ L * primitive f t) (hl : 0 ≤ L) (ht : t ∈ Icc 0 T) :
    f t ≤ 0 := by
  let W (t : ℝ) := Real.exp (-(L * t))
  let d (t : ℝ) := f t * W t + primitive f t * (W t * (-L))
  have der (t : ℝ) (ht : t ∈ Icc 0 T) :
      HasDerivWithinAt (fun s => primitive f s * W s) (d t) (Icc 0 T) t := by
    have hW : HasDerivAt W (W t * (-L)) t := by
      simpa only [W, mul_one, Pi.neg_apply] using ((hasDerivAt_id' t).const_mul L).neg.exp
    exact (primitive_deriv c ht).mul hW.hasDerivWithinAt
  have mono : AntitoneOn (fun s => primitive f s * W s) (Icc 0 T) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := d) (convex_Icc _ _)
      (fun x hx => (der x hx).continuousWithinAt)
    · exact fun x hx => (der x (interior_subset hx)).mono interior_subset
    · intro x hx
      unfold d
      have hp : 0 ≤ W x := (Real.exp_pos _).le
      linarith only [mul_le_mul_of_nonneg_right (h x (interior_subset hx)) hp]
  have bound := mono (left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  simp only [primitive_zero, zero_mul] at bound
  have h0 := nonpos_of_mul_nonpos_left bound (show 0 < W t from Real.exp_pos _)
  exact (h t ht).trans (mul_nonpos_of_nonneg_of_nonpos hl h0)

private theorem ftc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {x v : ℝ → E} (hx : ∀ t ∈ Icc 0 T, HasDerivWithinAt x (v t) (Icc 0 T) t)
    (hv : ContinuousOn v (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    primitive v t = x t - x 0 := by
  have h : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (fun s hs => (hx s (h hs)).continuousWithinAt.mono h) _ (interval hv ht)
  intro s hs
  exact (hx s (h (Ioo_subset_Icc_self hs))).hasDerivAt
    (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))

private theorem compare {x y X Y : ℝ → ℝ} (hl : 0 ≤ L)
    (cx : ContinuousOn x (Icc 0 T)) (cy : ContinuousOn y (Icc 0 T))
    (cX : ContinuousOn X (Icc 0 T)) (cY : ContinuousOn Y (Icc 0 T))
    (hs : ∀ t ∈ Icc 0 T, x t ≤ a + primitive y t ∧ y t ≤ b + L * primitive x t)
    (he : ∀ t ∈ Icc 0 T, X t = a + primitive Y t ∧ Y t = b + L * primitive X t)
    (ht : t ∈ Icc 0 T) : x t ≤ X t ∧ y t ≤ Y t := by
  let f (t : ℝ) := max 0 (max (x t - X t) (y t - Y t))
  have c : ContinuousOn f (Icc 0 T) :=
    continuousOn_const.sup ((cx.sub cX).sup (cy.sub cY))
  have dx (t : ℝ) : x t - X t ≤ f t := le_max_of_le_right (le_max_left _ _)
  have dy (t : ℝ) : y t - Y t ≤ f t := le_max_of_le_right (le_max_right _ _)
  have g (t : ℝ) (ht : t ∈ Icc 0 T) : f t ≤ (1 + L) * primitive f t := by
    have b (u v : ℝ → ℝ) (cu : ContinuousOn u (Icc 0 T)) (cv : ContinuousOn v (Icc 0 T))
        (h : ∀ t, u t - v t ≤ f t) :
        primitive u t - primitive v t ≤ primitive f t := by
      unfold primitive
      rw [← intervalIntegral.integral_sub (interval cu ht) (interval cv ht)]
      exact intervalIntegral.integral_mono_on ht.1 (interval (cu.sub cv) ht)
        (interval c ht) (fun s _ => h s)
    have hn : 0 ≤ primitive f t :=
      intervalIntegral.integral_nonneg ht.1 (fun _ _ => le_max_left _ _)
    have hf := mul_nonneg hl hn
    obtain ⟨h₁,h₂⟩ := hs t ht
    obtain ⟨e₁,e₂⟩ := he t ht
    refine max_le (by positivity) (max_le ?_ ?_)
    · linarith only [h₁,e₁,b y Y cy cY dy,hf]
    · linarith only [h₂,e₂,mul_le_mul_of_nonneg_left (b x X cx cX dx) hl,hn]
  have h := vanishes c g (by positivity) ht
  exact ⟨sub_nonpos.mp ((dx t).trans h), sub_nonpos.mp ((dy t).trans h)⟩

/-- Equation (2.13), using L as the full generator bound. -/
def constant (L T : ℝ) := max (max 1 T) (T * L) * Real.cosh (T * Real.sqrt L)

private theorem comparison {x y : ℝ → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 ≤ L)
    (cx : ContinuousOn x (Icc 0 T)) (cy : ContinuousOn y (Icc 0 T))
    (hs : ∀ t ∈ Icc 0 T, x t ≤ a + primitive y t ∧ y t ≤ b + L * primitive x t)
    (ht : t ∈ Icc 0 T) : max (x t) (y t) ≤ constant L T * (a+b) := by
  let q := Real.sqrt L
  let C (z : ℝ) := Real.cosh (z * q)
  let S := primitive C
  have ct : 0 ≤ T := ht.1.trans ht.2
  have d (z : ℝ) : HasDerivAt (fun r : ℝ => r * q) q z := by
    simpa using (hasDerivAt_id' z).mul_const q
  have cC : Continuous C := continuous_iff_continuousAt.mpr (fun z => (d z).cosh.continuousAt)
  have dS (z : ℝ) (hz : z ∈ Icc 0 T) : HasDerivWithinAt S (C z) (Icc 0 T) z :=
    primitive_deriv cC.continuousOn hz
  have dC (z : ℝ) (hz : z ∈ Icc 0 T) : HasDerivWithinAt C (L * S z) (Icc 0 T) z := by
    have e := ftc (x := fun r => Real.sinh (r * q)) (v := fun r => C r * q)
      (fun r _ => (d r).sinh.hasDerivWithinAt) (cC.mul continuous_const).continuousOn hz
    rw [primitive, intervalIntegral.integral_mul_const, zero_mul, Real.sinh_zero, sub_zero] at e
    have eq : Real.sinh (z * q) * q = L * S z := by
      rw [← e, mul_assoc, ← sq, show q ^ 2 = L from Real.sq_sqrt hl, mul_comm]
      rfl
    rw [← eq]
    exact (d z).cosh.hasDerivWithinAt
  let X (z : ℝ) := C z * a + S z * b
  let Y (z : ℝ) := (L * S z) * a + C z * b
  have dX (z : ℝ) (hz : z ∈ Icc 0 T) : HasDerivWithinAt X (Y z) (Icc 0 T) z :=
    ((dC z hz).mul_const a).add ((dS z hz).mul_const b)
  have dY (z : ℝ) (hz : z ∈ Icc 0 T) : HasDerivWithinAt Y (L * X z) (Icc 0 T) z := by
    have eq : L * X z = L * C z * a + L * S z * b := by unfold X; ring
    rw [eq]
    exact (((dS z hz).const_mul L).mul_const a).add ((dC z hz).mul_const b)
  have cX : ContinuousOn X (Icc 0 T) := fun z hz => (dX z hz).continuousWithinAt
  have cY : ContinuousOn Y (Icc 0 T) := fun z hz => (dY z hz).continuousWithinAt
  have h (z : ℝ) (hz : z ∈ Icc 0 T) :
      X z = a + primitive Y z ∧ Y z = b + L * primitive X z := by
    have i := ftc dX cY hz
    have j := ftc dY (continuousOn_const.mul cX) hz
    have e : X 0 = a := by simp [X, S, C]
    have f : Y 0 = b := by simp [Y, S, C]
    rw [primitive, intervalIntegral.integral_const_mul, f] at j
    rw [e] at i
    unfold primitive at i ⊢
    constructor <;> linarith
  obtain ⟨h₁,h₂⟩ := compare hl cx cy cX cY hs h ht
  have cp (z : ℝ) : 0 ≤ C z := (Real.cosh_pos _).le
  have cm (z : ℝ) (hz : z ∈ Icc 0 T) : C z ≤ C T := by
    have hq := Real.sqrt_nonneg L
    apply Real.cosh_le_cosh.mpr
    rw [abs_of_nonneg (mul_nonneg hz.1 hq), abs_of_nonneg (mul_nonneg ct hq)]
    exact mul_le_mul_of_nonneg_right hz.2 hq
  have sb : S t ≤ T * C T := by
    refine (intervalIntegral.integral_mono_on ht.1 (interval cC.continuousOn ht)
      (intervalIntegrable_const (c := C T)) (fun z hz => cm z ⟨hz.1, hz.2.trans ht.2⟩)).trans ?_
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right ht.2 (cp T)
  have c₀ : C t ≤ constant L T :=
    (cm t ht).trans (le_mul_of_one_le_left (cp T) (le_max_of_le_left (le_max_left _ _)))
  have s₀ : S t ≤ constant L T :=
    sb.trans (mul_le_mul_of_nonneg_right (le_max_of_le_left (le_max_right _ _)) (cp T))
  have k₀ : L * S t ≤ constant L T := by
    refine (mul_le_mul_of_nonneg_left sb hl).trans ?_
    rw [← mul_assoc, mul_comm L T]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (cp T)
  rw [mul_add]
  exact max_le (h₁.trans (add_le_add (mul_le_mul_of_nonneg_right c₀ ha)
    (mul_le_mul_of_nonneg_right s₀ hb))) (h₂.trans (add_le_add
      (mul_le_mul_of_nonneg_right k₀ ha) (mul_le_mul_of_nonneg_right c₀ hb)))

end Comparison

section Solution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The C¹ norm here is the maximum over position and velocity, with
a common upper bound at all times. -/
def Sharp (A : E →L[ℝ] E) (x y : E) (b : ℝ → E) (L T : ℝ) : Prop :=
  ∃ u v : ℝ → E, Mild A b x y T u v ∧ ContinuousOn v (Icc 0 T) ∧
    (∀ z w, Mild A b x y T z w → EqOn z u (Icc 0 T) ∧ EqOn w v (Icc 0 T)) ∧
    (ContinuousOn b (Icc 0 T) → System A 0 b x y T u v ∧
      ContinuousOn (fun t => A (u t) + b t) (Icc 0 T)) ∧
    ∀ t ∈ Icc 0 T, max ‖u t‖ ‖v t‖ ≤ constant L T * (‖x‖ + ‖y‖ + loadSize b T)

theorem sharp {A : E →L[ℝ] E} {L T : ℝ} {b : ℝ → E}
    (hA : ‖A‖ ≤ L) (x y : E) (hT : 0 ≤ T) (hb : IntervalIntegrable b volume 0 T) :
    Sharp A x y b L T := by
  obtain ⟨u,v,h,hc,huniq,hreg,_⟩ := solve_mild A x y hT hb
  have hu := h.continuous_position
  refine ⟨u, v, h, hc, huniq, fun hb' => ⟨hreg hb',
    (A.continuous.comp_continuousOn hu).add hb'⟩, ?_⟩
  intro t ht
  have hl := (norm_nonneg _).trans hA
  have hB := (norm_nonneg _).trans (primitive_bound hb ht)
  rw [add_assoc]
  apply comparison (norm_nonneg x) (add_nonneg (norm_nonneg y) hB) hl hu.norm hc.norm _ ht
  intro r hr
  constructor
  · have eq := ftc h.first hc hr
    rw [h.position] at eq
    have e : u r = x + primitive v r := by rw [eq, add_sub_cancel]
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add le_rfl
      (intervalIntegral.norm_integral_le_integral_norm hr.1))
  · have c := A.continuous.comp_continuousOn hu
    have ha : ‖primitive (fun s => A (u s)) r‖ ≤ L * primitive (fun s => ‖u s‖) r := by
      refine (intervalIntegral.norm_integral_le_integral_norm hr.1).trans ?_
      rw [primitive, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on hr.1 (interval c.norm hr)
        (interval (continuousOn_const.mul hu.norm) hr) (fun s _ =>
          (A.le_opNorm (u s)).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _)))
    rw [h.momentum r hr, integral_split hu hb hr, mul_comm L]
    have h₁ := norm_add_le y (primitive (fun s => A (u s)) r + primitive b r)
    have h₂ := norm_add_le (primitive (fun s => A (u s)) r) (primitive b r)
    linarith only [ha, h₁, h₂, primitive_bound hb hr]

#print axioms sharp

end Solution

end NonLocalLib.Application.P9.Linear

end
