module

public import NonLocalLib.Application.E7FifthBarrier
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E7 · Classical derivatives at a maximum

Caffarelli and Vázquez, arXiv:1001.0410v2 (2010), pp. 10–20.
Use directional derivatives and symmetric difference quotients along
an orthonormal basis. The estimate only needs a quadratic upper bound
at the touching point.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E7Fifth
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a A η d r t K : ℝ} {x y e : E} {u G : E → ℝ}

def Gradient (u : E → ℝ) (x : E) (G : E → ℝ) : Prop :=
  ∀ y : E, HasDerivAt (fun t : ℝ => u (x+t • y)) (G y) 0

theorem contact_of_upper {q : E → ℝ} (hr : 0 < r)
    (hg : Gradient u x G)
    (hq : ∀ y t, q ((t:ℝ) • y) = t*q y) (hn : ∀ y, q (-y) = -q y)
    (hb : ∀ y, |q y| ≤ d*u x*‖y‖)
    (hu : ∀ y, ‖y‖ ≤ r → u (x+y) - u x ≤ q y + d*u x*‖y‖^2) :
    Contact d r u x G := by
  have he : G = q := by
    funext y
    let C := d*u x*‖y‖^2
    have h₁ : Continuous (fun t : ℝ => ‖t • y‖) := by fun_prop
    have h₂ : ∀ᶠ t : ℝ in 𝓝 0, ‖t • y‖ ≤ r :=
      (h₁.continuousAt.eventually (gt_mem_nhds (show ‖(0:ℝ) • y‖ < r by simpa using hr))).mono
        fun _ h => h.le
    let f := fun t : ℝ => (u (x+t • y)-u x)-(t*q y + t^2*C)
    have hx : IsLocalMax f 0 := by
      have hz : f 0 = 0 := by simp [f]
      filter_upwards [h₂] with t ht
      rw [hz]
      apply sub_nonpos.mpr
      have h := hu _ ht
      rw [hq,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at h
      unfold C
      linarith only [h]
    have hd := ((hg y).sub_const (u x)).sub
      (((hasDerivAt_id' (0:ℝ)).mul_const (q y)).add
        (((hasDerivAt_id' (0:ℝ)).pow 2).mul_const C))
    have hz := hx.hasDerivAt_eq_zero hd
    norm_num at hz
    linarith only [hz]
  rw [he]
  refine ⟨hb,hu,?_⟩
  intro y hy
  simpa only [hn,norm_neg,sub_eq_add_neg] using hu (-y) (by simpa using hy)

theorem contact (ha : 0 < a) (hA : 0 < A) (hη : 0 < η)
    (he : ‖e‖ ≤ 1) (hd : 1 ≤ d) (ha' : a ≤ d) (ha'' : a^2 ≤ d)
    (hr : 0 < r) (har : a*r ≤ 1) (hg : Gradient u x G)
    (hK : 0 < K) (hh : u x = K * barrier a A η e x)
    (hu : ∀ z, u z ≤ K * barrier a A η e z) : Contact d r u x G := by
  apply contact_of_upper (q:=fun y => K * first a A η e x y) hr hg
  · intro y t
    rw [first_smul]
    ring
  · intro y
    rw [first_neg,mul_neg]
  · intro y
    rw [abs_mul,abs_of_pos hK,hh]
    linarith only [mul_le_mul_of_nonneg_left (first_bound ha hA hη he hd ha' x y) hK.le]
  intro y hy
  rw [hh]
  linarith only [hu (x+y),mul_le_mul_of_nonneg_left
    (barrier_step ha hA hη he hd ha'' har x hy) hK.le]

variable [FiniteDimensional ℝ E]

def Diagonal (u : E → ℝ) (x : E) (J : Fin (finrank ℝ E) → ℝ) :=
  ∀ i, let y := stdOrthonormalBasis ℝ E i
       Tendsto (fun h : ℝ => (u (x+h • y) + u (x-h • y) - 2*u x) / h^2)
          (𝓝[>] 0) (𝓝 (J i))

theorem trace_bound {J : Fin (finrank ℝ E) → ℝ} (hr : 0 < r)
    (h : Contact d r u x G) (hJ : Diagonal u x J) :
    (∑ i, J i) ≤ 2 * (finrank ℝ E:ℝ) * d * u x := by
  have hb (i : Fin (finrank ℝ E)) : J i ≤ 2*d*u x := by
    let y := stdOrthonormalBasis ℝ E i
    have hy : ‖y‖ = 1 := OrthonormalBasis.norm_eq_one _ _
    refine le_of_tendsto (hJ i) ?_
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)]
      with t ht ht'
    have ht₀ : 0 < t := ht
    have hty : ‖t • y‖ = t := by rw [norm_smul_of_nonneg ht₀.le,hy,mul_one]
    have hs : ‖t • y‖ ≤ r := hty.le.trans (show t < r from ht').le
    have h₁ := h.upper _ hs
    have h₂ := h.lower _ hs
    rw [hty] at h₁ h₂
    apply (div_le_iff₀ (sq_pos_of_pos ht₀)).mpr
    change u (x+t • y) + u (x-t • y) - 2*u x ≤ _
    linarith only [h₁,h₂]
  refine (Finset.sum_le_sum fun i _ => hb i).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

#print axioms contact
#print axioms trace_bound

end NonLocalLib.Application.E7Fifth
