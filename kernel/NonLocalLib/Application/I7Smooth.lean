module

public import NonLocalLib.Application.I7Averages
public import NonLocalLib.Kernel.CellBox
public import NonLocalLib.Kernel.ProjectedControl
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section

open Set MeasureTheory NonLocalLib.Kernel.Optimality
open scoped RealInnerProductSpace InnerProductSpace

namespace NonLocalLib.Application.I7.Approximation

/-!
# I7 · A corrected quasi-uniform rate

Use approximation by trial functions, with the state corresponding to
the total right-hand side. The dual interpolation gain is derived by
orthogonality. A diagonal cell estimate for a fractional seminorm supplies
the control projection error, including at s = 1/2.
-/

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace E] [CompleteSpace H]
    (J : E →L[ℝ] H) (F : E) (y : H)
    (V : Submodule ℝ E) [V.HasOrthogonalProjection]
    {W : Submodule ℝ H} [W.HasOrthogonalProjection] {α : ℝ}

def Trial (u : E) (r : ℝ) := ∃ v ∈ V, ‖u-v‖ ≤ r

omit [CompleteSpace E] in
theorem Trial.bound {u : E} {r : ℝ} (h : Trial V u r) : defect V u ≤ r := by
  obtain ⟨v,hv,b⟩ := h
  exact (best V u hv).trans b

theorem dualTrial {D : ℝ} (hd : 0 ≤ D)
    (h : ∀ x, Trial V (J.adjoint x) (D*‖x‖)) : dualScale J V ≤ D := by
  apply ContinuousLinearMap.opNorm_le_bound _ hd
  intro x
  exact Trial.bound V (h x)

def factor (α L Q R : ℝ) :=
  costFactor α (L^2) * max (max (Q / α) (2*Q)) R

theorem fromBounds {C : Set H} (cl : IsClosed C) (cv : Convex ℝ C)
    (preserve : ∀ z ∈ C, W.starProjection z ∈ C)
    (ha : 0 < α) {z w : H}
    (hz : z ∈ C) (hw : w ∈ C ∩ (W : Set H))
    (exactOpt : IsMinOn (exactCost J F y α) C z)
    (discOpt : IsMinOn (tracking J F y V α) (C ∩ (W : Set H)) w)
    {Q R h : ℝ} (hh : 0 ≤ h)
    (hc : defect W (J (adjointState J F y z)) ≤ Q*h)
    (hs : bestScale J F y V z ≤ R*h) :
    errors J F V z w (factor α ‖J‖ Q R*h) := by
  have h₁ : cellScale J F y α z W ≤ max (Q / α) (2*Q) * h := by
    rw [cellScale,max_mul_of_nonneg _ _ hh]
    exact max_le_max ((div_le_div_of_nonneg_right hc ha.le).trans_eq (by ring))
      ((mul_le_mul_of_nonneg_left hc zero_le_two).trans_eq (by ring))
  have e := estimate J F y V cl cv preserve ha hz hw exactOpt discOpt
  have b := e.1.trans (mul_le_mul_of_nonneg_left (max_le_max h₁ hs)
    (show 0 ≤ costFactor α (‖J‖^2) from Real.sqrt_nonneg _))
  rw [← max_mul_of_nonneg _ _ hh,← mul_assoc] at b
  exact ⟨b,(stateControl J F V).trans
    (add_le_add (mul_le_mul_of_nonneg_left b (norm_nonneg _)) le_rfl)⟩

def rateExp (s δ : ℝ) := min (s + 1/2) 1 - δ

theorem smoothBest {h δ s C D : ℝ} {z : H} (hh : 0 < h) (small : h ≤ 1)
    (hd : 0 < δ) (hc : 0 ≤ C) (hp : 0 ≤ D)
    (primal : Trial V (state J F z) (C*h^(1/2-δ/2)))
    (adj : Trial V (adjointState J F y z) (C*h^(1/2-δ/2)))
    (dual : ∀ x, Trial V (J.adjoint x) (D*h^(min s (1/2-δ/2))*‖x‖)) :
    bestScale J F y V z ≤ D*C*h^(rateExp s δ) := by
  have e : rateExp s δ ≤ min s (1/2-δ/2) + (1/2-δ/2) := by
    unfold rateExp
    rcases le_total s (1/2-δ/2) with a|a
    · rw [min_eq_left a]
      linarith only [hd,min_le_left (s+1/2) (1:ℝ)]
    rw [min_eq_right a]
    linarith only [min_le_right (s+1/2) (1:ℝ)]
  have b := dualTrial J V (by positivity) dual
  rw [bestScale]
  refine (mul_le_mul b (max_le (Trial.bound V primal) (Trial.bound V adj))
    ((norm_nonneg _).trans (le_max_left _ _)) (by positivity)).trans ?_
  rw [mul_mul_mul_comm,← Real.rpow_add hh]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hh small e)
    (mul_nonneg hp hc)

section Cells

variable {X ι : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {A : ι → Set X} [Countable ι]
    {a b : ℝ} {W : Submodule ℝ (Lp ℝ 2 μ)} [W.HasOrthogonalProjection]

def seminormDensity (p : Lp ℝ 2 μ) (n : ℕ) (γ : ℝ) (z : X × X) :=
  (p z.1 - p z.2)^2 / dist z.1 z.2^(n + 2*γ : ℝ)

theorem cellFractional (cells : Cells μ A W) (p : Lp ℝ 2 μ) {n : ℕ}
    {h M γ : ℝ} (hh : 0 < h) (hg : 0 ≤ γ) (hm : 0 ≤ M)
    (diam : ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, dist x y ≤ h)
    (lower : ∀ i, h^n ≤ μ.real (A i) * M^2)
    (energy : Integrable (seminormDensity p n γ) (μ.prod μ)) :
    defect W p ≤ M * Real.sqrt (∫ z, seminormDensity p n γ z ∂μ.prod μ) * h^γ := by
  have hp (z : X × X) : 0 ≤ seminormDensity p n γ z :=
    div_nonneg (sq_nonneg _) (Real.rpow_nonneg dist_nonneg _)
  rw [mul_right_comm]
  refine pairEnergy cells p _ energy hp (by positivity) ?_
  intro i x hx y hy
  by_cases e : x=y
  · subst y
    rw [sub_self,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (by positivity) (hp _)
  have j : dist x y^(n + 2*γ : ℝ) ≤ μ.real (A i) * (M*h^γ)^2 := by
    refine (Real.rpow_le_rpow dist_nonneg (diam i x hx y hy) (by positivity)).trans ?_
    rw [Real.rpow_add hh,Real.rpow_natCast,mul_comm (2:ℝ) γ,Real.rpow_mul hh.le,
      Real.rpow_two,mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (lower i) (sq_nonneg _)
  have z := Real.rpow_pos_of_pos (dist_pos.mpr e) (n+2*γ:ℝ)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right j (hp (x,y)))
  simp only [seminormDensity,mul_div_cancel₀ _ z.ne',le_refl]

-- claim: I7-result-4@2
/-- Theorem 11, (50)–(51), with explicit trial interpolation conditions
for the full right-hand sides in both equations. The power of h is
s+1/2−δ for s≤1/2 and 1−δ for larger s. The adjoint smoothness needed
for the control cells is a single double-integral bound. -/
theorem smooth (I : E →L[ℝ] Lp ℝ 2 μ) (target : Lp ℝ 2 μ) (cells : Cells μ A W)
    {n : ℕ} {h s δ C D M : ℝ} {z w : Lp ℝ 2 μ}
    (ha : 0 < α) (hh : 0 < h) (small : h ≤ 1)
    (hd : 0 < δ) (hg : 0 ≤ rateExp s δ)
    (hc : 0 ≤ C) (hp : 0 ≤ D) (hm : 0 ≤ M)
    (hz : z ∈ box μ a b) (hw : w ∈ box μ a b ∩ (W : Set (Lp ℝ 2 μ)))
    (exactOpt : IsMinOn (exactCost I F target α) (box μ a b) z)
    (discOpt : IsMinOn (tracking I F target V α) (box μ a b ∩ (W : Set (Lp ℝ 2 μ))) w)
    (diam : ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, dist x y ≤ h)
    (lower : ∀ i, h^n ≤ μ.real (A i) * M^2)
    (energy : Integrable (seminormDensity (I (adjointState I F target z)) n
      (rateExp s δ)) (μ.prod μ))
    (primal : Trial V (state I F z) (C*h^(1/2-δ/2)))
    (adj : Trial V (adjointState I F target z) (C*h^(1/2-δ/2)))
    (dual : ∀ x, Trial V (I.adjoint x) (D*h^(min s (1/2-δ/2))*‖x‖)) :
    ‖w-z‖ ≤ factor α ‖I‖
      (M*Real.sqrt (∫ q, seminormDensity (I (adjointState I F target z)) n
        (rateExp s δ) q ∂μ.prod μ)) (D*C) * h^(rateExp s δ) :=
  (fromBounds I F target V (box_closed _ _ _) (box_convex _ _ _)
    (fun _ h => cells.project h) ha hz hw exactOpt discOpt (Real.rpow_nonneg hh.le _)
    (cellFractional cells _ hh hg hm diam lower energy)
    (smoothBest I F target V hh small hd hc hp primal adj dual)).1

#print axioms smooth

end Cells

end NonLocalLib.Application.I7.Approximation
end
