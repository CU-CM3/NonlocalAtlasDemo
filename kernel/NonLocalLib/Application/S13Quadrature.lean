module

public import NonLocalLib.Application.S13Error
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S13 · A spatial consistency estimate for complete multilinear cells

The radial kernel may be singular. The bounds integrate against its
second moment, not its total mass. Displacements are allowed to include
the origin with coefficient zero, so the stencil can include the hat
there when reproducing affine functions.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.S13Quadrature
open NonLocalLib.Kernel.FiniteDiffusion S13 S13Grid S13Error Real Set MeasureTheory

abbrev Pt (d : ℕ) := Fin d → ℝ
variable {d : ℕ} {σ : Type*} [Fintype σ]

/-- A complete cell. Affine precision is only used on the displacement
coordinates. Reproducing the one-norm accounts for orthant boundaries. -/
structure Cell (s : Pt d) (y : σ → Pt d) (a : σ → ℝ) (D : ℝ) : Prop where
  nonneg : ∀ k, 0 ≤ a k
  unity : ∑ k, a k = 1
  center : ∑ k, a k • (y k - s) = 0
  length : ∑ k, a k * oneNorm (y k) = oneNorm s
  close : ∀ k, a k ≠ 0 → sqNorm (y k - s) ≤ D

def Smooth (f : Pt d → ℝ) (s : Pt d) (y : σ → Pt d) (a : σ → ℝ) (B : ℝ) : Prop :=
  ∃ L : Pt d →ₗ[ℝ] ℝ, ∀ k, a k ≠ 0 →
    ∃ g g' : ℝ → ℝ, g 0 = L (y k - s) ∧
      ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt (fun r => f (s + r • (y k - s))) (g t) t ∧
        HasDerivAt g (g' t) t ∧
        |g' t| ≤ B * sqNorm (y k - s) * (oneNorm (y k) + oneNorm s)

theorem tangent {w g g' : ℝ → ℝ} {C : ℝ} (hc : 0 ≤ C)
    (H : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt w (g t) t ∧ HasDerivAt g (g' t) t ∧
      |g' t| ≤ C) :
    |w 1 - w 0 - g 0| ≤ C := by
  have der (t) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun r => w r - r * g 0) (g t - g 0) t := by
    simpa only [one_mul] using (H t ht).1.fun_sub ((hasDerivAt_id' t).mul_const (g 0))
  have bd (t) (ht : t ∈ Icc (0:ℝ) 1) : |g t - g 0| ≤ C := by
    simpa only [mul_one] using increase (fun r hr => (H r hr).2.1) (fun r hr => (H r hr).2.2) hc ht
  have b := increase der bd hc (right_mem_Icc.mpr zero_le_one)
  rw [sub_right_comm]
  simpa only [one_mul,zero_mul,sub_zero,mul_one] using b

variable {s : Pt d} {y : σ → Pt d} {a : σ → ℝ} {D B : ℝ} {f : Pt d → ℝ}

theorem one_nonneg (s : Pt d) : 0 ≤ oneNorm s := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
theorem sq_nonneg' (s : Pt d) : 0 ≤ sqNorm s := Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem Cell.error (cell : Cell s y a D) (hb : 0 ≤ B) (S : Smooth f s y a B) :
    |∑ k, a k * f (y k) - f s| ≤ (2*B*D) * oneNorm s := by
  obtain ⟨L,hL⟩ := S
  have affine : ∑ k, a k * L (y k - s) = 0 := by
    simpa only [map_sum,map_smul,smul_eq_mul,map_zero] using congrArg L cell.center
  have eq : ∑ k, a k * f (y k) - f s = ∑ k, a k * (f (y k) - f s - L (y k - s)) := by
    simp only [mul_sub,Finset.sum_sub_distrib,affine,sub_zero,← Finset.sum_mul,cell.unity,one_mul]
  rw [eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ k, a k * (B * D * (oneNorm (y k) + oneNorm s)) := by
      refine Finset.sum_le_sum fun k _ => ?_
      by_cases zero : a k = 0
      · simp [zero]
      obtain ⟨g,g',h0,h⟩ := hL k zero
      have nh := add_nonneg (one_nonneg (y k)) (one_nonneg s)
      have aux := tangent (mul_nonneg (mul_nonneg hb (sq_nonneg' (y k - s))) nh) h
      simp only [one_smul,zero_smul,add_zero,add_sub_cancel,h0] at aux
      rw [abs_mul,abs_of_nonneg (cell.nonneg k)]
      exact mul_le_mul_of_nonneg_left
        (aux.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (cell.close k zero) hb) nh))
        (cell.nonneg k)
    _ = _ := by
      simp only [mul_left_comm (a _) (B*D),← Finset.mul_sum]
      simp only [mul_add,Finset.sum_add_distrib,cell.length,← Finset.sum_mul,cell.unity]
      ring

#print axioms Cell.error

def ball (δ : ℝ) : Set (Pt d) := {s | Real.sqrt (sqNorm s) < δ}
def density (ρ : ℝ → ℝ) (s : Pt d) := ρ (Real.sqrt (sqNorm s))
def weight (ρ : ℝ → ℝ) (s : Pt d) := (sqNorm s / oneNorm s) * density ρ s
def mf (h : ℝ) (y : σ → Pt d) (s : Pt d) (k : σ) := hat (fun _ => h) (y k) s
def diff (F : Pt d → ℝ) (p s : Pt d) := pair F p s 1
def rem (F : Pt d → ℝ) (p : Pt d) (H : Fin d → Fin d → ℝ) (s : Pt d) :=
  (diff F p s - quad H s) * (oneNorm s / sqNorm s)

variable {ρ : ℝ → ℝ} {δ h ε : ℝ}

theorem ball_meas (δ : ℝ) : MeasurableSet (ball (d := d) δ) := by
  have cont : Continuous (fun s : Pt d => sqNorm s) := by
    unfold sqNorm
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2
  exact measurableSet_lt (Real.continuous_sqrt.comp cont).measurable measurable_const

theorem one_eq (s : Pt d) (h : oneNorm s = 0) : s = 0 := by
  funext i
  have l : |s i| ≤ oneNorm s :=
    Finset.single_le_sum (f := fun k => |s k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  exact abs_nonpos_iff.mp (l.trans h.le)

theorem sq_eq (s : Pt d) (h : sqNorm s = 0) : s = 0 := by
  funext i
  have l : (s i)^2 ≤ sqNorm s :=
    Finset.single_le_sum (f := fun k => (s k)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp (le_antisymm (l.trans h.le) (sq_nonneg _))

theorem cancel_length (s : Pt d) :
    oneNorm s * weight ρ s = sqNorm s * density ρ s := by
  by_cases z : oneNorm s = 0
  · rw [one_eq s z]
    simp [oneNorm,sqNorm]
  unfold weight
  field_simp

theorem rem_mul (F : Pt d → ℝ) (p s : Pt d) (H : Fin d → Fin d → ℝ) :
    rem F p H s * weight ρ s = diff F p s * density ρ s - quad H s * density ρ s := by
  by_cases h0 : s = 0
  · subst s
    have z : diff F p 0 = 0 := by simp [diff, pair]; ring
    simp [rem,z,quad]
  have h₁ : oneNorm s ≠ 0 := fun he => h0 (one_eq s he)
  have h₂ : sqNorm s ≠ 0 := fun he => h0 (sq_eq s he)
  unfold rem weight
  field_simp

def interp (h : ℝ) (y : σ → Pt d) (f : Pt d → ℝ) (s : Pt d) :=
  ∑ k, mf h y s k * f (y k)

def Terms (h δ : ℝ) (ρ : ℝ → ℝ) (y : σ → Pt d) (f : Pt d → ℝ) : Prop :=
  ∀ k, IntegrableOn (fun s => mf h y s k * f (y k) * weight ρ s) (ball δ)

theorem Terms.finite (a : Terms h δ ρ y f) :
    IntegrableOn (fun s => interp h y f s * weight ρ s) (ball δ) := by
  simp only [interp, Finset.sum_mul]
  exact integrable_finsetSum _ (fun k _ => a k)

theorem sum_integral (F : Pt d → ℝ) (p : Pt d) (H : Fin d → Fin d → ℝ)
    (a : Terms h δ ρ y (rem F p H)) :
    ∑ k, coef ε δ h ρ y k * (diff F p (y k) - quad H (y k)) =
    ε^2 / 2 * ∫ s in ball δ, interp h y (rem F p H) s * weight ρ s := by
  simp only [interp, Finset.sum_mul]
  rw [integral_finsetSum _ (fun k _ => a k), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have eq : (fun s => mf h y s k * rem F p H (y k) * weight ρ s) =
       (fun s => rem F p H (y k) * (hat (fun _ => h) (y k) s * (sqNorm s / oneNorm s) *
         ρ (Real.sqrt (sqNorm s)))) := by
    funext s
    unfold mf weight density
    ring
  rw [eq,integral_const_mul]
  unfold coef coefficient ball rem
  ring

structure Mesh (y : σ → Pt d) (ε δ h K : ℝ) (ρ : ℝ → ℝ) : Prop where
  nonneg : ∀ r, 0 ≤ r → 0 ≤ ρ r
  complete : ∀ s ∈ ball δ, Cell s y (mf h y s) (K*h^2)
  integrable : IntegrableOn (fun s : Pt d => sqNorm s * density ρ s) (ball δ)
  mass : (∫ s : Pt d in ball δ, sqNorm s * density ρ s) = 2*d
  quadratic : ∀ H : Fin d → Fin d → ℝ,
    IntegrableOn (fun s => quad H s * density ρ s) (ball δ) ∧
    (∫ s in ball δ, quad H s * density ρ s) = 2 * ∑ j, H j j
  moment : Moment (coef ε δ h ρ y) y ε

variable {K : ℝ}

theorem integral_error (m : Mesh y ε δ h K ρ) (hb : 0 ≤ B)
    (I : IntegrableOn (fun s => f s * weight ρ s) (ball δ))
    (J : Terms h δ ρ y f) (S : ∀ s ∈ ball δ, Smooth f s y (mf h y s) B) :
    |(∫ s in ball δ, interp h y f s * weight ρ s) - ∫ s in ball δ, f s * weight ρ s|
      ≤ (2*B*(K*h^2))*(2*d) := by
  rw [← integral_sub J.finite I, ← m.mass, ← integral_const_mul]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono_ae (J.finite.sub I).abs (m.integrable.const_mul _)
  apply ae_restrict_of_forall_mem (ball_meas _)
  intro s hs
  have hw : 0 ≤ weight ρ s := mul_nonneg (div_nonneg (sq_nonneg' _) (one_nonneg _))
    (m.nonneg _ (Real.sqrt_nonneg _))
  change |interp h y f s * weight ρ s - f s * weight ρ s| ≤
    2*B*(K*h^2)*(sqNorm s * density ρ s)
  rw [← sub_mul, abs_mul, abs_of_nonneg hw, ← cancel_length, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((m.complete s hs).error hb (S s hs)) hw

#print axioms integral_error

def nonlocalTerm (ε δ : ℝ) (ρ : ℝ → ℝ) (F : Pt d → ℝ) (p : Pt d) :=
  ε^2/2 * ∫ s in ball δ, diff F p s * density ρ s

theorem consistency (m : Mesh y ε δ h K ρ) (hb : 0 ≤ B)
    (F : Pt d → ℝ) (p : Pt d) (H : Fin d → Fin d → ℝ)
    (I : IntegrableOn (fun s => diff F p s * density ρ s) (ball δ))
    (J : Terms h δ ρ y (rem F p H))
    (S : ∀ s ∈ ball δ, Smooth (rem F p H) s y (mf h y s) B) :
    |nonlocalTerm ε δ ρ F p - ∑ k, coef ε δ h ρ y k * diff F p (y k)| ≤
      (2*ε^2*B*K*d)*h^2 := by
  have J₁ := (m.quadratic H).1
  have ide : (fun s => rem F p H s * weight ρ s) =
      (fun s => diff F p s * density ρ s - quad H s * density ρ s) :=
    funext fun s => rem_mul F p s H
  have ii : IntegrableOn (fun s => rem F p H s * weight ρ s) (ball δ) := by
    rw [ide]
    exact I.sub J₁
  have delta := sum_integral (ε := ε) F p H J
  simp only [mul_sub, Finset.sum_sub_distrib, m.moment.exactQuad H] at delta
  have eq : (∫ s in ball δ, rem F p H s * weight ρ s) =
      (∫ s in ball δ, diff F p s * density ρ s) - 2 * ∑ j, H j j := by
    rw [ide, integral_sub I J₁,(m.quadratic H).2]
  have goal_eq : (∑ k, coef ε δ h ρ y k * diff F p (y k)) - nonlocalTerm ε δ ρ F p =
      ε^2/2 * ((∫ s in ball δ, interp h y (rem F p H) s * weight ρ s) -
        ∫ s in ball δ, rem F p H s * weight ρ s) := by
    rw [eq,nonlocalTerm]
    linarith only [delta]
  rw [abs_sub_comm, goal_eq, abs_mul,abs_of_nonneg (show 0 ≤ ε^2/2 by positivity)]
  exact (mul_le_mul_of_nonneg_left (integral_error m hb ii J S) (by positivity :
    0 ≤ ε^2/2)).trans_eq (by ring)

#print axioms consistency

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ τ A : ℝ}
  {high : Bool} {X U : ℕ → ι → ℝ} {N : ℕ}

-- claim: S13-result-2@2
/-- Theorems 4.1–4.2 for a complete stencil with explicit moment and
directional regularity conditions. No bound on a spatial defect or a
time interpolation error is taken as a premise. -/
theorem fixed_horizon (move : σ → Equiv.Perm ι) (p : ι → Pt d)
    (m : Mesh y ε δ h K ρ) (hk : 2 ≤ κ) (ht : 0 < τ) (small : high = true → τ ≤ 1)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hk' : 0 ≤ K)
    (init : ∀ i, |U 0 i| ≤ 1) (start : X 0 = U 0)
    (step : ∀ n, X (n+1) =
      if high then etdTwo (grid move ε δ ρ (fun _ => h) y) κ τ (X n)
      else etdOne (grid move ε δ ρ (fun _ => h) y) κ τ (X n))
    (sol : ∀ n < N, ∃ F : ℝ → Pt d → ℝ,
      Trace high κ τ A (fun i t => F t (p i))
        (fun i t => nonlocalTerm ε δ ρ (F t) (p i)) ∧
      (∀ i, F 0 (p i) = U n i) ∧ (∀ i, F τ (p i) = U (n+1) i) ∧
      ∀ i t, t ∈ Ioc 0 τ →
        (∀ k, F t (p i + y k) = F t (p (move k i)) ∧
          F t (p i - y k) = F t (p ((move k).symm i))) ∧
        IntegrableOn (fun s => diff (F t) (p i) s * density ρ s) (ball δ) ∧
        ∃ H, Terms h δ ρ y (rem (F t) (p i) H) ∧
          ∀ s ∈ ball δ, Smooth (rem (F t) (p i) H) s y (mf h y s) B) :
    let C := 2*ε^2*B*K*d + 2*A
    ∀ i, |X N i - U N i| ≤ exp (N*τ) *
      (if high then (κ+2)*C*(h^2+τ^2) else C*(h^2+τ)) := by
  have hc (k) : 0 ≤ coef ε δ h ρ y k := nonneg ε δ ρ m.nonneg _ _
  refine S13Error.error (weights_nonneg move hc) hk ht small ha (B := 2*ε^2*B*K*d)
    (by positivity) (R := h^2) (by positivity) init start step ?_
  intro n hn
  obtain ⟨F,tr,h₀,h₁,sl⟩ := sol n hn
  refine ⟨_,_,tr,h₀,h₁,?_⟩
  intro i t ht'
  obtain ⟨shifts,I,H,J,S⟩ := sl i t ht'
  have e : ∀ k, diff (F t) (p i) (y k) =
      F t (p (move k i)) + F t (p ((move k).symm i)) - 2*F t (p i) := by
    intro k
    simp only [diff,pair,one_smul,(shifts k).1,(shifts k).2]
  rw [stencil]
  simpa only [e] using consistency m hb (F t) (p i) H I J S

#print axioms fixed_horizon

end NonLocalLib.Application.S13Quadrature
