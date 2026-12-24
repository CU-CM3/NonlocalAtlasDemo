module

public import NonLocalLib.Application.P19SpatialLimit
public import NonLocalLib.Application.P19Compact
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal

namespace NonLocalLib.Application.P19.Steps

open NonLocalLib.Kernel.Trajectory
open NonLocalLib.Application.P19Recovery (bounded bounded_closed)

/-!
# P19 · Recovering the initial velocity

Subtract the initial momentum pairing from total energy. The derivative
of the modified energy involves the force only against the initial
velocity. A common lower bound near the initial displacement now gives
a modulus at time zero. No uniform acceleration estimate is needed.
-/

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ρ T M F N : ℝ} {b u v a g : ℝ → H} {P : H → ℝ}

def shifted (ρ : ℝ) (P : H → ℝ) (u v : ℝ → H) (w : H) (t : ℝ) :=
  total ρ P u v t - ρ * ⟪v t,w⟫

theorem shifted_derivative (m : Motion ρ T b P u v a g) (w : H)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (shifted ρ P u v w)
      (⟪b t,v t⟫ - ⟪b t,w⟫ + ⟪g t,w⟫) (Icc 0 T) t := by
  have d : HasDerivWithinAt (fun s => ⟪v s,w⟫) ⟪a t,w⟫ (Icc 0 T) t := by
    simpa using (m.acceleration t ht).inner ℝ
      (hasDerivWithinAt_const t (Icc 0 T) w)
  have e : ⟪b t,v t⟫ - ⟪b t,w⟫ + ⟪g t,w⟫ = ⟪b t,v t⟫ - ρ * ⟪a t,w⟫ := by
    rw [← m.equation t ht,inner_add_left,inner_add_left,real_inner_smul_left,
      real_inner_smul_left]
    ring
  rw [e]
  exact (m.power ht).sub (d.const_mul _)

theorem shifted_estimate (m : Motion ρ T b P u v a g)
    (hρ : 0 < ρ) (hb : ∀ t ∈ Icc 0 T, ‖b t‖ ≤ N)
    (he : ∀ t ∈ Icc 0 T, total ρ P u v t ≤ M)
    (d₀ : H) (hf : ∀ t ∈ Icc 0 T, |⟪g t,d₀⟫| ≤ F)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    P (u t) + ρ / 2 * ‖v t - d₀‖^2 ≤
      P (u 0) + ρ / 2 * ‖v 0 - d₀‖^2 + (N * Real.sqrt (2*M/ρ) + N * ‖d₀‖ + F) * t := by
  let D := fun s => ⟪b s,v s⟫ - ⟪b s,d₀⟫ + ⟪g s,d₀⟫
  have bound (s : ℝ) (hs : s ∈ Icc 0 T) :
      ‖D s‖ ≤ N * Real.sqrt (2*M/ρ) + N * ‖d₀‖ + F := by
    have vel : ‖v s‖ ≤ Real.sqrt (2*M/ρ) := by
      apply Real.le_sqrt_of_sq_le
      rw [le_div_iff₀ hρ]
      have e := he s hs
      unfold total at e
      linarith only [e,m.nonneg s hs]
    rw [Real.norm_eq_abs]
    refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_))
      (hf s hs))
    · exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul (hb s hs) vel (norm_nonneg _) ((norm_nonneg _).trans (hb s hs)))
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hb s hs) (norm_nonneg _))
  have d (s : ℝ) (hs : s ∈ Icc 0 T) :
      HasDerivWithinAt (shifted ρ P u v d₀) (D s) (Icc 0 T) s :=
    shifted_derivative m _ hs
  have e := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le d bound
    (left_mem_Icc.mpr (ht.1.trans ht.2)) ht
  rw [sub_zero,Real.norm_of_nonneg ht.1,Real.norm_eq_abs] at e
  have q := (le_abs_self _).trans e
  unfold shifted total at q
  rw [norm_sub_sq_real,norm_sub_sq_real]
  linarith only [q]

/-- Uniform lower semicontinuity at the initial displacement for the
microscopic energies. For well-prepared data this follows from the
sequential lower theorem and continuity at each fixed horizon. -/
def Prepared (W : ℕ → H → ℝ) (z : H) :=
  ∀ η : ℝ, 0 < η → ∃ r : ℝ, 0 < r ∧
    ∀ n y, ‖y-z‖ ≤ r → W n z - η ≤ W n y

variable {W : ℕ → H → ℝ} {x w y q : ℕ → ℝ → H} {x₀ w₀ : H}

theorem initial_modulus (hρ : 0 < ρ) (hT : 0 ≤ T) (hb : ContinuousOn b (Icc 0 T))
    (m : ∀ n, Motion ρ T b (W n) (x n) (w n) (y n) (q n))
    (hx : ∀ n, x n 0 = x₀) (hw : ∀ n, w n 0 = w₀)
    (he : ∀ n, ∀ t ∈ Icc 0 T, total ρ (W n) (x n) (w n) t ≤ M)
    (hf : ∀ ε : ℝ, 0 < ε → ∃ d : H, ‖w₀-d‖ ≤ ε ∧
      ∃ F : ℝ, ∀ n, ∀ t ∈ Icc 0 T, |⟪q n t,d⟫| ≤ F) (reg : Prepared W x₀) :
    ∀ c : ℝ, 0 < c → ∃ δ : ℝ, 0 < δ ∧
      ∀ n s, s ∈ Icc 0 T → s < δ → ‖w n s - w₀‖ ≤ c := by
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hb
  obtain ⟨L,hL,lip⟩ := uniform_time hρ m he
  intro c hc
  obtain ⟨d,dist,F,hf'⟩ := hf (c/4) (by positivity)
  let C := B * Real.sqrt (2*M/ρ) + B * ‖d‖ + F
  let η := ρ / 32 * c^2
  have hp : 0 < η := by unfold η; positivity
  obtain ⟨r,rp,hr⟩ := reg η hp
  refine ⟨min (r/L) (η/(|C|+1)),lt_min (by positivity) (by positivity),?_⟩
  intro n t ht hδ
  have i := lip n 0 (left_mem_Icc.mpr hT) t ht
  rw [hx,sub_zero,abs_of_nonneg ht.1] at i
  have j : L*t ≤ r := by
    rw [mul_comm]
    exact ((lt_div_iff₀ hL).mp (lt_min_iff.mp hδ).1).le
  have low := hr n (x n t) (i.trans j)
  have up := shifted_estimate (m n) hρ hB (he n) d (hf' n) ht
  rw [hx,hw] at up
  have ct : C*t ≤ η := by
    rw [mul_comm]
    refine (mul_le_mul_of_nonneg_left ((le_abs_self C).trans
      (le_add_of_nonneg_right zero_le_one)) ht.1).trans ?_
    exact ((lt_div_iff₀ (by positivity : 0 < |C|+1)).mp (lt_min_iff.mp hδ).2).le
  have small := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) dist 2) hρ.le
  have close : ‖w n t-d‖ ≤ c/2 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    apply le_of_mul_le_mul_left _ hρ
    unfold C η at ct
    unfold η at low hp
    linarith only [low,up,ct,small,hp]
  have h := norm_sub_le (w n t-d) (w₀-d)
  rw [sub_sub_sub_cancel_right] at h
  linarith only [close,h,dist,hc]

#print axioms shifted_estimate
#print axioms initial_modulus

end NonLocalLib.Application.P19.Steps
end
