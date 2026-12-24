module

public import NonLocalLib.Kernel.Convergence
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P10 · Force approximation on a sequence of scales

X denotes a displacement space, Y a scalar state space.
The factors G, S₁ and S₂ represent the dilatation Γ and the two
outer maps acting on τΓ. In particular, S₂ includes the first moment
of the truncated kernel. With all spatial factors fixed these formulas
apply equally to their extensions to space-time.
-/

@[expose] public section
noncomputable section
open Filter Topology NonLocalLib.Kernel

namespace NonLocalLib.Application.P10Forces

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem addAt {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A B : U →L[ℝ] V) (x : U) : (A + B) x = A x + B x := rfl

theorem subAt (A B : X →L[ℝ] X) (x : X) : (A - B) x = A x - B x := rfl

def force (B : X →L[ℝ] X) (G : X →L[ℝ] Y) (τ : Y →L[ℝ] Y)
    (S₁ S₂ : Y →L[ℝ] X) : X →L[ℝ] X :=
  B + (S₁ + S₂).comp (τ.comp G)

-- claim: P10-t4-3@1
/-- Theorem 4.3. Assemble the bond force, dilatation and both state
forces, estimating τ from lower weighted-volume and upper material bounds.
The Young estimates on the bond, dilatation and outer factors are inputs,
as is the operator norm bound by the supremum for multiplication by τ.
In particular we control the absolute value of τ without assuming its sign. -/
theorem uniformBound {B : X →L[ℝ] X} {G : X →L[ℝ] Y} {τ : Y →L[ℝ] Y}
    {S₁ S₂ : Y →L[ℝ] X} {I : Type*} {k α m : I → ℝ} {b g r s d K a c : ℝ}
    (hB : ‖B‖ ≤ b) (hG : ‖G‖ ≤ g) (h₁ : ‖S₁‖ ≤ r) (h₂ : ‖S₂‖ ≤ s)
    (hc : 0 < c) (ha : 0 ≤ a) (hK : 0 ≤ K)
    (hm : ∀ i, c ≤ m i) (hα : ∀ i, |α i| ≤ a) (hk : ∀ i, |k i| ≤ K)
    (hmul : ∀ M : ℝ, 0 ≤ M →
      (∀ i, |d^2 * k i / (m i)^2 - α i / m i| ≤ M) → ‖τ‖ ≤ M) :
    ‖force B G τ S₁ S₂‖ ≤ b + (r + s) * ((d^2 * K / c^2 + a / c) * g) := by
  have ht : ‖τ‖ ≤ d^2 * K / c^2 + a / c := by
    refine hmul _ (by positivity) ?_
    intro i
    have hp := hc.trans_le (hm i)
    refine (abs_sub _ _).trans ?_
    rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg d), abs_of_nonneg (sq_nonneg (m i)),
      abs_div, abs_of_pos hp]
    exact add_le_add (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (hk i) (sq_nonneg d))
      (by positivity) (pow_le_pow_left₀ hc.le (hm i) 2))
      (div_le_div₀ ha (hα i) hc (hm i))
  have hr := (norm_nonneg _).trans h₁
  have hs := (norm_nonneg _).trans h₂
  refine (norm_add_le _ _).trans (add_le_add hB ?_)
  refine ((S₁ + S₂).opNorm_comp_le _).trans (mul_le_mul
    ((norm_add_le _ _).trans (add_le_add h₁ h₂)) ?_ (norm_nonneg _) (add_nonneg hr hs))
  exact (τ.opNorm_comp_le G).trans
    (mul_le_mul ht hG (norm_nonneg _) ((norm_nonneg _).trans ht))
#print axioms uniformBound

/-- Split off the short-range moments before estimating. This single identity
includes both outer forces and keeps the quadratic correction. -/
theorem forceDifference (B : X →L[ℝ] X) (G D : X →L[ℝ] Y) (τ : Y →L[ℝ] Y)
    (S₁ S₂ R₁ R₂ : Y →L[ℝ] X) :
    force B (G + D) τ (S₁ + R₁) (S₂ + R₂) - force B G τ S₁ S₂ =
      (S₁ + S₂).comp (τ.comp D) + (R₁ + R₂).comp (τ.comp G) +
        (R₁ + R₂).comp (τ.comp D) := by
  ext z
  simp only [force, addAt, subAt,
    ContinuousLinearMap.comp_apply, map_add]
  abel

-- claim: P10-t4-6@1
/-- Theorem 4.6. For the bond-state approximation take the bond operator
unchanged and suppress the three short-range moment maps. Given O(ε)
bounds on those maps, obtain the force error in operator norm.
The kernel moment estimates and their spatial integral representations
are hypotheses rather than conclusions of this estimate. -/
theorem toBondState (B : ℕ → X →L[ℝ] X) (G D : ℕ → X →L[ℝ] Y)
    (τ : ℕ → Y →L[ℝ] Y) (S₁ S₂ R₁ R₂ : ℕ → Y →L[ℝ] X)
    {C : ℝ} {ε : ℕ → ℝ} (he : Tendsto ε atTop (𝓝 0))
    (ht : ∀ n, ‖τ n‖ ≤ C) (hg : ∀ n, ‖G n‖ ≤ C)
    (hs : ∀ n, ‖S₁ n + S₂ n‖ ≤ C)
    (hd : ∀ n, ‖D n‖ ≤ C * ε n) (hr : ∀ n, ‖R₁ n + R₂ n‖ ≤ C * ε n) :
    Tendsto (fun n => force (B n) (G n + D n) (τ n) (S₁ n + R₁ n) (S₂ n + R₂ n) -
      force (B n) (G n) (τ n) (S₁ n) (S₂ n)) atTop (𝓝 0) := by
  let z := fun n => C * ε n
  have hz : Tendsto z atTop (𝓝 0) := by simpa [z] using he.const_mul C
  have hC := (norm_nonneg _).trans (ht 0)
  have triple (n : ℕ) {S : Y →L[ℝ] X} {F : X →L[ℝ] Y} {a b : ℝ}
      (hS : ‖S‖ ≤ a) (hF : ‖F‖ ≤ b) : ‖S.comp ((τ n).comp F)‖ ≤ a * (C * b) := by
    exact (S.opNorm_comp_le _).trans (mul_le_mul hS
      (((τ n).opNorm_comp_le _).trans (mul_le_mul (ht n) hF (norm_nonneg _) hC))
      (norm_nonneg _) ((norm_nonneg _).trans hS))
  refine squeeze_zero_norm (a := fun n => C*(C*z n) + z n*(C*C) + z n*(C*z n)) ?_ ?_
  · intro n
    rw [forceDifference]
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add (triple n (hs n) (hd n)) (triple n (hr n) (hg n))))
        (triple n (hr n) (hd n)))
  · simpa using (((hz.const_mul C).const_mul C).add (hz.mul_const (C*C))).add
      (hz.mul (hz.const_mul C))
#print axioms toBondState

-- claim: P10-t4-4@1
/-- Theorem 4.4, first step of the proof. On the subsequence selected
for the principal terms, every bounded oscillating test has the same
limit on the full and approximate forces. Requires operator norm
consistency and convergence of the tested approximation. This does not
identify the principal force integrals or select the subsequence. -/
theorem transfer {A H : ℕ → X →L[ℝ] X} {u : ℕ → X} {ψ : ℕ → X →L[ℝ] ℝ}
    {M N l : ℝ} (hu : ∀ n, ‖u n‖ ≤ M) (hp : ∀ n, ‖ψ n‖ ≤ N)
    (he : Tendsto (fun n => A n - H n) atTop (𝓝 0))
    (ht : Tendsto (fun n => ψ n (H n (u n))) atTop (𝓝 l)) :
    Tendsto (fun n => ψ n (A n (u n))) atTop (𝓝 l) := by
  have hN := (norm_nonneg _).trans (hp 0)
  have hz : Tendsto (fun n => ψ n ((A n - H n) (u n))) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n => N * (‖A n - H n‖ * M)) ?_ ?_
    · exact fun n => ((ψ n).le_of_opNorm_le (hp n) _).trans
        (mul_le_mul_of_nonneg_left (((A n - H n).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (hu n) (norm_nonneg _))) hN)
    · simpa using (he.norm.mul_const M).const_mul N
  simpa only [subAt, map_sub, sub_add_cancel, zero_add] using hz.add ht
#print axioms transfer

end NonLocalLib.Application.P10Forces
