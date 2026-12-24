module

public import NonLocalLib.Application.S13Stability
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# S13 · ETD1 and ETDRK2 global error inequalities

The proof uses a scalar comparison barrier for the actual stage ODEs.
Only bounds on the exact sampled solution and its defects are used.
The two discrete sequences are produced by the schemes, not assumed
to obey a stability recurrence.
-/

@[expose] public section
noncomputable section

open Set Real

namespace NonLocalLib.Application.S13

variable {ι : Type*} [Fintype ι] {w : ι → ι → ℝ} {κ τ C R : ℝ}
  {u x v y : ι → ℝ}

/-- The two defect bounds are for the same reference solution. The
linear blend in the second uses the true endpoint, not a predictor. -/
structure Sample (w : ι → ι → ℝ) (κ τ C R : ℝ) (u v : ι → ℝ) : Prop where
  start : ∀ i, |u i| ≤ 1
  finish : ∀ i, |v i| ≤ 1
  curve : ∃ G, Stage w κ τ u v G ∧
    (∀ i t, t ∈ Ioc 0 τ → |reaction κ (u i) - G i t| ≤ C*(R+τ)) ∧
    (∀ i t, t ∈ Ioc 0 τ →
      |(1-t/τ)*reaction κ (u i) + t/τ*reaction κ (v i) - G i t| ≤ C*(R+τ^2))

theorem predictor (hw : ∀ i j, 0 ≤ w i j) (hκ : 2 ≤ κ) (hτ : 0 < τ)
    (hC : 0 ≤ C) (hR : 0 ≤ R) (ref : Sample w κ τ C R u v)
    (step : First w κ τ x y) (box : ∀ i, |x i| ≤ 1) {a : ℝ} (ha : 0 ≤ a)
    (b : ∀ i, |x i - u i| ≤ a) :
    ∀ i, |y i - v i| ≤ a + τ*(a+C*(R+τ)) := by
  obtain ⟨G,g,h,_⟩ := ref.curve
  apply Stage.linear hw (by linarith) hτ step g ha (by positivity) b
  intro i t ht
  exact (abs_sub_le _ (reaction κ (u i)) _).trans
    (add_le_add ((lip hκ (box i) (ref.start i)).trans
      (mul_le_mul_of_nonneg_left (b i) (by linarith))) (h i t ht))

#print axioms predictor

theorem interpolate {a b c d t D A : ℝ} (hp : 0 < τ) (ht : t ∈ Ioc 0 τ)
    (h₁ : |a-b| ≤ A) (h₂ : |c-d| ≤ A + τ * D) :
    |(1-t/τ)*a + t/τ*c - ((1-t/τ)*b + t/τ*d)| ≤ A + t*D := by
  have hs := div_nonneg ht.1.le hp.le
  have hh := sub_nonneg.mpr ((div_le_one hp).mpr ht.2)
  rw [show (1-t/τ)*a + t/τ*c - ((1-t/τ)*b + t/τ*d) =
    (1-t/τ)*(a-b) + (t/τ)*(c-d) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hh, abs_of_nonneg hs]
  refine (add_le_add (mul_le_mul_of_nonneg_left h₁ hh)
    (mul_le_mul_of_nonneg_left h₂ hs)).trans_eq ?_
  field_simp
  ring

#print axioms interpolate

theorem corrector (hw : ∀ i j, 0 ≤ w i j) (hκ : 2 ≤ κ) (hτ : 0 < τ) (ht : τ ≤ 1)
    (hC : 0 ≤ C) (hR : 0 ≤ R) (ref : Sample w κ τ C R u v)
    (step : Second w κ τ x y) (box : ∀ i, |x i| ≤ 1) {a : ℝ} (ha : 0 ≤ a)
    (b : ∀ i, |x i - u i| ≤ a) :
    ∀ i, |y i - v i| ≤ (1+τ+τ^2/2)*a + τ*((κ+2)*C*(R+τ^2)) := by
  have hk : 0 < κ := by linarith
  obtain ⟨p,s₁,s₂⟩ := step
  have hp := First.preserve s₁ hw hκ hτ box
  have he := predictor hw hκ hτ hC hR ref s₁ box ha b
  obtain ⟨G,g,_,h⟩ := ref.curve
  have hq : ∀ i, |y i - v i| ≤
      a + τ*(a+C*(R+τ^2)) + τ^2/2*(a+(κ+1)*(C*(R+τ))) := by
    apply Stage.quadratic hw hk hτ s₂ g ha (by positivity) (by positivity) b
    intro i t ht'
    have a₁ := (lip hκ (box i) (ref.start i)).trans
      (mul_le_mul_of_nonneg_left (b i) (by positivity))
    have a₂ := (lip hκ (hp i) (ref.finish i)).trans
      (mul_le_mul_of_nonneg_left (he i) (by positivity))
    have q := interpolate (D := (κ+1)*a+(κ+1)*(C*(R+τ))) hτ ht' a₁
      (c := reaction κ (p i)) (d := reaction κ (v i)) (a₂.trans_eq (by ring))
    refine (abs_sub_le _ ((1-t/τ)*reaction κ (u i)+t/τ*reaction κ (v i)) _).trans ?_
    exact (add_le_add q (h i t ht')).trans_eq (by ring)
  intro i
  refine (hq i).trans ?_
  have htt : τ*(R+τ) ≤ 2*(R+τ^2) := by nlinarith [mul_le_mul_of_nonneg_right ht hR]
  linarith only [mul_le_mul_of_nonneg_left htt
    (show 0 ≤ τ*(κ+1)*C by positivity)]

#print axioms corrector

omit [Fintype ι] in
/-- The shifted error absorbs the local defect without a factor of final time. -/
theorem iterate {N : ℕ} (e : ℕ → ι → ℝ) {D : ℝ} (hτ : 0 < τ) (hD : 0 ≤ D)
    (hz : ∀ i, e 0 i = 0)
    (step : ∀ n < N, ∀ a : ℝ, 0 ≤ a → (∀ i, |e n i| ≤ a) →
      ∀ i, |e (n+1) i| ≤ (1+τ+τ^2/2)*a + τ*D) :
    ∀ i, |e N i| ≤ exp (N*τ)*D := by
  have aux (n : ℕ) (hn : n ≤ N) : ∀ i, |e n i| ≤ (exp (n*τ)-1)*D := by
    induction n with
    | zero => simp [hz]
    | succ n ih =>
      intro i
      have p : 0 ≤ exp (n*τ)-1 := sub_nonneg.mpr (one_le_exp_iff.mpr (by positivity))
      refine (step n hn _ (by positivity) (ih (Nat.le_of_succ_le hn)) i).trans ?_
      rw [Nat.cast_succ, add_mul (n:ℝ) 1 τ, one_mul, exp_add]
      have h₁ := Real.quadratic_le_exp_of_nonneg hτ.le
      have h₂ := Real.add_one_le_exp τ
      linarith only [mul_le_mul_of_nonneg_right h₁ (mul_nonneg p hD),
        mul_le_mul_of_nonneg_right h₂ hD]
  exact fun i => (aux N le_rfl i).trans (mul_le_mul_of_nonneg_right (by linarith) hD)

#print axioms iterate

variable {N : ℕ} {U X Y : ℕ → ι → ℝ}

-- claim: S13-result-2@1
/-- Theorems 4.1–4.2, (4.10) and (4.16)–(4.18). For R=h², starting
from the sampled data and the two local defects, obtain the maximum
error bounds for the two exact stage schemes. Both stability factors
are proved here. The smoothness-to-defect estimates, the spatial
weights and equivalence to the exponential formulas remain separate. -/
theorem globalRates (hw : ∀ i j, 0 ≤ w i j) (hκ : 2 ≤ κ) (hτ : 0 < τ) (ht : τ ≤ 1)
    (hC : 0 ≤ C) (hR : 0 ≤ R) (init : ∀ i, |U 0 i| ≤ 1)
    (x0 : X 0 = U 0) (y0 : Y 0 = U 0)
    (ref : ∀ n < N, Sample w κ τ C R (U n) (U (n+1)))
    (s₁ : ∀ n < N, First w κ τ (X n) (X (n+1)))
    (s₂ : ∀ n < N, Second w κ τ (Y n) (Y (n+1))) :
    (∀ i, |X N i - U N i| ≤ exp (N*τ)*(C*(R+τ))) ∧
    (∀ i, |Y N i - U N i| ≤ exp (N*τ)*((κ+2)*C*(R+τ^2))) := by
  have hk : 0 < κ := by linarith
  have bx (n : ℕ) (hn : n ≤ N) : ∀ i, |X n i| ≤ 1 := by
    induction n with
    | zero => rwa [x0]
    | succ n ih => exact First.preserve (s₁ n hn) hw hκ hτ (ih (Nat.le_of_succ_le hn))
  have by' (n : ℕ) (hn : n ≤ N) : ∀ i, |Y n i| ≤ 1 := by
    induction n with
    | zero => rwa [y0]
    | succ n ih =>
      obtain ⟨p,s,g⟩ := s₂ n hn
      have b := ih (Nat.le_of_succ_le hn)
      have bp := First.preserve s hw hκ hτ b
      exact g.preserve hw hκ hτ b (fun i t h => blend (reaction_bound hκ (b i))
        (reaction_bound hκ (bp i)) ⟨div_nonneg h.1.le hτ.le, (div_le_one hτ).mpr h.2⟩)
  constructor
  · apply iterate (fun n i => X n i - U n i) hτ (by positivity) (by simp [x0])
    intro n hn a ha h i
    have e := predictor hw hκ hτ hC hR (ref n hn) (s₁ n hn) (bx n hn.le) ha h i
    linarith only [e, show 0 ≤ τ^2*a by positivity]
  · apply iterate (fun n i => Y n i - U n i) hτ (by positivity) (by simp [y0])
    intro n hn a ha h
    exact corrector hw hκ hτ ht hC hR (ref n hn) (s₂ n hn) (by' n hn.le) ha h

#print axioms globalRates

-- claim: S13-result-3@1
/-- Theorem 4.3, (4.19)–(4.22). On each time step compare the numerical
schemes to samples of the local solution. The same local forcing G is
compared with both endpoint interpolants. Three separate terms account
for the horizon, the spatial mesh, and time interpolation. The result
uses uniform bounds on these terms as inputs. -/
theorem localRates (hw : ∀ i j, 0 ≤ w i j) (hκ : 2 ≤ κ) (hτ : 0 < τ) (ht : τ ≤ 1)
    {δ h : ℝ} (hC : 0 ≤ C) (box : ∀ n ≤ N, ∀ i, |U n i| ≤ 1)
    (x0 : X 0 = U 0) (y0 : Y 0 = U 0)
    (ref : ∀ n < N, ∃ G A B D E : ι → ℝ → ℝ,
      Stage w κ τ (U n) (U (n+1)) G ∧ ∀ i t, t ∈ Ioc 0 τ →
      reaction κ (U n i) - G i t = A i t + B i t + D i t ∧
      (1-t/τ)*reaction κ (U n i) + t/τ*reaction κ (U (n+1) i) - G i t =
        A i t + B i t + E i t ∧
      |A i t| ≤ C*δ^2 ∧ |B i t| ≤ C*h^2 ∧ |D i t| ≤ C*τ ∧ |E i t| ≤ C*τ^2)
    (s₁ : ∀ n < N, First w κ τ (X n) (X (n+1)))
    (s₂ : ∀ n < N, Second w κ τ (Y n) (Y (n+1))) :
    (∀ i, |X N i - U N i| ≤ exp (N*τ)*(C*(δ^2+h^2+τ))) ∧
    (∀ i, |Y N i - U N i| ≤ exp (N*τ)*((κ+2)*C*(δ^2+h^2+τ^2))) := by
  refine globalRates hw hκ hτ ht hC (by positivity) (box 0 (Nat.zero_le _)) x0 y0 ?_ s₁ s₂
  intro n hn
  obtain ⟨G,A,B,D,E,g,e⟩ := ref n hn
  refine ⟨box n hn.le,box _ hn,G,g,?_,?_⟩
  · intro i t ht'
    obtain ⟨d,_,a,b,f,_⟩ := e i t ht'
    rw [d]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
      (add_le_add a b)) f).trans_eq ?_)
    ring
  · intro i t ht'
    obtain ⟨_,d,a,b,_,f⟩ := e i t ht'
    rw [d]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
      (add_le_add a b)) f).trans_eq ?_)
    ring

#print axioms localRates

end NonLocalLib.Application.S13
