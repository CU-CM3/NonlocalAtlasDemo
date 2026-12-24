module

public import NonLocalLib.Kernel.Corrections
public import NonLocalLib.Kernel.Grading
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

open NonLocalLib.Kernel.Energy NonLocalLib.Kernel.Grading NonLocalLib.Kernel.Corrections
open scoped RealInnerProductSpace

namespace NonLocalLib.Application.N20

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]

-- claim: N20-t3-1@2
/-- Theorem 3.1, p. 10. Combine a tensor-product cell count N = M G,
best approximation and logarithmic balancing. The interpolant estimate
before the choice of height, based on the weighted regularity and local
anisotropic estimates, remains an input. The lower height constant must
be large enough for the exponential tail. -/
theorem tensorMesh {u w : E} {W : Submodule ℝ E} (gal : Galerkin W u w)
    {M G N Y L rate s A B D F : ℝ} {n : ℕ}
    (m : 0 < M) (hn : 0 < N) (large : 1 ≤ Real.log N)
    (hy : 0 ≤ Y) (hl : 0 ≤ L) (hs : 0 ≤ s) (hd : 0 ≤ D)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hf : 0 ≤ F)
    (cells : N = M * G) (count : G ≤ D ^ (n + 1) * M ^ n)
    (lower : ((n : ℝ) + 1)⁻¹ * Real.log N ≤ rate * Y) (upper : Y ≤ L * Real.log N)
    (interpolate : ∃ z ∈ W, ‖u - z‖ ≤ A * Real.exp (-rate * Y) * F + B * Y ^ s * M⁻¹ * F) :
    ‖u - w‖ ≤ (A + B * D * L ^ s) * (Real.log N) ^ s * N ^ (-((n : ℝ) + 1)⁻¹) * F := by
  obtain ⟨z, hz, approx⟩ := interpolate
  have total : N ≤ (D * M) ^ (n + 1) := by
    rw [cells, mul_pow, pow_succ M]
    exact (mul_le_mul_of_nonneg_left count m.le).trans_eq (by ring)
  have inv := inverse_layers m hn hd total
  refine (gal.best hz).trans (approx.trans (le_trans ?_
    (log_balance hn large hy hl hs ha (mul_nonneg hb hd) hf lower upper)))
  refine add_le_add le_rfl ?_
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left inv (mul_nonneg hb (Real.rpow_nonneg hy s))) hf).trans_eq (by ring)

#print axioms tensorMesh

variable [CompleteSpace E]

theorem sweep_append (W T : List (ClosedSubmodule ℝ E)) (x : E) :
    sweep (W ++ T) x = sweep T (sweep W x) := by
  induction W generalizing x with
  | nil => rfl
  | cons V W ih => exact ih (x - project V x)

/-- Reversing the order gives the adjoint, even for overlapping blocks. -/
theorem reversed (W : List (ClosedSubmodule ℝ E)) :
    sweep W.reverse = (sweep W).adjoint := by
  ext x
  apply ext_inner_right ℝ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left]
  induction W generalizing x y with
  | nil => rfl
  | cons V W ih =>
    rw [List.reverse_cons, sweep_append, sweep_cons, sweep_nil, sweep_cons,
      ← residual_inner, residual_inner', ih]

/-- Symmetric error propagation by a forward and reverse sweep. -/
def cycle (W : List (ClosedSubmodule ℝ E)) : E →L[ℝ] E :=
  (sweep W.reverse).comp (sweep W)

theorem cycle_norm (W : List (ClosedSubmodule ℝ E)) : ‖cycle W‖ = ‖sweep W‖ ^ 2 := by
  rw [cycle, reversed, ContinuousLinearMap.norm_adjoint_comp_self, sq]

-- claim: N20-t4-1@1
/-- Theorem 4.1, (4.4), p. 12. The exact Xu–Zikatanov identity for
a finite ordered family of closed subspaces covering a nontrivial real
Hilbert space. The minimal projected-tail costs defining the constant are
attained. One forward sweep and its reverse give the symmetric cycle.
Specialization to the weighted finite element spaces is separate. -/
theorem xz [Nontrivial E] {W : List (ClosedSubmodule ℝ E)} (full : blockSum W = ⊤) :
    ‖sweep W‖ ^ 2 = 1 - (1 + constant W)⁻¹ ∧
    ‖cycle W‖ = 1 - (1 + constant W)⁻¹ ∧
    ∀ y, IsLeast {c : ℝ | Decomposition W y c} (price W y) := by
  have h := NonLocalLib.Kernel.Corrections.identity full
  refine ⟨h, (cycle_norm W).trans h, fun y => ?_⟩
  obtain ⟨_, c, d, _, _, least⟩ := (covers_of_sum full).minimizer y
  have minimal : IsLeast {q : ℝ | Decomposition W y q} c := ⟨d, fun q hq => least q hq⟩
  rw [price, minimal.csInf_eq]
  exact minimal

#print axioms xz

/-- A layer records only its own tail projections. The vector after
the layer still contains all components from the finer levels. -/
inductive Layer : List (ClosedSubmodule ℝ E) → E → E → ℝ → Prop
  | nil (x : E) : Layer [] x x 0
  | cons {V : ClosedSubmodule ℝ E} {W : List (ClosedSubmodule ℝ E)}
      {v x y : E} {c : ℝ} (hv : v ∈ V) (tail : Layer W x y c) :
      Layer (V :: W) (v + x) y (‖project V x‖ ^ 2 + c)

theorem Layer.prepend {W T : List (ClosedSubmodule ℝ E)} {x y : E} {c d : ℝ}
    (layer : Layer W x y c) (tail : Decomposition T y d) :
    Decomposition (W ++ T) x (c + d) := by
  induction layer with
  | nil => simpa only [List.nil_append, zero_add] using tail
  | cons hv _ ih =>
    rw [List.cons_append, add_assoc]
    exact .cons hv (ih tail)

/-- Concatenate the first n levels in the given order. -/
def levels (V : ℕ → List (ClosedSubmodule ℝ E)) : ℕ → List (ClosedSubmodule ℝ E)
  | 0 => []
  | n + 1 => levels V n ++ V n

theorem collect (V : ℕ → List (ClosedSubmodule ℝ E)) (X : ℕ → E) {A : ℝ}
    {n : ℕ} (each : ∀ k < n, ∃ c, Layer (V k) (X k) (X (k + 1)) c ∧ c ≤ A)
    {T : List (ClosedSubmodule ℝ E)} {d : ℝ} (tail : Decomposition T (X n) d) :
    ∃ c, Decomposition (levels V n ++ T) (X 0) c ∧ c ≤ n * A + d := by
  induction n generalizing T d with
  | zero => exact ⟨_, tail, by simp⟩
  | succ n ih =>
    obtain ⟨c, layer, hc⟩ := each n (Nat.lt_succ_self _)
    obtain ⟨q, all, bound⟩ := ih (fun k hk => each k (Nat.lt_succ_of_lt hk)) (layer.prepend tail)
    rw [levels, List.append_assoc, Nat.cast_succ]
    exact ⟨q, all, by linarith only [hc, bound]⟩

variable {V : ℕ → List (ClosedSubmodule ℝ E)} {J : ℕ} {P : ℕ → E → E}

/-- Telescope the residuals x − Pₖx across all levels and sum the
projected-tail contributions. J counts refinements, so there are J+1 levels. -/
theorem cycle_bound {A : ℝ} (hJ : 0 < J) (ha : 0 ≤ A)
    (base : ∀ x, P 0 x = 0) (finest : ∀ x, P (J + 1) x = x)
    (each : ∀ x k, k ≤ J → ∃ c, Layer (V k) (x - P k x) (x - P (k + 1) x) c ∧
      c ≤ A * ‖x‖ ^ 2) :
    ‖cycle (levels V (J + 1))‖ ≤ 1 - (1 + 2 * A * J)⁻¹ := by
  rw [cycle_norm]
  have j : 1 ≤ (J : ℝ) := by exact_mod_cast hJ
  have jp := zero_le_one.trans j
  apply norm_of_decomposition (mul_nonneg (mul_nonneg (by norm_num) ha) jp)
  intro x
  have tail : Decomposition [] (x - P (J + 1) x) 0 := by
    rw [finest, sub_self]
    exact .nil
  obtain ⟨c, d, bound⟩ := collect V (fun k => x - P k x)
    (fun k hk => each x k (Nat.le_of_lt_succ hk)) tail
  rw [List.append_nil, base, sub_zero] at d
  rw [Nat.cast_succ] at bound
  refine ⟨c, d, ?_⟩
  linarith only [bound, mul_le_mul_of_nonneg_right j (mul_nonneg ha (sq_nonneg ‖x‖))]

omit [CompleteSpace E] [InnerProductSpace ℝ E] in
theorem difference {u v w : E} {A : ℝ}
    (left : ‖u - v‖ ≤ A) (right : ‖u - w‖ ≤ A) : ‖w - v‖ ≤ 2 * A := by
  rw [show w - v = u - v - (u - w) from (sub_sub_sub_cancel_left _ _ _).symm, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add left right)

omit [CompleteSpace E] in
theorem scaledDifference (R : E →ₗ[ℝ] H) {u v w : E} {h A : ℝ} (hh : 0 < h)
    (left : ‖R (u - v)‖ ≤ A * h * ‖u‖) (right : ‖R (u - w)‖ ≤ A * h * ‖u‖) :
    ‖R (w - v)‖ / h ≤ (2 * A) * ‖u‖ := by
  rw [div_le_iff₀ hh, show w - v = u - v - (u - w) from (sub_sub_sub_cancel_left _ _ _).symm, map_sub]
  exact ((norm_sub_le _ _).trans (add_le_add left right)).trans_eq (by ring)

-- claim: N20-t5-3@2
/-- Theorem 5.3, (5.3)–(5.4), pp. 14–15. Telescope the levels of the
symmetric point smoother. Bound the scaled level difference by two pivot
space approximation estimates. The local overlap, nodal stability and
inverse inequalities must provide the layer estimate. Mesh independence
and dependence on the weight require uniform input constants. -/
theorem pointSmoother (R : E →ₗ[ℝ] H) {h : ℕ → ℝ} {A C S : ℝ}
    (hJ : 0 < J) (hc : 0 ≤ C) (scale : ∀ k ≤ J, 0 < h k)
    (base : ∀ x, P 0 x = 0) (finest : ∀ x, P (J + 1) x = x)
    (stable : ∀ x k, k ≤ J → ‖x - P (k + 1) x‖ ≤ S * ‖x‖)
    (approx : ∀ x k, k ≤ J → ∀ i, i = k ∨ i = k + 1 →
      ‖R (x - P i x)‖ ≤ A * h k * ‖x‖)
    (micro : ∀ x k, k ≤ J → ∃ c, Layer (V k) (x - P k x) (x - P (k + 1) x) c ∧
      c ≤ C * (‖x - P (k + 1) x‖ ^ 2 + (‖R (P (k + 1) x - P k x)‖ / h k) ^ 2)) :
    ‖cycle (levels V (J + 1))‖ ≤ 1 - (1 + 2 * (C * (S ^ 2 + (2 * A) ^ 2)) * J)⁻¹ := by
  apply cycle_bound hJ (mul_nonneg hc (add_nonneg (sq_nonneg _) (sq_nonneg _))) base finest
  intro x k hk
  obtain ⟨c, layer, cost⟩ := micro x k hk
  have diff := scaledDifference R (scale k hk)
    (approx x k hk _ (.inl rfl)) (approx x k hk _ (.inr rfl))
  have s := pow_le_pow_left₀ (norm_nonneg _) (stable x k hk) 2
  have d := pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (scale k hk).le) diff 2
  refine ⟨c, layer, cost.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left (add_le_add s d) hc).trans_eq (by ring)

#print axioms pointSmoother

-- claim: N20-t6-3@2
/-- Theorem 6.3, (6.4)–(6.10), pp. 17–18. Use the horizontal inverse
scale for the pivot norm and control the vertical derivative separately
by stability in the energy space. The anisotropic approximation and local
line estimates are inputs. The resulting factor is linear in J. Its
displayed dependence on γ is quadratic, so the sharper dependence in
Remark 6.4 is outside this bound. -/
theorem lineSmoother (R : E →ₗ[ℝ] H) (Y : E →L[ℝ] H)
    {h g : ℕ → ℝ} {A B C S γ : ℝ}
    (hJ : 0 < J) (hc : 0 ≤ C) (hb : 0 ≤ B)
    (scale : ∀ k ≤ J, 0 < h k) (ratio : ∀ k ≤ J, g k ≤ γ * h k)
    (base : ∀ x, P 0 x = 0) (finest : ∀ x, P (J + 1) x = x)
    (stable : ∀ x i, i ≤ J + 1 → ‖x - P i x‖ ≤ S * ‖x‖)
    (approx : ∀ x k, k ≤ J → ∀ i, i = k ∨ i = k + 1 →
      ‖R (x - P i x)‖ ≤ (A * h k + B * g k) * ‖x‖)
    (micro : ∀ x k, k ≤ J → ∃ c, Layer (V k) (x - P k x) (x - P (k + 1) x) c ∧
      c ≤ C * (‖x - P (k + 1) x‖ ^ 2 + (‖R (P (k + 1) x - P k x)‖ / h k) ^ 2 +
        ‖Y (P (k + 1) x - P k x)‖ ^ 2)) :
    ‖cycle (levels V (J + 1))‖ ≤ 1 -
      (1 + 2 * (C * (S ^ 2 + (2 * (A + B * γ)) ^ 2 + (‖Y‖ * (2 * S)) ^ 2)) * J)⁻¹ := by
  apply cycle_bound hJ (mul_nonneg hc
    (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))) base finest
  intro x k hk
  obtain ⟨c, layer, cost⟩ := micro x k hk
  have horiz (i : ℕ) (hi : i = k ∨ i = k + 1) :
      ‖R (x - P i x)‖ ≤ (A + B * γ) * h k * ‖x‖ := by
    apply (approx x k hk i hi).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    linarith only [mul_le_mul_of_nonneg_left (ratio k hk) hb]
  have diff := scaledDifference R (scale k hk) (horiz _ (.inl rfl)) (horiz _ (.inr rfl))
  have fine := stable x (k + 1) (Nat.succ_le_succ hk)
  have delta := difference (stable x k (Nat.le_succ_of_le hk)) fine
  have vertical := (Y.le_opNorm _).trans (mul_le_mul_of_nonneg_left delta (norm_nonneg _))
  have s := pow_le_pow_left₀ (norm_nonneg _) fine 2
  have d := pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (scale k hk).le) diff 2
  have r := pow_le_pow_left₀ (norm_nonneg _) vertical 2
  refine ⟨c, layer, cost.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add s d) r) hc).trans_eq (by ring)

#print axioms lineSmoother

end NonLocalLib.Application.N20
