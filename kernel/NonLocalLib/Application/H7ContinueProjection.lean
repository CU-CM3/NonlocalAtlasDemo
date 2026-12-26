module

public import NonLocalLib.Application.H7ContinueRows
public import NonLocalLib.Application.H7ContinueDiagonal
public import NonLocalLib.Application.H7ContinueEnvelope
public import NonLocalLib.Application.H7ContinueElliptic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · Galerkin discrepancy on a time grid

Subtracting the two L1 systems after L² projection yields a forced
equation. The right-hand side is determined by the elliptic inverse
defect. The time-dependent load is bounded by the centered response.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7Continue
open Real Finset
open scoped RealInnerProductSpace

variable {H E G : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  {S : H →L[ℝ] H} {ι : E →ₗᵢ[ℝ] H} {grad : H → G} {A : E →ₗ[ℝ] E}
  {P J : H →ₗ[ℝ] E} {C h α τ T β : ℝ} {n N : ℕ} {x Ax : H}
  {u dw : ℝ → H} {uh du : ℝ → E} {X Z : ℕ → H} {v : ℕ → E} {d : ℕ → ℝ}


def Scheme (α β : ℝ) (n : ℕ) (A : E →ₗ[ℝ] E) (v : ℕ → E) : Prop :=
  ∀ j < n, ∀ e, L1 α (fun k => ⟪e,v k⟫) j + β * ⟪e,A (v (j+1))⟫ = 0

theorem Evolution.scheme (s : Evolution α τ T N A uh du v) (hn : n ≤ N) :
    Scheme α (factor α τ) n A v :=
  fun j hj e => s.test j (hj.trans_le hn) e

theorem Conforming.project_left (g : Conforming S ι grad A P J C h) (x : H) (e : E) :
    ⟪e,P x⟫ = ⟪ι e,x⟫ := by
  rw [real_inner_comm (P x) e,g.project,real_inner_comm]

theorem Conforming.error_row (g : Conforming S ι grad A P J C h)
    (a : IdealGrid α β S x X Z) (s : Scheme α β n A v)
    {e : E} {μ : ℝ} (he : A e = μ • e) (j : ℕ) (hj : j < n) :
    row α (β * μ) (fun k => ⟪e,P (X k)-v k⟫) j =
      β * μ * ⟪e,spatialDefect S P J (Z j)⟫ := by
  have hAe (z : E) : ⟪e,A z⟫ = μ * ⟪e,z⟫ := by
    rw [← g.stiffness.symmetric,he,real_inner_smul_left]
  have hg : ⟪ι e,Z j⟫ = μ * ⟪e,J (Z j)⟫ := by
    rw [← g.project_left,← g.inverse,hAe]
  have ht := a.eq j (ι e)
  rw [hg] at ht
  have hv := s j hj e
  rw [hAe] at hv
  change _ = β * μ * ⟪e,P (S (Z j))-J (Z j)⟫
  simp only [row,inner_sub_right,g.project_left,a.load]
  rw [L1_sub]
  linarith only [ht,hv]

variable [FiniteDimensional ℝ E]

theorem Conforming.centered (g : Conforming S ι grad A P J C h)
    (a : IdealGrid α β S x X Z) (s : Scheme α β n A v) (hn : 0 < n)
    (hd : Envelope n d (fun j => spatialDefect S P J (Z j))) :
    (n:ℝ) * ‖P (X n)-v n‖ ≤ (n:ℝ) * ‖P x-v 0‖ + 41 * ∑ i ∈ range n, d i := by
  let hA := g.stiffness.symmetric
  let B := hA.eigenvectorBasis rfl
  let μ := hA.eigenvalues rfl
  have he (i : Fin (Module.finrank ℝ E)) : A (B i) = μ i • B i := by
    simpa only [RCLike.ofReal_real_eq_id,id_eq] using hA.apply_eigenvectorBasis rfl i
  have hp (i : Fin (Module.finrank ℝ E)) : 0 ≤ β * μ i := by
    apply mul_nonneg a.pos.le
    have hi := g.stiffness.nonnegative (B i)
    rwa [he,real_inner_smul_left,real_inner_self_eq_norm_sq,B.norm_eq_one,one_pow,mul_one] at hi
  let f := fun j => spatialDefect S P J (Z j)
  have hs := norm_centered (B := B) (p := fun i => β * μ i)
    (v := fun k => P (X k)-v k) (f := f) a.order a.subunit hp
    (fun j hj i => g.error_row a s (he i) j hj) (f (n-1))
  rw [a.initial] at hs
  unfold f at hs
  linarith only [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg n),hd.centered,hd.sum_bound hn]

omit [FiniteDimensional ℝ E] in
theorem Conforming.source (g : Conforming S ι grad A P J C h)
    (hd : Envelope n d Z) : Envelope n (fun i => C^2 * h^2 * d i)
      (fun j => spatialDefect S P J (Z j)) where
  anti := fun _ _ hij => mul_le_mul_of_nonneg_left (hd.anti hij) (by positivity)
  bound := fun i hi => (g.defect_bound _).trans
    (mul_le_mul_of_nonneg_left (hd.bound i hi) (by positivity))
  change i hi := by
    rw [← map_sub]
    have hx := mul_le_mul_of_nonneg_left (g.defect_bound (Z i-Z (i+1))) (Nat.cast_nonneg (i+1))
    linarith only [hx,mul_le_mul_of_nonneg_left (hd.change i hi)
      (by positivity : 0 ≤ C^2 * h^2)]

theorem Conforming.grid_bound (g : Conforming S ι grad A P J C h)
    (a : IdealGrid α β S x X Z) (s : Scheme α β n A v) (hn : 0 < n)
    (hd : Envelope n d Z) :
    (n:ℝ) * ‖X n-ι (v n)‖ ≤ (n:ℝ) * ‖P x-v 0‖ +
      42 * (C^2 * h^2) * ∑ i ∈ range n, d i := by
  have hs := g.centered a s hn (g.source hd)
  rw [← Finset.mul_sum] at hs
  have he : X n = S (Z (n-1)) := by
    rw [← a.load,Nat.sub_add_cancel hn]
  have hp : ‖X n-ι (P (X n))‖ ≤ C^2 * h^2 * ‖Z (n-1)‖ := by
    rw [he]
    exact g.projection_error _
  have ht := norm_add_le (X n-ι (P (X n))) (ι (P (X n))-ι (v n))
  rw [sub_add_sub_cancel,← map_sub,ι.norm_map] at ht
  linarith only [hs,mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_left (hd.sum_bound hn) (by positivity : 0 ≤ C^2 * h^2)]

#print axioms Conforming.grid_bound

end NonLocalLib.Application.H7Continue
