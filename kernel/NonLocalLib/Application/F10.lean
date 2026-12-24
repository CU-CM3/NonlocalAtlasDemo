module

public import NonLocalLib.Kernel.Variational
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

/-!
# F10 · Dipierro, Ros-Oton and Valdinoci (2017)

The first two steps separate the constant mode from the mean-zero energy
problem. The final argument uses concentration of normalized exterior rows.
-/

public section

namespace NonLocalLib.Application.F10

open Filter Topology MeasureTheory NonLocalLib.Kernel.Variational
open scoped InnerProductSpace

variable {E H X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E]

-- claim: F10-t3-9@2
/-- Theorem 3.9, p. 391. Solve on the closed kernel of a normalized mean,
extend the weak equation to every test and prove uniqueness modulo constants.
The fractional form must be realized on a Hilbert space with the stated
coercivity. Continuity of the lifted load and its value on the constant
test, including the exterior volume integral, remain inputs. -/
theorem compatibility [MeasurableSpace X] (μ : Measure X) (Ω : Set X) (f g : X → ℝ)
    (B : E →L[ℝ] E →L[ℝ] ℝ) (m ℓ : StrongDual ℝ E) (one : E) (hm : m one = 1)
    (left : ∀ v, B one v = 0) (right : ∀ v, B v one = 0)
    (load : ℓ one = (∫ x in Ω, f x ∂μ) + ∫ x in Ωᶜ, g x ∂μ)
    {c : ℝ} (hc : 0 < c) (lower : ∀ v, m v = 0 → c * ‖v‖ ^ 2 ≤ B v v) :
    ((∃ u, ∀ v, B u v = ℓ v) ↔ (∫ x in Ω, f x ∂μ) = -(∫ x in Ωᶜ, g x ∂μ)) ∧
    (∀ u w, (∀ v, B u v = ℓ v) → (∀ v, B w v = ℓ v) → ∃ t : ℝ, u - w = t • one) := by
  have centered (v : E) : m (v - m v • one) = 0 := by
    rw [map_sub, map_smul, smul_eq_mul, hm, mul_one, sub_self]
  constructor
  · rw [eq_neg_iff_add_eq_zero, ← load]
    constructor
    · rintro ⟨u, hu⟩
      exact (hu one).symm.trans (right u)
    · intro zero
      let W := m.ker
      have : CompleteSpace W := m.isClosed_ker.completeSpace_coe
      have hB : IsCoercive (B.bilinearComp W.subtypeL W.subtypeL) := by
        refine ⟨c, hc, fun v => ?_⟩
        rw [mul_assoc, ← sq]
        exact lower v v.property
      obtain ⟨u, hu, _⟩ := NonLocalLib.Kernel.Variational.existsUnique _ hB (ℓ.comp W.subtypeL)
      refine ⟨u, ?_⟩
      intro v
      have h : B u (v - m v • one) = ℓ (v - m v • one) :=
        hu ⟨v - m v • one, centered v⟩
      simpa only [map_sub, map_smul, right, zero, smul_zero, sub_zero] using h
  · intro u w hu hw
    let d := u - w
    let z := d - m d • one
    have h : B d z = 0 := by
      unfold d
      rw [map_sub B u w]
      change B u z - B w z = 0
      rw [hu, hw, sub_self]
    have hz : B z z = 0 := by
      change B (d - m d • one) z = 0
      rw [map_sub B d, map_smul]
      change B d z - m d * B one z = 0
      rw [h, left, mul_zero, sub_self]
    have small : ‖z‖ ^ 2 ≤ 0 := by
      apply le_of_mul_le_mul_left _ hc
      rw [mul_zero]
      exact (lower z (centered d)).trans_eq hz
    have z0 := le_antisymm small (sq_nonneg _)
    exact ⟨m d, sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp z0))⟩

#print axioms compatibility

-- claim: F10-t3-11@1
/-- Theorem 3.11, pp. 395–397. In the mean-zero pivot space construct
a compact self-adjoint solution operator, prove completeness and mutual
orthogonality of its eigenspaces, and lift every eigenvector to the weak
energy equation with positive reciprocal eigenvalue. The concrete compact
embedding, constant mode, ordered enumeration and pointwise PDE remain open. -/
theorem meanZeroSpectrum [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (J : E →L[ℝ] H) (compact : IsCompactOperator J)
    (total : ∀ x : H, (∀ v, inner ℝ x (J v) = 0) → x = 0)
    (B : E →L[ℝ] E →L[ℝ] ℝ) (hB : IsCoercive B) (symm : ∀ u v, B u v = B v u) :
    let S := pivotSolution J B hB
    IsCompactOperator S ∧ S.IsSymmetric ∧
    (⨆ r : ℝ, Module.End.eigenspace S.toLinearMap r)ᗮ = ⊥ ∧
    (OrthogonalFamily ℝ (fun r : ℝ => Module.End.eigenspace S.toLinearMap r)
      fun r => (Module.End.eigenspace S.toLinearMap r).subtypeₗᵢ) ∧
    ∀ r : ℝ, ∀ x : H, x ≠ 0 → S x = r • x →
      0 < r ∧ ∃ u, J u = x ∧ ∀ v, B u v = r⁻¹ * inner ℝ x (J v) := by
  let U := (solve B hB).comp (pivotLoad J)
  let S := pivotSolution J B hB
  have weak (x : H) (v : E) : B (U x) v = inner ℝ x (J v) := pivotSolution_apply J B hB x v
  have ck : IsCompactOperator S := compact.comp_clm U
  have self : S.IsSymmetric := by
    intro x y
    change inner ℝ (J (U x)) y = inner ℝ x (J (U y))
    rw [real_inner_comm y, ← weak, ← weak, symm]
  refine ⟨ck, self, ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot ck self,
    self.orthogonalFamily_eigenspaces, ?_⟩
  intro r x hx ev
  have nz : U x ≠ 0 := by
    intro zero
    apply hx
    apply total
    intro v
    rw [← weak, zero, map_zero]
    rfl
  have positive : 0 < B (U x) (U x) := by
    obtain ⟨c, hc, lower⟩ := hB
    exact (mul_pos (mul_pos hc (norm_pos_iff.mpr nz)) (norm_pos_iff.mpr nz)).trans_le (lower _)
  rw [weak] at positive
  change 0 < inner ℝ x (S x) at positive
  rw [ev, real_inner_smul_right, real_inner_self_eq_norm_sq] at positive
  have hr := (mul_pos_iff_of_pos_right (sq_pos_of_pos (norm_pos_iff.mpr hx))).mp positive
  refine ⟨hr, r⁻¹ • U x, ?_, ?_⟩
  · rw [map_smul]
    change r⁻¹ • S x = x
    rw [ev, inv_smul_smul₀ hr.ne']
  · intro v
    rw [map_smul]
    change r⁻¹ * B (U x) v = _
    rw [weak]

#print axioms meanZeroSpectrum

-- claim: F10-t6-1@1
/-- Theorem 6.1, pp. 409–411. Along exterior points with zero data, the
absolute normalized flux cannot stay one if the kernel mass diverges while
off-neighborhood rows remain uniformly bounded. This proof uses continuity
at a single boundary point. The exterior path, mass divergence by the
Lipschitz cone argument and row integrability are inputs. -/
theorem incompatible [MeasurableSpace X] [TopologicalSpace X] {μ : Measure X}
    (u : X → ℝ) (z : X) (zero : u z = 0) (hu : ContinuousAt u z) (finite : Integrable u μ)
    (ρ : ℕ → X → ℝ) (positive : ∀ n x, 0 ≤ ρ n x) (rows : ∀ n, Integrable (ρ n) μ)
    (weighted : ∀ n, Integrable (fun x => ρ n x * u x) μ)
    (large : Tendsto (fun n => ∫ x, ρ n x ∂μ) atTop atTop)
    (far : ∀ V ∈ 𝓝 z, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ x ∉ V, ρ n x ≤ C) :
    ¬(∀ n, |(∫ x, ρ n x * u x ∂μ) / (∫ x, ρ n x ∂μ)| = 1) := by
  intro eq
  let V := {x | ‖u x‖ < 1 / 2}
  have near : V ∈ 𝓝 z := hu.norm (gt_mem_nhds (by norm_num [zero]))
  obtain ⟨C, hC, away⟩ := far V near
  obtain ⟨n, hn, big, pos⟩ := (away.and ((large.eventually
    (eventually_gt_atTop (2 * C * (∫ x, ‖u x‖ ∂μ)))).and
      (large.eventually (eventually_gt_atTop 0)))).exists
  have bound (x : X) : ‖ρ n x * u x‖ ≤ 1 / 2 * ρ n x + C * ‖u x‖ := by
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (positive n x)]
    by_cases hx : x ∈ V
    · have small : ‖u x‖ ≤ 1 / 2 := le_of_lt hx
      exact le_add_of_le_of_nonneg
        ((mul_le_mul_of_nonneg_left small (positive n x)).trans_eq (mul_comm _ _))
        (mul_nonneg hC (norm_nonneg _))
    · exact le_add_of_nonneg_of_le (mul_nonneg (by norm_num) (positive n x))
        (mul_le_mul_of_nonneg_right (hn x hx) (norm_nonneg _))
  have step := (norm_integral_le_integral_norm (fun x => ρ n x * u x)).trans
    (integral_mono (weighted n).norm (((rows n).const_mul (1 / 2)).add (finite.norm.const_mul C))
      bound)
  simp only [Pi.add_apply] at step
  rw [integral_add ((rows n).const_mul (1 / 2)) (finite.norm.const_mul C),
    integral_const_mul, integral_const_mul, Real.norm_eq_abs] at step
  have claim := eq n
  rw [abs_div, abs_of_pos pos, div_eq_iff pos.ne', one_mul] at claim
  linarith only [big, step, claim]

#print axioms incompatible

end NonLocalLib.Application.F10
