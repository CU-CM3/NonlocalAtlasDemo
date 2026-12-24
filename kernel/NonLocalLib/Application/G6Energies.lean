module

public import NonLocalLib.Kernel.Gamma
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G6 · Graph spectral factors and normalized energies

García Trillos and Slepčev, comparison text arXiv:1508.01928v1,
PDF pp. 8–11, 27, 30–31 and 33–36. This copy could not be
matched to the archived author manuscript by digest.
-/

public section
namespace NonLocalLib.Application.G6Energies
open NonLocalLib.Kernel.Gamma Filter Topology Finset Real
open scoped ENNReal RealInnerProductSpace

variable {I : Type*} [Fintype I]

-- claim: G6-t1-2@1
/-- The exact factor in (3.7) on a finite graph. With an
empirically normalized eigenvector of the unnormalized Laplacian,
the ordered-pair quadratic energy equals twice the eigenvalue
divided by n ε². No random-sampling or continuum limit is assumed
in this identity. -/
theorem eigenvalue_factor (w : I → I → ℝ) (u : I → ℝ) {a n ε : ℝ}
    (hn : 0 < n) (he : 0 < ε) (hs : ∀ i j, w i j = w j i)
    (hnorm : (∑ i, (u i)^2) = n)
    (eig : ∀ i, (∑ j, w i j * (u i-u j)) = a * u i) :
    (∑ i, ∑ j, w i j * (u i-u j)^2) / (n^2 * ε^2) = 2*a/(n*ε^2) := by
  let F := fun i j => u i * (w i j * (u i-u j))
  have hd (i j : I) : w i j * (u i-u j)^2 = F i j + F j i := by
    unfold F
    rw [hs j i]
    ring
  have row (i : I) : (∑ j, F i j) = a * (u i)^2 := by
    unfold F
    rw [← Finset.mul_sum, eig]
    ring
  have h : (∑ i, ∑ j, F i j) = a*n := by
    simp_rw [row]
    rw [← Finset.mul_sum, hnorm]
  have hr : (∑ i, ∑ j, F j i) = a*n := by rw [sum_comm]; exact h
  simp_rw [hd, sum_add_distrib, h, hr]
  field_simp
  ring

#print axioms eigenvalue_factor

/-- The block projection acts continuously on convergent data
if all vectors of a finite orthonormal block converge in the same
Hilbert space. No simplicity of the eigenvalue is required. -/
theorem block_projection {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : ℕ → E} {u : E} {e : ℕ → I → E} {f : I → E}
    (hv : Tendsto v atTop (𝓝 u))
    (he : ∀ i, Tendsto (fun n => e n i) atTop (𝓝 (f i))) :
    Tendsto (fun n => ∑ i, ⟪v n,e n i⟫ • e n i) atTop (𝓝 (∑ i, ⟪u,f i⟫ • f i)) := by
  exact tendsto_finsetSum _ fun i _ => (hv.inner (he i)).smul (he i)

#print axioms block_projection

/-- Conversion between normalized and unnormalized sums in (4.1).
The scalar n is the cardinality and D the unaveraged degree. -/
theorem average_degree (w : I → I → ℝ) (u D : I → ℝ)
    {n ε : ℝ} (hn : 0 < n) (he : 0 < ε) (hd : ∀ i, 0 ≤ D i) :
    let v := fun i => u i / √(D i/n)
    (∑ i, ∑ j, w i j * (v i-v j)^2)/(n^2*ε^2) =
      (∑ i, ∑ j, w i j * (u i/√(D i)-u j/√(D j))^2)/(n*ε^2) := by
  intro v
  have hv (i : I) : v i = √n * (u i/√(D i)) := by
    unfold v
    rw [Real.sqrt_div (hd i), div_div_eq_mul_div]
    ring
  have hs (i j : I) : w i j * (v i-v j)^2 =
      n * (w i j * (u i/√(D i)-u j/√(D j))^2) := by
    rw [hv, hv, ← mul_sub, mul_pow, sq_sqrt hn.le]
    ring
  simp_rw [hs, ← Finset.mul_sum]
  field_simp

#print axioms average_degree

-- claim: G6-t1-6@1
/-- Common-space model for the normalization argument on pp. 33–36.
Assume sequential convergence along all subsequences for the
varying changes of variables and their inverses. Transfer the
Γ lower bound, recovery sequences and precompactness. The degree
convergence and transport-space estimates are separate inputs. -/
theorem normalization {X : Type*} [TopologicalSpace X]
    {F : ℕ → X → ℝ≥0∞} {G : X → ℝ≥0∞}
    (A B : ℕ → X → X) (a b : X → X)
    (right : ∀ n x, A n (B n x) = x) (left : ∀ n x, B n (A n x) = x)
    (inv : ∀ x, b (a x) = x)
    (forward : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ u x, Tendsto u atTop (𝓝 x) →
      Tendsto (fun i => A (φ i) (u i)) atTop (𝓝 (a x)))
    (backward : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ u x, Tendsto u atTop (𝓝 x) →
      Tendsto (fun i => B (φ i) (u i)) atTop (𝓝 (b x)))
    (h : Limit F G) :
    Limit (fun n x => F n (A n x)) (fun x => G (a x)) ∧
      ∀ u : ℕ → X, Precompact (fun n => A n (u n)) → Precompact u := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro φ hm u x hu
    exact h.lower φ hm _ _ (forward φ hm u x hu)
  · intro x
    obtain ⟨u, hu, he⟩ := h.recovery (a x)
    have hv := backward id strictMono_id u _ hu
    rw [inv] at hv
    refine ⟨fun n => B n (u n), hv, ?_⟩
    simpa only [right] using he
  · intro u hu φ hφ
    obtain ⟨x, ψ, hψ, hv⟩ := hu φ hφ
    refine ⟨b x, ψ, hψ, ?_⟩
    have ht := backward (φ ∘ ψ) (hφ.comp hψ) _ _ hv
    simpa only [Function.comp_def, left] using ht

#print axioms normalization

end NonLocalLib.Application.G6Energies
