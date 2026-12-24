module

public import NonLocalLib.Application.M1GridConvolution
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-!
# M1 · Uniqueness and mass conservation on the physical grid

Du, Ju, Li and Qiao (2018), §4, equations (4.1) and (4.8),
Propositions 4.1 and 4.3, PDF pp. 8–11.

A positive denominator gives injectivity in Fourier coordinates.
Finite dimensionality then gives surjectivity on real grid functions.
The zero mode is exactly the sum of the physical nodal values.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.M1.Periodic
variable {M N : ℕ} [NeZero M] [NeZero N]

namespace Grid
variable (m : Grid M N) {τ θ ε A : ℝ}

def mass (x : Field M N) := m.area * ∑ i, x i

lemma conserved {x y w : Field M N} (h : y-x = τ • m.laplacian w) :
    m.mass y = m.mass x := by
  have e := congrArg (fun v => F v 0) h
  rw [F_sub,F_smul,F_laplacian,m.square_zero,F_zero y,F_zero x] at e
  simp only [neg_zero,Complex.ofReal_zero,zero_mul,mul_zero,sub_eq_zero] at e
  rw [mass,mass,Complex.ofReal_injective e]

def scaled (ε : ℝ) := ε ^ 2 • m.diffusion

def stiffness (ε A : ℝ) : Field M N →ₗ[ℝ] Field M N :=
  m.scaled ε + A • LinearMap.id

def implicitOp (θ τ ε A : ℝ) : Field M N →ₗ[ℝ] Field M N :=
  LinearMap.id - (τ*θ) • (m.laplacian.comp (m.stiffness ε A))

def semiImplicit (θ τ ε A : ℝ) (x g y : Field M N) : Prop :=
  y-x = τ • m.laplacian (θ • (m.stiffness ε A y) + g)

lemma F_stiffness (x : Field M N) (k : Site M N) :
    F (m.stiffness ε A x) k = ((ε^2 * m.eigenvalue k + A:ℝ):ℂ) * F x k := by
  change F (ε^2 • m.diffusion x + A • x) k = _
  rw [F_add,F_smul,F_smul,F_diffusion]
  push_cast
  ring

lemma F_implicitOp (x : Field M N) (k : Site M N) :
    F (m.implicitOp θ τ ε A x) k =
      ((1 + τ*m.square k*θ*(ε^2*m.eigenvalue k + A):ℝ):ℂ) * F x k := by
  change F (x - (τ*θ) • m.laplacian (m.stiffness ε A x)) k = _
  rw [F_sub,F_smul,F_laplacian,F_stiffness]
  push_cast
  ring

lemma implicit_injective (hθ : 0 ≤ θ) (ht : 0 < τ) (ha : 0 < A) :
    Function.Injective (m.implicitOp θ τ ε A) := by
  intro x y h
  apply F_injective
  funext k
  have e := congrArg (fun v => F v k) h
  rw [F_implicitOp,F_implicitOp] at e
  have hd : 0 < 1 + τ*m.square k*θ*(ε^2*m.eigenvalue k+A) := by
    have hw := m.square_nonneg k
    have hl := m.eigenvalue_nonneg k
    positivity
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hd.ne') e

lemma semiImplicit_iff (x g y : Field M N) :
    m.semiImplicit θ τ ε A x g y ↔
      m.implicitOp θ τ ε A y = x + τ • m.laplacian g := by
  change y-x = τ • m.laplacian (θ • m.stiffness ε A y + g) ↔
    y - (τ*θ) • m.laplacian (m.stiffness ε A y) = _
  rw [map_add,map_smul,smul_add,mul_smul,sub_eq_iff_eq_add,sub_eq_iff_eq_add]
  constructor <;> intro h <;> exact h.trans (by abel)

theorem unique_step (hθ : 0 ≤ θ) (ht : 0 < τ) (ha : 0 < A) (x g : Field M N) :
    ∃! y, m.semiImplicit θ τ ε A x g y := by
  have inj := m.implicit_injective (ε := ε) hθ ht ha
  have surj := LinearMap.injective_iff_surjective.mp inj
  obtain ⟨y,hy⟩ := surj (x + τ • m.laplacian g)
  exact ⟨y,(m.semiImplicit_iff x g y).mpr hy,fun z hz =>
    inj (((m.semiImplicit_iff x g z).mp hz).trans hy.symm)⟩

def explicit₁ (A : ℝ) (x : Field M N) : Field M N :=
  fun i => x i ^ 3 - (A+1) * x i

def explicit₂ (A : ℝ) (z x : Field M N) : Field M N :=
  fun i => (3*x i ^ 3 - z i ^ 3)/2 - (A+1) * ((3*x i-z i)/2)

/-- Equations (4.1a)–(4.1b). -/
def SSI1 (τ ε A : ℝ) (x y : Field M N) : Prop :=
  y-x = τ • m.laplacian (m.stiffness ε A y + explicit₁ A x)

/-- Equations (4.8a)–(4.8b), in chronological order z, x, y. -/
def SSI2 (τ ε A : ℝ) (z x y : Field M N) : Prop :=
  y-x = τ • m.laplacian
    (m.stiffness ε A ((3/4:ℝ) • y + (1/4:ℝ) • z) + explicit₂ A z x)

-- claim: M1-result-3@1
/-- Propositions 4.1 and 4.3 on the real grid. Solvability and mass
conservation do not require the energy stability hypotheses. -/
theorem bothSchemes (ht : 0 < τ) (ha : 0 < A) (ε : ℝ) (z x : Field M N) :
    (∃! y, m.SSI1 τ ε A x y) ∧ (∀ y, m.SSI1 τ ε A x y → m.mass y = m.mass x) ∧
    (∃! y, m.SSI2 τ ε A z x y) ∧ (∀ y, m.SSI2 τ ε A z x y → m.mass y = m.mass x) := by
  refine ⟨?_,fun _ h => m.conserved h,?_,fun _ h => m.conserved h⟩
  · simpa only [semiImplicit,SSI1,one_smul] using
      m.unique_step (ε := ε) zero_le_one ht ha x (explicit₁ A x)
  · simpa only [semiImplicit,SSI2,map_add,map_smul,add_assoc] using
      m.unique_step (ε := ε) (θ := 3/4) (by norm_num) ht ha x
        ((1/4:ℝ) • m.stiffness ε A z + explicit₂ A z x)

#print axioms conserved
#print axioms unique_step
#print axioms bothSchemes

end Grid
end NonLocalLib.Application.M1.Periodic
