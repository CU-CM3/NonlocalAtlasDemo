module

public import NonLocalLib.Application.N11Ratio
public import NonLocalLib.Kernel.FiniteRayleigh
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# N11 — positive spectral endpoints and the actual ratio

The ratio used for (25)–(26) is a supremum over a real spectrum.
Here it is the largest eigenvalue divided by the smallest. The argument
for the row-scaled matrix uses similarity, without assuming symmetry
in the original Euclidean norm.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.N11.Critical.Triangulation

open MeasureTheory Real Filter Topology Metric Set Finset
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel.FiniteRayleigh

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Attains (A : Module.End ℝ E) : Prop :=
  ∃ a b : ℝ, 0 < a ∧ IsLeast (spectrum ℝ A) a ∧ IsGreatest (spectrum ℝ A) b ∧
    spectralRatio A = b / a

theorem attains_congr {A B : Module.End ℝ E}
    (h : spectrum ℝ A = spectrum ℝ B) (hB : Attains B) : Attains A := by
  unfold Attains spectralRatio at *
  rwa [h]

theorem ratio_extremes [FiniteDimensional ℝ E] {A : Module.End ℝ E} {a b : ℝ}
    (ha : a ∈ spectrum ℝ A) (hb : b ∈ spectrum ℝ A) (hp : 0 < a)
    (h : ∀ v : E, a * ‖v‖^2 ≤ ⟪A v,v⟫ ∧ ⟪A v,v⟫ ≤ b * ‖v‖^2) :
    IsLeast (spectrum ℝ A) a ∧ IsGreatest (spectrum ℝ A) b ∧ spectralRatio A = b / a := by
  have hi := contains h
  have hmax : IsGreatest {r : ℝ | ∃ x ∈ spectrum ℝ A, ∃ y ∈ spectrum ℝ A, r = x / y}
      (b/a) := by
    refine ⟨⟨b,hb,a,ha,rfl⟩,?_⟩
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact div_le_div₀ (hp.le.trans (hi hb).1) (hi hx).2 hp (hi hy).1
  exact ⟨⟨ha,fun _ hx => (hi hx).1⟩,⟨hb,fun _ hx => (hi hx).2⟩,hmax.csSup_eq⟩

theorem attains_of_interval [FiniteDimensional ℝ E] [Nontrivial E]
    {A : Module.End ℝ E} {l u : ℝ} (hA : A.IsSymmetric)
    (hl : 0 < l) (h : spectrum ℝ A ⊆ Icc l u) : Attains A := by
  obtain ⟨a,ha,b,hb,hv⟩ := attained hA
  have hp := hl.trans_le (h ha).1
  exact ⟨a,b,hp,ratio_extremes ha hb hp hv⟩

end

variable {d : ℕ} {ι : Type*} [Fintype ι] {t c : ℝ} {φ : ι → Space d → ℝ}

omit [Fintype ι] in
theorem entry_symm (i j : ι) : entry t c φ i j = entry t c φ j i := by
  unfold entry
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  unfold mixed
  rw [mul_comm]

theorem stiffness_symm : (stiffness t c φ).IsSymmetric := by
  intro v w
  rw [PiLp.inner_apply,PiLp.inner_apply]
  simp only [Real.inner_apply]
  change (∑ i, (∑ j, entry t c φ i j * v j) * w i) =
    ∑ i, v i * (∑ j, entry t c φ i j * w j)
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [entry_symm j i]
  ring

theorem scaled_symm : (symmetricStiffness t c φ).IsSymmetric := by
  intro v w
  simp only [symmetricStiffness,LinearMap.comp_apply]
  rw [symmetric_pair,stiffness_symm (inverseRoot t c φ v) (inverseRoot t c φ w),
    symmetric_pair v]

#print axioms ratio_extremes
#print axioms attains_of_interval
#print axioms stiffness_symm
#print axioms scaled_symm

end NonLocalLib.Application.N11.Critical.Triangulation
