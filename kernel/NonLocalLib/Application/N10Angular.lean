module

public import NonLocalLib.Application.N10PowerLimits
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N10 · Directional second differences in the polar fractional operator

Use an angular probability with the second moments of the uniform
unit sphere. The paired difference is positive for concave fields.
Its quadratic term is the negative directional Hessian. Integrating
that term recovers the negative Laplacian divided by dimension.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N10.Power
open Set MeasureTheory Filter Topology

abbrev Point (n : ℕ) := Fin n → ℝ
abbrev Matrix (n : ℕ) := Fin n → Fin n → ℝ
variable {n : ℕ}

def quad (H : Matrix n) (z : Point n) := ∑ i, ∑ j, H i j * (z i * z j)
def trace (H : Matrix n) := ∑ i, H i i
def diff (u : Point n → ℝ) (x : Point n) (r : ℝ) (z : Point n) :=
  2*u x - u (x+r • z) - u (x-r • z)

structure Law (σ : Measure (Point n)) : Prop where
  positive : 0 < (n:ℝ)
  support : ∀ᵐ z ∂σ, ∑ i, z i ^ 2 = 1
  finite : ∀ i j, Integrable (fun z => z i * z j) σ
  moment : ∀ i j, (∫ z, z i * z j ∂σ) = if i = j then 1/(n:ℝ) else 0

variable {σ : Measure (Point n)}

lemma Law.quadratic (a : Law σ) (H : Matrix n) :
    Integrable (quad H) σ ∧ ∫ z, quad H z ∂σ = trace H / (n:ℝ) := by
  have cell (i j) (_ : j ∈ Finset.univ) :
      Integrable (fun z => H i j * (z i * z j)) σ := (a.finite i j).const_mul _
  have row (i) (_ : i ∈ Finset.univ) :
      Integrable (fun z => ∑ j, H i j * (z i * z j)) σ := integrable_finsetSum _ (cell i)
  refine ⟨integrable_finsetSum _ row,?_⟩
  unfold quad trace
  rw [integral_finsetSum _ row,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (cell i)]
  simp only [integral_const_mul,a.moment,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,
    ite_true,one_mul,div_eq_mul_inv]

/-- A C² path with a linear modulus for the second derivative at zero. -/
structure Along (p g q : ℝ → ℝ) (A L : ℝ) : Prop where
  init : p 0 = 0
  flat : g 0 = 0
  first : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt p (g t) t
  second : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt g (q t) t
  modulus : ∀ t ∈ Icc (0:ℝ) 1, |q t+2*A| ≤ L*t

lemma mvt {f g : ℝ → ℝ} {r : ℝ} (hr : r ∈ Ioc (0:ℝ) 1)
    (diff : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (g t) t) (z : f 0 = 0) :
    ∃ t ∈ Ioo 0 r, f r = g t * r := by
  have c : ContinuousOn f (Icc 0 r) :=
    fun t ht => (diff t ⟨ht.1,ht.2.trans hr.2⟩).continuousAt.continuousWithinAt
  obtain ⟨t,ht,w⟩ := exists_hasDerivAt_eq_slope f g hr.1 c
    (fun t ht => diff t ⟨ht.1.le,ht.2.le.trans hr.2⟩)
  rw [z,sub_zero,sub_zero] at w
  exact ⟨t,ht,((eq_div_iff hr.1.ne').mp w).symm⟩

theorem remainder {p g q : ℝ → ℝ} {A L r : ℝ}
    (a : Along p g q A L) (h : 0 ≤ L) (hr : r ∈ Ioc (0:ℝ) 1) :
    |p r + r^2*A| ≤ L*r^3 := by
  have d (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun s => p s+s^2*A) (g t+t*(2*A)) t := by
    convert (a.first t ht).add (((hasDerivAt_id' t).pow 2).mul_const A) using 1
    norm_num
    ring
  have e (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt (fun s => g s+s*(2*A)) (q t+2*A) t := by
    convert (a.second t ht).add ((hasDerivAt_id' t).mul_const (2*A)) using 1
    simp
  obtain ⟨t,ht,y⟩ := mvt hr d (by simp [a.init])
  obtain ⟨b,hb,z⟩ := mvt (show t ∈ Ioc (0:ℝ) 1 from ⟨ht.1,ht.2.le.trans hr.2⟩)
    e (by simp [a.flat])
  have p := a.modulus b ⟨hb.1.le,(hb.2.trans ht.2).le.trans hr.2⟩
  rw [y,z,abs_mul,abs_mul,abs_of_pos ht.1,abs_of_pos hr.1]
  have c : |q b+2*A| ≤ L*r := p.trans (mul_le_mul_of_nonneg_left (hb.2.trans ht.2).le h)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul c ht.2.le ht.1.le
    (mul_nonneg h hr.1.le)) hr.1.le).trans_eq (by ring)

end NonLocalLib.Application.N10.Power
