module

public import NonLocalLib.Application.M5Rectangle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# M5 · Absolute control of the signed trapezoidal convolution

Bates, Brown and Han (2009), equations (8)–(14), PDF pp. 2–3.
https://www.math.ualberta.ca/ijnam/Volume-6-2009/No-1-09/2009-01-03.pdf

A product of endpoint half-weights yields the half-weight on edges
and the quarter-weight at corners. Continuity on the offset rectangle
bounds the sum of absolute row entries independently of the grid.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.M5
open NonLocalLib.Kernel Set
namespace Rectangle

def endpoint {M : ℕ} (i : Fin (M+1)) : ℝ :=
  if i = 0 ∨ i = Fin.last M then 1 / 2 else 1

lemma endpoint_pos {M : ℕ} (i : Fin (M+1)) : 0 < endpoint i := by
  unfold endpoint
  split <;> norm_num

lemma sum_endpoint {M : ℕ} (h : 0 < M) : ∑ i : Fin (M+1), endpoint i = M := by
  have hn : (0 : Fin (M+1)) ≠ Fin.last M := by
    intro he
    have e := congrArg Fin.val he
    exact h.ne e
  have eq (i : Fin (M+1)) : endpoint i =
      1 - (if i = 0 then (1/2:ℝ) else 0) - (if i = Fin.last M then (1/2:ℝ) else 0) := by
    by_cases h₀ : i = 0
    · subst i
      norm_num [endpoint,hn]
    by_cases h₁ : i = Fin.last M
    · norm_num [endpoint,h₀,h₁,hn.symm]
    · simp [endpoint,h₀,h₁]
  simp_rw [eq]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  simp
  ring

variable (m : Rectangle)

def areaWeight (j : m.Node) : ℝ := m.dx * m.dy * (endpoint j.1 * endpoint j.2)

lemma areaWeight_pos (j : m.Node) : 0 < m.areaWeight j :=
  mul_pos (mul_pos m.dx_pos m.dy_pos) (mul_pos (endpoint_pos j.1) (endpoint_pos j.2))

theorem sum_areaWeight : ∑ j, m.areaWeight j = 4 * m.L * m.W := by
  unfold areaWeight
  rw [← Finset.mul_sum, Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, sum_endpoint m.horizontal, sum_endpoint m.vertical]
  unfold dx dy
  have hx : (m.M:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.horizontal.ne'
  have hy : (m.N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.vertical.ne'
  field_simp
  ring

variable (J : Point → ℝ)

def row (i j : m.Node) := m.areaWeight j * J (m.point j - m.point i)

def convolution (x : m.State) (i : m.Node) := ∑ j, m.row J i j * x j

def interaction (x : m.State) (i : m.Node) :=
  m.convolution J x i - m.convolution J (fun _ => 1) i * x i

lemma interaction_eq : m.interaction J = FiniteDiffusion.diffusion (m.row J) := by
  funext x i
  simp only [interaction, convolution, FiniteDiffusion.diffusion, mul_one, Finset.sum_mul,
    mul_sub, Finset.sum_sub_distrib]

def kernelBound := 4 * m.L * m.W * amplitude m.offsets J

theorem row_bound (hJ : ContinuousOn J m.offsets) (i : m.Node) :
    Quadrature.variation Finset.univ (m.row J i) ≤ m.kernelBound J := by
  rw [kernelBound, ← m.sum_areaWeight, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [row, abs_mul, abs_of_pos (m.areaWeight_pos j)]
  exact mul_le_mul_of_nonneg_left
    (le_amplitude (isCompact_Icc.prod isCompact_Icc) hJ (m.delta_mem i j))
    (m.areaWeight_pos j).le

lemma kernelBound_nonneg (hJ : ContinuousOn J m.offsets) : 0 ≤ m.kernelBound J :=
  (Quadrature.variation_nonneg _ _).trans (m.row_bound J hJ (0,0))

#print axioms sum_areaWeight
#print axioms interaction_eq
#print axioms row_bound

end Rectangle
end NonLocalLib.Application.M5
