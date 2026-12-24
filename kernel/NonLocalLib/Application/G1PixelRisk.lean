module

public import NonLocalLib.Application.G1
public import NonLocalLib.Application.G1Pixels
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Ring

/-!
# G1 · Oracle risk in pixel space

Buades, Coll and Morel (2005), pp. 503–505. The dot products
and inverse expansion use the same family as in (3.1). An arbitrary
rescaling of an orthogonal basis need not satisfy that identity.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G1PixelRisk
open Finset MeasureTheory ProbabilityTheory NonLocalLib.Application.G1
open scoped ProbabilityTheory

variable {Ω I X : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [Fintype I] [Fintype X]

def coord (g : I → X → ℝ) (u : X → ℝ) (j : I) := ∑ x, g j x * u x

def energy (v : X → ℝ) := ∑ x, (v x)^2

def risk (P : Measure Ω) (g : I → X → ℝ) (u : X → ℝ) (N : X → Ω → ℝ) (b : I → ℝ) :=
  ∫ ω, energy (u - synthesis g (fun j => b j * coord g (fun x => u x + N x ω) j)) ∂P

theorem coord_sum (g : I → X → ℝ)
    (orth : ∀ i j, i ≠ j → coord g (g j) i = 0) (a : I → ℝ) (i : I) :
    coord g (synthesis g a) i = a i * energy (g i) := by
  classical
  simp only [coord, synthesis, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
  rw [sum_comm]
  rw [sum_eq_single_of_mem i (mem_univ i)]
  · unfold energy
    rw [mul_sum]
    exact sum_congr rfl (fun x _ => by ring)
  intro j _ ne
  calc
    _ = a j * coord g (g j) i := by
      unfold coord
      rw [mul_sum]
      exact sum_congr rfl (fun x _ => by ring)
    _ = 0 := by rw [orth i j ne.symm, mul_zero]

theorem pixel_energy (g : I → X → ℝ)
    (orth : ∀ i j, i ≠ j → coord g (g j) i = 0) (a : I → ℝ) :
    energy (synthesis g a) = ∑ i, energy (g i) * (a i)^2 := by
  calc
    _ = ∑ x, ∑ i, a i * (g i x * synthesis g a x) := by
      unfold energy
      refine sum_congr rfl fun x _ => ?_
      simp only [← mul_assoc, ← sum_mul]
      have eq : ∑ i, a i * g i x = synthesis g a x := by
        simp only [synthesis, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [eq, sq]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [← mul_sum]
      change a i * coord g (synthesis g a) i = _
      rw [coord_sum g orth]
      ring

omit [IsProbabilityMeasure P] [Fintype I] in
theorem projection_L2 (g : I → X → ℝ) (N : X → Ω → ℝ)
    (hn : ∀ x, MemLp (N x) 2 P) (i : I) :
    MemLp (fun ω => coord g (fun x => N x ω) i) 2 P :=
  memLp_finsetSum (f := fun x ω => g i x * N x ω) univ fun x _ => (hn x).const_mul _

theorem pixel_risk (g : I → X → ℝ) (u : X → ℝ) (N : X → Ω → ℝ)
    (orth : ∀ i j, i ≠ j → coord g (g j) i = 0)
    (reconstruct : synthesis g (coord g u) = u)
    (hn : ∀ x, MemLp (N x) 2 P) (b : I → ℝ) :
    risk P g u N b = diagonal P (coord g u) (fun i => energy (g i))
      (fun i ω => coord g (fun x => N x ω) i) b := by
  let d := fun i ω => coord g u i -
    b i * (coord g u i + coord g (fun x => N x ω) i)
  have md (i : I) : MemLp (d i) 2 P :=
    (memLp_const _).sub (((memLp_const _).add (projection_L2 g N hn i)).const_mul _)
  have err (ω : Ω) :
      u - synthesis g (fun i => b i * coord g (fun x => u x + N x ω) i)
        = synthesis g (fun i => d i ω) := by
    conv_lhs => lhs; rw [← reconstruct]
    simp only [synthesis, ← sum_sub_distrib, d, sub_smul, coord, mul_add, sum_add_distrib]
  unfold risk
  simp_rw [err, pixel_energy g orth]
  rw [integral_finsetSum univ (fun i _ => (md i).integrable_sq.const_mul (energy (g i)))]
  unfold diagonal
  exact sum_congr rfl fun i _ => integral_const_mul _ _

-- claim: G1-t3-2@2
/-- Theorem 3.2, equations (3.1) and (3.5)–(3.7). Compute the risk
of the oracle at image level and minimize it over all diagonal filters.
The noise assumptions are on the pixels. The transform uses the paper's
dot products and inverse expansion. Totalized division chooses zero
when the risk is independent of the multiplier in a null coordinate. -/
theorem oracle (g : I → X → ℝ) (u : X → ℝ) (N : X → Ω → ℝ) (σ : ℝ)
    (orth : ∀ i j, i ≠ j → coord g (g j) i = 0)
    (basis : ∀ v, synthesis g (coord g v) = v)
    (hn : ∀ x, MemLp (N x) 2 P)
    (ind : Set.Pairwise (Set.univ : Set X) fun x y => IndepFun (N x) (N y) P)
    (center : ∀ x, P[N x] = 0) (var : ∀ x, Var[N x;P] = σ^2) :
    let opt := fun i => (coord g u i)^2 / ((coord g u i)^2 + energy (g i) * σ^2)
    risk P g u N opt =
      ∑ i, (energy (g i))^2 * (coord g u i)^2 * σ^2 /
          ((coord g u i)^2 + energy (g i) * σ^2) ∧
      ∀ b, risk P g u N opt ≤ risk P g u N b := by
  intro opt
  let noise := fun i ω => coord g (fun x => N x ω) i
  have zero (i : I) : P[noise i] = 0 := by
    unfold noise coord
    rw [integral_finsetSum univ (fun x _ => ((hn x).integrable one_le_two).const_mul (g i x))]
    exact sum_eq_zero fun x _ => by rw [integral_const_mul, center, mul_zero]
  have hv (i : I) : Var[noise i;P] = energy (g i) * σ^2 := by
    have pair : Set.Pairwise (↑(univ : Finset X) : Set X)
        fun x y => IndepFun (N x) (N y) P := by simpa using ind
    have eq := G1Pixels.pixel_variance (g i) (fun x _ => hn x) pair (fun x _ => var x)
    have same : noise i = ∑ x, fun ω => g i x * N x ω := by
      funext ω
      simp only [noise, coord, Finset.sum_apply]
    rw [same]
    exact eq
  simp_rw [pixel_risk g u N orth (basis u) hn]
  exact wiener (coord g u) (fun i => energy (g i))
    (fun _ => sum_nonneg fun _ _ => sq_nonneg _) σ noise (projection_L2 g N hn) zero hv

#print axioms oracle

end NonLocalLib.Application.G1PixelRisk
