module

public import NonLocalLib.Application.S15CartesianMatrix
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# S15 · Symmetric Taylor control for smooth Poisson extensions

Du, Tao, Tian and Yang, IMA J. Numer. Anal. 39 (2019), 607–625.
https://doi.org/10.1093/imanum/dry011

On any fixed outer box containing the full stencil, the fourth derivative
is bounded by compactness. The Taylor integral then yields a quartic
remainder for the centered second difference.
-/

@[expose] public section

noncomputable section
namespace NonLocalLib.Application.S15.Cartesian
open MeasureTheory Set NonLocalLib.Kernel NonLocalLib.Kernel.SymmetricMoments

variable {d N : ℕ} {h R M H A K : ℝ} {ρ : ℝ → ℝ} {S : Finset (Site d)}
variable {u : Site d → ℝ} {x z : Site d} {D : Set (Site d)} {B : ℝ}

/-- A fixed C⁴ extension on a neighborhood of the sampled points.
The norm on the Cartesian coordinates here is the maximum norm. -/
def SmoothAround (D : Set (Site d)) (K : ℝ) (u : Site d → ℝ) : Prop :=
  ∀ x ∈ D, ∀ z : Site d, ‖z‖ ≤ K → ContDiffAt ℝ 4 u (x+z)

def FourthBound (D : Set (Site d)) (K : ℝ) (u : Site d → ℝ) (B : ℝ) : Prop :=
  ∀ x ∈ D, ∀ z : Site d, ‖z‖ ≤ K → ‖iteratedFDeriv ℝ 4 u (x+z)‖ ≤ B

lemma SmoothAround.fourth_bound (hu : SmoothAround D K u) (hd : IsCompact D) :
    ∃ B : ℝ, 0 < B ∧ FourthBound D K u B := by
  let T := (fun y : Site d × Site d => y.1 + y.2) '' (D ×ˢ Metric.closedBall 0 K)
  have ht : IsCompact T := (hd.prod (isCompact_closedBall (0 : Site d) K)).image
    (continuous_fst.add continuous_snd)
  have hc : ContinuousOn (iteratedFDeriv ℝ 4 u) T := by
    rintro y ⟨⟨x,z⟩,⟨hx,hz⟩,rfl⟩
    have hz' : ‖z‖ ≤ K := by simpa [Metric.mem_closedBall] using hz
    exact ((hu x hx z hz').continuousAt_iteratedFDeriv (by norm_num)).continuousWithinAt
  obtain ⟨C,hC⟩ := ht.exists_bound_of_continuousOn hc
  refine ⟨max 1 C,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro x hx z hz
  apply le_trans _ (le_max_right _ _)
  exact hC _ ⟨(x,z),⟨hx,by simpa [Metric.mem_closedBall] using hz⟩,rfl⟩

def directional (n : ℕ) (u : Site d → ℝ) (x z : Site d) :=
  iteratedFDeriv ℝ n u x (fun _ => z)

lemma directional_neg (n : ℕ) (u : Site d → ℝ) (x z : Site d) :
    directional n u x (-z) = (-1 : ℝ)^n * directional n u x z := by
  simpa [directional,smul_eq_mul] using
    (iteratedFDeriv ℝ n u x).map_smul_univ (fun _ => (-1 : ℝ)) (fun _ => z)

def remainder (u : Site d → ℝ) (x z : Site d) : ℝ :=
  ∫ t in (0 : ℝ)..1, (1-t)^3 * directional 4 u (x + t • z) z

lemma segment_norm {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hz : ‖z‖ ≤ K) :
    ‖t • z‖ ≤ K := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans hz

lemma taylor_three (hu : SmoothAround D K u) (hx : x ∈ D) (hz : ‖z‖ ≤ K) :
    u (x+z) = u x + directional 1 u x z + directional 2 u x z / 2 +
      directional 3 u x z / 6 + remainder u x z / 6 := by
  have hp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ContDiffAt ℝ (3+1) u (x + t • z) := by
    norm_num
    exact hu x hx _ (segment_norm ht hz)
  have ht := map_add_eq_sum_add_integral_iteratedFDeriv (n := 3) hp
  rw [ht]
  unfold remainder directional
  norm_num [Finset.sum_range_succ, Nat.factorial, iteratedFDeriv_zero_apply, smul_eq_mul]
  ring

lemma remainder_bound (hb : FourthBound D K u B) (hx : x ∈ D) (hz : ‖z‖ ≤ K) :
    |remainder u x z| ≤ B * ‖z‖^4 := by
  rw [← Real.norm_eq_abs]
  have h (t : ℝ) (ht : t ∈ uIoc (0 : ℝ) 1) :
      ‖(1-t)^3 * directional 4 u (x + t • z) z‖ ≤ B * ‖z‖^4 := by
    rw [uIoc_of_le zero_le_one] at ht
    rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) 3)]
    apply le_trans (mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (sub_nonneg.mpr ht.2) (sub_le_self _ ht.1.le)))
    have hm := (iteratedFDeriv ℝ 4 u (x + t • z)).le_opNorm (fun _ => z)
    have h₁ := hb x hx _ (segment_norm ⟨ht.1.le,ht.2⟩ hz)
    simpa only [directional,Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
      hm.trans (mul_le_mul_of_nonneg_right h₁ (by positivity))
  simpa [remainder] using intervalIntegral.norm_integral_le_of_norm_le_const h

lemma norm_le_lengthSq (z : Site d) : ‖z‖^2 ≤ lengthSq z := by
  have hc : ‖z‖ ≤ Real.sqrt (lengthSq z) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro j
    exact (Real.le_sqrt (norm_nonneg _) (lengthSq_nonneg _)).mpr
      (by simpa using coord_sq_le z j)
  exact (pow_le_pow_left₀ (norm_nonneg _) hc 2).trans_eq (Real.sq_sqrt (lengthSq_nonneg _))

lemma symmetric_remainder (hu : SmoothAround D K u) (hb : FourthBound D K u B)
    (hB : 0 ≤ B) (hx : x ∈ D) (hz : ‖z‖ ≤ K) :
    |increment u x z - directional 2 u x z| ≤ B * lengthSq z ^ 2 := by
  have hn : ‖-z‖ ≤ K := (norm_neg _).le.trans hz
  have he : increment u x z - directional 2 u x z =
      (remainder u x z + remainder u x (-z))/6 := by
    rw [increment, sub_eq_add_neg x, taylor_three hu hx hz, taylor_three hu hx hn]
    simp only [directional_neg]
    ring
  have hp := remainder_bound hb hx hz
  have hm := remainder_bound hb hx hn
  rw [norm_neg] at hm
  have hq : ‖z‖^4 ≤ lengthSq z^2 := by
    simpa only [← pow_mul] using pow_le_pow_left₀ (sq_nonneg _) (norm_le_lengthSq z) 2
  rw [he,abs_div,abs_of_pos (by norm_num : (0:ℝ)<6)]
  have hsum := (abs_add_le _ _).trans (add_le_add hp hm)
  linarith only [hsum,mul_le_mul_of_nonneg_left hq hB,
    mul_nonneg hB (sq_nonneg (lengthSq z))]

def axial (i : Fin d) : Site d := Pi.single i 1

lemma axial_sum (z : Site d) : ∑ i, z i • axial i = z := by
  have h (i : Fin d) : z i • axial i = Pi.single i (z i) := by
    funext j
    by_cases hj : j = i <;> simp [axial, hj]
  simp_rw [h]
  exact Finset.univ_sum_single z

def hessian (u : Site d → ℝ) (x : Site d) (i j : Fin d) :=
  fderiv ℝ (fderiv ℝ u) x (axial i) (axial j)

def laplacian (u : Site d → ℝ) (x : Site d) := ∑ i, hessian u x i i

lemma second_directional (u : Site d → ℝ) (x z : Site d) :
    directional 2 u x z = quadratic (hessian u x) z := by
  rw [directional, iteratedFDeriv_two_apply]
  let A := fderiv ℝ (fderiv ℝ u) x
  have e₁ (L : Site d →L[ℝ] ℝ) : L z = ∑ j, z j * L (axial j) := by
    calc
      L z = L (∑ j, z j • axial j) := by rw [axial_sum]
      _ = _ := by simp only [map_sum,map_smul,smul_eq_mul]
  have e₂ (i : Fin d) : A z (axial i) = ∑ j, z j * A (axial j) (axial i) :=
    e₁ ((ContinuousLinearMap.apply ℝ ℝ (axial i)).comp A)
  change A z z = _
  rw [e₁]
  simp_rw [e₂, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change z j * (z i * hessian u x i j) = _
  ring

lemma second_trace (P : Profile d R ρ) (hh : 0 < h) (u : Site d → ℝ) (x : Site d) :
    (∑ p : Stencil d ⌈R/h⌉₊, weights (radial d R ρ) (basis h) (offset h) p *
      (-directional 2 u x (offset h p))) = -laplacian u x := by
  let M : Fin d → Fin d → ℝ := fun i j => hessian u x i j / 2
  have he := fullStencilExact hh P.horizon P.monotone P.nonnegative P.moment M x
  have ht := he.1.trans he.2
  have hm (z : Site d) : increment (quadratic M) x z = directional 2 u x z := by
    rw [increment,quadratic_pair,second_directional]
    simp [M,quadratic,mul_div_cancel₀,show (2 : ℝ) ≠ 0 by norm_num]
  have hhess : (2 : ℝ) * ∑ j, M j j = laplacian u x := by
    simp [laplacian, M, Finset.mul_sum,mul_div_cancel₀,show (2 : ℝ) ≠ 0 by norm_num]
  rw [discrete_eq P.horizon P.monotone P.nonnegative, Quadrature.eval, hhess] at ht
  simp only [hm] at ht
  simp only [mul_neg,Finset.sum_neg_distrib,ht]

#print axioms SmoothAround.fourth_bound
#print axioms symmetric_remainder
#print axioms second_trace

end NonLocalLib.Application.S15.Cartesian
