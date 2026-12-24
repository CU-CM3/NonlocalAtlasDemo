module

public import NonLocalLib.Kernel.EGHLevelIteration
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# E3 · Passing to limits and controlling local moments

Kuusi, Mingione and Sire, arXiv:1406.7432v1, pp. 6, 11–12, 26
and 37–38. The level estimates require a fixed interior margin.
-/

public section
namespace NonLocalLib.Application.E3Local
open MeasureTheory Filter Topology Real NonLocalLib.Kernel.LevelIteration
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

-- claim: E3-t1-1@1
/-- Fatou passage for one fixed admissible (h,q) in the SOLA
construction. Take ν equal to the pair measure with density
|x−y|^(−n−hq) off the diagonal. Transfer a uniform q-energy
bound to the pointwise limit. Construction of the approximants,
convergence of the weak equation and uniform bounds are inputs. -/
theorem limit_energy (ν : Measure (X × X)) (U : ℕ → X → ℝ) (u : X → ℝ)
    {q : ℝ} (hq : 0 < q)
    (hl : ∀ᵐ z ∂ν, Tendsto (fun n => U n z.1) atTop (𝓝 (u z.1)) ∧
      Tendsto (fun n => U n z.2) atTop (𝓝 (u z.2)))
    (hm : ∀ n, AEStronglyMeasurable (fun z => |U n z.1 - U n z.2| ^ q) ν)
    {C : ℝ≥0∞} (hc : C < ∞)
    (hb : ∀ n, (∫⁻ z, ‖(|U n z.1 - U n z.2| ^ q)‖ₑ ∂ν) ≤ C) :
    Integrable (fun z => |u z.1 - u z.2| ^ q) ν := by
  let G := fun (n : ℕ) (z : X × X) => |U n z.1 - U n z.2| ^ q
  have h : ∀ᵐ z ∂ν, Tendsto (fun n => G n z) atTop (𝓝 (|u z.1-u z.2| ^ q)) := by
    filter_upwards [hl] with z hz
    exact (hz.1.sub hz.2).abs.rpow_const (Or.inr hq.le)
  refine ⟨aestronglyMeasurable_of_tendsto_ae _ hm h, ?_⟩
  have h₀ : (∫⁻ z, ‖(|u z.1-u z.2| ^ q)‖ₑ ∂ν) ≤
      ∫⁻ z, liminf (fun n => ‖G n z‖ₑ) atTop ∂ν := by
    apply lintegral_mono_ae
    filter_upwards [h] with z hz
    exact hz.eNorm.liminf_eq.ge
  exact lt_of_le_of_lt ((h₀.trans (lintegral_liminf_le' (μ := ν)
    (f := fun n z => ‖G n z‖ₑ) (fun n => (hm n).aemeasurable.eNorm))).trans
      (liminf_le_of_frequently_le' (Eventually.of_forall hb).frequently)) hc

#print axioms limit_energy

theorem mean_mono {μ : Measure X} {p : ℝ} (hp : 0 < p)
    {f g : X → ℝ} (hf : ∀ x, 0 ≤ f x) (hle : ∀ x, f x ≤ g x)
    (hi : Integrable (fun x => g x ^ p) μ)
    (hm : AEStronglyMeasurable (fun x => f x ^ p) μ) :
    (∫ x, f x ^ p ∂μ) ^ p⁻¹ ≤ (∫ x, g x ^ p ∂μ) ^ p⁻¹ := by
  have h := fun x => rpow_le_rpow (hf x) (hle x) hp.le
  have hpos (x : X) := rpow_nonneg (hf x) p
  have hi' := hi.mono' hm (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hpos x)]
    exact h x)
  exact rpow_le_rpow (integral_nonneg hpos) (integral_mono hi' hi h) (inv_pos.mpr hp).le

-- claim: E3-t2-2@1
/-- Combine the one-sided bounds after freezing the kernel. Here
μ is normalized ball volume, and T is a common upper tail bound.
The p-moment of each sign is controlled by the absolute p-moment.
The one-sided estimates and their PDE hypotheses are separate. -/
theorem two_signs {μ : Measure X} {p C T : ℝ} (hp : 0 < p) (hc : 0 ≤ C)
    (u : X → ℝ) (x : X) (hi : Integrable (fun y => |u y| ^ p) μ)
    (one : ∀ v ∈ ({u, -u} : Set (X → ℝ)),
      AEStronglyMeasurable (fun y => max (v y) 0 ^ p) μ ∧
      v x ≤ C * (∫ y, max (v y) 0 ^ p ∂μ) ^ p⁻¹ + T) :
    |u x| ≤ C * (∫ y, |u y| ^ p ∂μ) ^ p⁻¹ + T := by
  have aux (v : X → ℝ) (h : v ∈ ({u, -u} : Set (X → ℝ))) (he : ∀ y, v y ≤ |u y|) :
      v x ≤ C * (∫ y, |u y| ^ p ∂μ) ^ p⁻¹ + T := by
    obtain ⟨hm, hv⟩ := one v h
    have b (y : X) : max (v y) 0 ≤ |u y| := max_le (he y) (abs_nonneg _)
    exact hv.trans (add_le_add_left
      (mul_le_mul_of_nonneg_left (mean_mono hp (fun y => le_max_right _ _) b hi hm) hc) T)
  exact abs_le.mpr ⟨neg_le.mp (aux (-u) (by simp) (fun _ => neg_le_abs _)),
    aux u (by simp) (fun _ => le_abs_self _)⟩

#print axioms two_signs

-- claim: E3-t2-3@1
/-- Nested-ball absorption followed by minimization over the constant
shift. Cost(k) records the mean deviation and tail of v−k.
The recurrence derived by interpolation and the initial oscillation
estimate are inputs. The bound is uniform in k for a fixed exponent. -/
theorem shifted {Y : ℝ → ℕ → ℝ} {cost : ℝ → ℝ} {M : ℝ → ℝ}
    {q b C A : ℝ} (hq : 0 ≤ q) (hq' : q < 1) (hb : 0 ≤ b)
    (hg : q*b < 1) (hc : 0 < C) (hcost : ∀ k, 0 ≤ cost k)
    (outer : ∀ k n, Y k n ≤ M k)
    (iter : ∀ k n, Y k n ≤ q * Y k (n+1) + (C*cost k)*b^n)
    (osc : ∀ k, A ≤ Y k 0) :
    A ≤ C * sInf (Set.range cost) / (1-q*b) := by
  have hp := sub_pos.mpr hg
  rw [le_div_iff₀ hp, mul_comm C, ← div_le_iff₀ hc]
  refine le_csInf (Set.range_nonempty cost) ?_
  rintro _ ⟨k,rfl⟩
  rw [div_le_iff₀ hc, mul_comm _ C]
  exact (le_div_iff₀ hp).mp
    ((osc k).trans (absorb (mul_nonneg hc.le (hcost k)) hb hq hq' hg (outer k) (iter k)))

#print axioms shifted

-- claim: E3-t7-1@1
/-- Recover the finite γ moment of a nonnegative variable from
dyadic shell masses with a stronger decay exponent. M is the moment
on the normalized ball, p the decay exponent and B the reference
height. This is conditional on a shell decomposition and decay with
a fixed interior margin. No uniform boundary statement is asserted. -/
theorem weak_moment {F D : ℕ → ℝ} {p γ B C M : ℝ} (_hg : 0 < γ)
    (hp : γ < p) (hb : 0 ≤ B) (_hc : 0 ≤ C)
    (decomp : Tendsto (fun n => ∑ k ∈ Finset.range n, F k) atTop (𝓝 M))
    (size : ∀ n, F n ≤ (B * (2:ℝ)^n)^γ * D n)
    (tail : ∀ n, D n ≤ C * ((2:ℝ)^(-p))^n) :
    M ≤ B^γ * C / (1 - (2:ℝ)^(γ-p)) := by
  have hq := rpow_lt_one_of_one_lt_of_neg (by norm_num : (1:ℝ) < 2) (sub_neg.mpr hp)
  have h0 : 0 ≤ (2:ℝ)^(γ-p) := by positivity
  have h := (hasSum_geometric_of_lt_one h0 hq).mul_left (B^γ * C)
  rw [div_eq_mul_inv]
  apply le_of_tendsto_of_tendsto decomp h.tendsto_sum_nat
  refine Eventually.of_forall fun n => Finset.sum_le_sum fun k _ => (size k).trans ?_
  refine (mul_le_mul_of_nonneg_left (tail k) (by positivity)).trans_eq ?_
  rw [mul_rpow hb (by positivity), ← rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
    mul_comm (k:ℝ), rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    sub_eq_add_neg γ p, rpow_add (by norm_num : (0:ℝ) < 2), mul_pow]
  ring

#print axioms weak_moment

end NonLocalLib.Application.E3Local
