module

public import NonLocalLib.Application.E7FifthSlice32
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E7 · Dissipation for every convex scalar law

Caffarelli and Vázquez, arXiv:1001.0410v2 (2010), pp. 9–12.
The correction (u+μ)H′(u)−H(u) is increasing for convex H.
Hence the transport and nonlocal diffusion terms combine into a
nonpositive contribution.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E7Fifth
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

namespace Entropy
open Dissipation E6Continue.Spectral E7Entropy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {a b c d k s r T t A B C L D M η δ μ α β : ℝ}
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {H h g W : ℝ → ℝ} {v A₀ J P : E → ℝ} {G : E → E} {w : Waves E}

def localCost (u : E → ℝ) (G : E → E) (g : ℝ → ℝ) :=
  ∫ x, g (u x) * ‖G x‖^2

def rate (u v : E → ℝ) (h : ℝ → ℝ) := ∫ x, h (u x)*v x

theorem Smooth.identity (hu : Smooth s δ μ B u v A₀ J P G w) (hh : Law B H h g) :
    rate u v h = -(δ * localCost u G g) -
      coefficient E (2-2*s) *
        (∫ p, jumpTest (Dissipation.order E s) u (correction μ H h) p ∂pairs E) := by
  have hi := test_int hu.meas hu.range hh.hcont hu.localInt
  have hj := test_int hu.meas hu.range hh.hcont hu.transportInt
  have hk := test_int hu.meas hu.range hh.continuous hu.pressureInt
  have hl : Integrable (fun x => ((u x+μ)*h (u x))*P x) :=
    test_int hu.meas hu.range
    ((continuousOn_id.add (continuousOn_const (c:=μ))).mul hh.hcont) hu.pressureInt
  have he : rate u v h = ∫ x, δ*(h (u x) * A₀ x) + h (u x) * J x -
      ((u x+μ)*h (u x))*P x := by
    apply integral_congr_ae
    filter_upwards [hu.evolution] with x hx
    rw [hx]
    ring
  rw [he,← hu.riesz _ _ (hh.corrected μ)]
  have h₁ : Integrable (fun x => δ*(h (u x) * A₀ x) + h (u x) * J x) :=
    (hi.const_mul δ).add hj
  have ht : (∫ x, correction μ H h (u x) * P x) =
      (∫ x, ((u x+μ)*h (u x))*P x) - ∫ x, H (u x)*P x := by
    simp_rw [correction,sub_mul]
    rw [integral_sub hl hk]
  rw [ht,integral_sub h₁ hl,integral_add (hi.const_mul δ) hj,integral_const_mul,
    hu.laplace h g ⟨hh.cont,hh.second⟩,hu.transport H h ⟨hh.hcont,hh.first⟩ hh.zero,
    localCost]
  ring

theorem Smooth.convex (hu : Smooth s δ μ B u v A₀ J P G w) (hs : Orders E s)
    (hd : 0 < δ) (hm : 0 < μ) (hh : Law B H h g)
    (hg : ∀ x ∈ Icc (0:ℝ) B, 0 ≤ g x) : rate u v h ≤ 0 := by
  have hl : 0 ≤ localCost u G g := integral_nonneg (fun x =>
    mul_nonneg (hg _ (hu.range x)) (sq_nonneg _))
  have hn := hh.monotone hm hg
  rw [hu.identity hh]
  apply sub_nonpos.mpr
  apply le_trans (neg_nonpos.mpr (mul_nonneg hd.le hl))
  apply mul_nonneg (coefficient_pos hs.power).le
  apply integral_nonneg
  intro p
  rw [jumpTest,mul_assoc]
  apply mul_nonneg (rad_nn _ _)
  rcases le_total (u p.1) (u p.2) with h|h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hn (hu.range _) (hu.range _) h))
      (sub_nonpos.mpr h)
  exact mul_nonneg (sub_nonneg.mpr (hn (hu.range _) (hu.range _) h)) (sub_nonneg.mpr h)

theorem Smooth.mass (hu : Smooth s δ μ B u v A₀ J P G w) : (∫ x, v x) = 0 := by
  have he := hu.identity (linear B)
  have h (x : ℝ) : correction μ id (fun _ => 1) x = μ := by simp [correction]
  simpa only [rate,one_mul,localCost,zero_mul,jumpTest,h,sub_self,mul_zero,
    integral_zero,neg_zero,sub_zero] using he

#print axioms Smooth.convex
#print axioms Smooth.mass

end Entropy

end NonLocalLib.Application.E7Fifth
