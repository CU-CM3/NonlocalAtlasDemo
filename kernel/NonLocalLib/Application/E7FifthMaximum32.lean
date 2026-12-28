module

public import NonLocalLib.Application.E7FifthTime32
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E7 · Mass and the sharp upper bound on a time strip

Caffarelli and Vázquez, arXiv:1001.0410v2 (2010), pp. 9–12.
The test H(z)=z conserves mass. Testing the cubic positive part
above the initial height eliminates every upper excursion.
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

variable {V : ℝ → E → ℝ} {G₀ : ℝ → E → E} {W₀ : ℝ → Waves E}

structure Strip (s δ μ T B : ℝ) (U V : ℝ → E → ℝ) (G₀ : ℝ → E → E)
    (W₀ : ℝ → Waves E) : Prop where
  path : Path T B U V
  gradient : Measurable (Function.uncurry G₀)
  smooth : ∀ᵐ t ∂clock T, ∃ A₀ J P, Smooth s δ μ B (U t) (V t) A₀ J P (G₀ t) (W₀ t)

theorem Strip.mass (hu : Strip s δ μ T B U V G₀ W₀) :
    (∫ x, U T x) = ∫ x, U 0 x := by
  apply sub_eq_zero.mp
  have he := hu.path.change (linear B)
  simp only [id_eq] at he
  rw [← he]
  apply integral_eq_zero_of_ae
  filter_upwards [hu.smooth] with t ht
  obtain ⟨_,_,_,h⟩ := ht
  simpa only [rate,one_mul,Pi.zero_apply] using h.mass

theorem Strip.le (hu : Strip s δ μ T B U V G₀ W₀) (hs : Orders E s)
    (hd : 0 < δ) (hm : 0 < μ) (hh : Law B H h g)
    (hg : ∀ x ∈ Icc (0:ℝ) B, 0 ≤ g x) :
    (∫ x, H (U T x)) ≤ ∫ x, H (U 0 x) := by
  rw [← sub_nonpos,← hu.path.change hh]
  apply integral_nonpos_of_ae
  filter_upwards [hu.smooth] with t ht
  obtain ⟨_,_,_,h⟩ := ht
  exact h.convex hs hd hm hh hg

theorem Strip.maximum (hu : Strip s δ μ T B U V G₀ W₀) (hs : Orders E s)
    (hd : 0 < δ) (hm : 0 < μ) (hL : 0 ≤ L) (h₀ : ∀ᵐ x, U 0 x ≤ L) :
    ∀ᵐ x, U T x ≤ L := by
  have h := peak B hL
  have he := hu.le hs hd hm h (fun x _ =>
    mul_nonneg (by norm_num) (le_max_right _ _))
  have hz : (∫ x, cap L (U 0 x)) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [h₀] with x hx
    simp [cap,excess,max_eq_right (sub_nonpos.mpr hx)]
  have hn : 0 ≤ (fun x => cap L (U T x)) := fun _ => pow_nonneg (le_max_right _ _) _
  have hi := hu.path.endpoint h ⟨hu.path.length.le,le_rfl⟩
  have hh := (integral_eq_zero_iff_of_nonneg hn hi).mp
    (le_antisymm (he.trans_eq hz) (integral_nonneg hn))
  filter_upwards [hh] with x hx
  by_contra h'
  have hy : 0 < cap L (U T x) :=
    pow_pos (lt_of_lt_of_le (sub_pos.mpr (not_le.mp h')) (le_max_left _ _)) _
  exact hy.ne' hx

#print axioms Strip.mass
#print axioms Strip.maximum

end Entropy

end NonLocalLib.Application.E7Fifth
