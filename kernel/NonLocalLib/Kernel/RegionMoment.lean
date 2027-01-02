module

public import NonLocalLib.Kernel.RegionInterior
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Interior moment identity with a shrinking support

Testing a first derivative against xᵢ f yields twice the same mixed
term. Cauchy–Schwarz then bounds the L² norm by twice the support radius
times the gradient norm. The domain itself stays fixed.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.RegionField

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open Function

open NonLocalLib.Kernel ConservedPhase RadialMass

variable {d : ℕ}

open scoped ContDiff

variable {D : Region d}

namespace Interior

variable (f : Interior D)

def coord (i : Fin d) := innerSL ℝ (dir i)
def weighted (i : Fin d) : Interior D where
  fn := fun x => coord i x * f.fn x
  smooth := (coord i).contDiff.mul f.smooth
  compact := f.compact.mul_left
  inside := tsupport_mul_subset_right.trans f.inside

theorem product (i : Fin d) (x : Ambient d) :
    ((f.weighted i).diff i).fn x = f.fn x + coord i x * (f.diff i).fn x := by
  have he := (coord i).hasFDerivAt (x := x) |>.mul (f.order.differentiable one_ne_zero x).hasFDerivAt
  change fderiv ℝ (⇑(coord i) * f.fn) x (dir i) = f.fn x + coord i x * fderiv ℝ f.fn x (dir i)
  have hz : coord i (dir i) = 1 := by simp [coord,dir]
  rw [he.fderiv]
  simp [hz,add_comm]

theorem decomposition (i : Fin d) :
    ((f.weighted i).diff i).field = f.field + ((f.diff i).weighted i).field := by
  apply Lp.ext
  filter_upwards [((f.weighted i).diff i).ae,f.ae,((f.diff i).weighted i).ae,
    Lp.coeFn_add f.field ((f.diff i).weighted i).field] with x h₁ h₂ h₃ h₄
  rw [h₁,h₄,Pi.add_apply,h₂,h₃]
  exact f.product i x

theorem interchange (i : Fin d) :
    ⟪f.field,((f.diff i).weighted i).field⟫ = ⟪(f.diff i).field,(f.weighted i).field⟫ := by
  rw [pair_integral f.ae ((f.diff i).weighted i).ae f.inside,
    pair_integral (f.diff i).ae (f.weighted i).ae (f.diff i).inside]
  congr 1
  funext x
  simp only [weighted]
  ring

theorem moment (i : Fin d) :
    ‖f.field‖^2 = -2 * ⟪(f.diff i).field,(f.weighted i).field⟫ := by
  have he := f.grad i _ _ ((f.weighted i).probe i)
  change ⟪f.field,((f.weighted i).diff i).field⟫ =
    -⟪(f.diff i).field,(f.weighted i).field⟫ at he
  rw [decomposition,inner_add_right,real_inner_self_eq_norm_sq,interchange] at he
  linarith

theorem weighted_le (i : Fin d) {r : ℝ} (hs : tsupport f.fn ⊆ closedBall 0 r) :
    ‖(f.weighted i).field‖ ≤ r * ‖f.field‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [(f.weighted i).ae,f.ae] with x hx hy
  rw [hx,hy]
  change ‖coord i x * f.fn x‖ ≤ _
  rw [norm_mul]
  by_cases hz : f.fn x = 0
  · simp [hz]
  have hb : ‖x‖ ≤ r := by simpa using hs (subset_tsupport _ hz)
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  change ‖⟪dir i,x⟫‖ ≤ r
  exact (norm_inner_le_norm _ _).trans (by simpa [dir] using hb)

theorem localized (i : Fin d) {r : ℝ}
    (hs : tsupport f.fn ⊆ closedBall 0 r) (hf : 0 < ‖f.field‖) :
    ‖f.field‖ ≤ 2*r * ‖f.vector‖ := by
  have hd : ‖(f.diff i).field‖ ≤ ‖f.vector‖ := PiLp.norm_apply_le f.vector i
  have hb := (abs_real_inner_le_norm (f.diff i).field (f.weighted i).field).trans
    (mul_le_mul hd (f.weighted_le i hs) (norm_nonneg _) (norm_nonneg _))
  apply le_of_mul_le_mul_right _ hf
  linarith only [f.moment i, (abs_le.mp hb).1]

end Interior

end NonLocalLib.Kernel.RegionField
