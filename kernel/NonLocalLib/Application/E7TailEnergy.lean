module

public import NonLocalLib.Application.E7FifthShear41
public import NonLocalLib.Application.E7TailCurrent
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E7 · The difference quotient budget on a time interval
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.E7Fifth.Viscous
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {a b c d k s r T t A B C L D M η δ μ α β : ℝ}
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {q h w v n g Q P F ρ ε m B₀ : ℝ} {ℓ : StrongDual ℝ E}

variable {G V Z J : E → E} {f p : E → ℝ} {W H : ℝ → E → ℝ}
    {Gw Zw Jw : ℝ → E → E}

open Dissipation
variable {l D₀ : ℝ}

def jumpSquare (α : ℝ) (u : E → ℝ) (y x : E) :=
  radial α y * (u (x+y) - u x)^2

def jumpCost (α : ℝ) (u : E → ℝ) (y : E) := ∫ x, jumpSquare α u y x

def jumpTotal (α : ℝ) (u : E → ℝ) := ∫ y, jumpCost α u y

def BondEnergy (α : ℝ) (u : E → ℝ) :=
  Integrable (Function.uncurry (jumpSquare α u)) (volume.prod volume)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
omit [InnerProductSpace ℝ E] in
theorem jump_pos (α : ℝ) (u : E → ℝ) (y x : E) :
    0 ≤ jumpSquare α u y x := by unfold jumpSquare radial; positivity

omit [Nontrivial E] in
theorem BondEnergy.integrable (h : BondEnergy α u) : Integrable (jumpCost α u) :=
  Integrable.integral_prod_left h

omit [Nontrivial E] in
theorem jump_nonneg (α : ℝ) (u : E → ℝ) (y : E) : 0 ≤ jumpCost α u y :=
  integral_nonneg (jump_pos _ _ y)

omit [Nontrivial E] in
theorem bond_of_double (h : Integrable (diff b u) (pairs E)) :
    BondEnergy (b+2) u ∧ jumpTotal (b+2) u = diss b u := by
  have hT : MeasurePreserving (shear E) (pairs E) (pairs E) :=
    measurePreserving_add_prod volume volume
  have heq : diff b u ∘ shear E = Function.uncurry (jumpSquare (b+2) u) := by
    funext p
    rcases p with ⟨y,x⟩
    change radial (b+2) (y+x-x)*(u (y+x)-u x)^2 = _
    rw [add_sub_cancel_right,add_comm y x]
    rfl
  have hw := (hT.integrable_comp_emb (shear E).measurableEmbedding).mpr h
  rw [heq] at hw
  refine ⟨hw,?_⟩
  rw [diss,← hT.integral_comp (shear E).measurableEmbedding]
  change _ = ∫ p, (diff b u ∘ shear E) p ∂pairs E
  rw [heq,integral_prod _ hw]
  rfl

#print axioms jump_pos
#print axioms BondEnergy.integrable
#print axioms jump_nonneg
#print axioms bond_of_double

end NonLocalLib.Application.E7Fifth.Viscous

namespace NonLocalLib.Application.E7Fifth.Viscous
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {a b c d k s r T t A B C L D M η δ μ α β q h w v n g Q P F ρ ε m B₀ : ℝ}

variable {i j : ℝ}

theorem split_square (hl : 0 < L) (b t : ℝ) :
    c * b * t ≤ L*b^2 + (c^2/L)*t^2 := by
  apply le_of_mul_le_mul_left _ hl
  field_simp
  linarith only [sq_nonneg (L*b-c*t),sq_nonneg (L*b),sq_nonneg (c*t)]

theorem double_square (hl : 0 < L) (b i j w : ℝ) :
    c * b * (i-j) ≤ L*b^2 + (c^2/L)*((i-w)^2+(j-w)^2) := by
  apply le_of_mul_le_mul_left _ hl
  field_simp
  linarith only [sq_nonneg (L*b-c*(i-w)),sq_nonneg (L*b+c*(j-w)),
    sq_nonneg (c*(i-w)),sq_nonneg (c*(j-w))]

theorem outer_square (hl : 0 < L) (hc : 0 < c) (ht : 0 ≤ t) (hd : |d| ≤ v*w)
    (i j : ℝ) :
    t*(c*d*(i-j)) ≤ (L*v^2+(c^2/L)*(t*w)^2) * (|i|+|j|)
      := by
  have he := le_trans (le_abs_self (d*(i-j)))
    (by rw [abs_mul]; exact mul_le_mul hd (abs_sub _ _) (abs_nonneg _) (le_trans (abs_nonneg d) hd) :
       |d*(i-j)| ≤ v*w * (|i|+|j|))
  have hh := mul_le_mul_of_nonneg_left he (mul_nonneg ht hc.le)
  have hz := mul_le_mul_of_nonneg_right (split_square (c:=c) hl v (t*w))
    (add_nonneg (abs_nonneg i) (abs_nonneg j))
  linarith only [hh,hz]

#print axioms split_square
#print axioms double_square
#print axioms outer_square

end NonLocalLib.Application.E7Fifth.Viscous

namespace NonLocalLib.Application.E7Fifth.Viscous
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {a b c d k s r T t A B C L D M η δ μ α β : ℝ}
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {q h w v n g Q P F ρ ε m B₀ : ℝ} {ℓ : StrongDual ℝ E}

variable {G V Z J : E → E} {f p : E → ℝ} {W H : ℝ → E → ℝ}
    {Gw Zw Jw : ℝ → E → E}

open Dissipation
variable {l D₀ : ℝ}

def loadPair (V : E → E) (u : E → ℝ) (y x : E) :=
  ‖V x‖^2 * (|u (x+y)| + |u (x-y)|)

def spread (V : E → E) (u : E → ℝ) (y : E) := ∫ x, loadPair V u y x

omit [Nontrivial E] in
theorem Raw.abs_mass (hu : Raw L M u) : (∫ x, |u x|) ≤ M := by
  apply le_trans _ hu.mass
  exact le_of_eq (integral_congr_ae (hu.bounds.mono fun _ hx => abs_of_nonneg hx.1))

omit [Nontrivial E] in
theorem load_pair_eq (hu : Integrable u) (V : E → E) (x : E) :
    (∫ y, loadPair V u y x) = ‖V x‖^2 * (2 * ∫ z, |u z|) := by
  unfold loadPair
  rw [integral_const_mul,integral_add (hu.abs.comp_add_left x) (hu.abs.comp_sub_left x),
    integral_add_left_eq_self (fun z => |u z|),integral_sub_left_eq_self (fun z => |u z|),two_mul]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
omit [InnerProductSpace ℝ E] in
theorem compact_square (hc : HasCompactSupport V) :
    HasCompactSupport (fun x => ‖V x‖^2) := by
  simp_rw [sq]
  exact hc.norm.mul_right

omit [Nontrivial E] in
theorem spread_total (hu : Raw L M u) (hv : Continuous V) (hc : HasCompactSupport V) :
    Integrable (spread V u) ∧
    (∫ y, spread V u y) ≤ (∫ x, ‖V x‖^2) * (2*M) := by
  let f := fun p : E × E => loadPair V u p.2 p.1
  have hw : Integrable (fun x => ‖V x‖^2) :=
    (hv.norm.pow 2).integrable_of_hasCompactSupport (compact_square hc)
  have hm : Measurable f := by
    have h := hu.meas
    unfold f loadPair
    fun_prop
  have hi : Integrable f (volume.prod volume) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall fun x => ((hu.int.abs.comp_add_left x).add
        (hu.int.abs.comp_sub_left x)).const_mul (‖V x‖^2),?_⟩
    apply (hw.mul_const (2*∫ z, |u z|)).congr
    apply Eventually.of_forall
    intro x
    dsimp only [f]
    have hn (y : E) : 0 ≤ loadPair V u y x := by unfold loadPair; positivity
    simp_rw [Real.norm_of_nonneg (hn _)]
    exact (load_pair_eq hu.int V x).symm
  refine ⟨hi.integral_prod_right,?_⟩
  change (∫ y, ∫ x, f (x,y)) ≤ _
  rw [← integral_prod_symm _ hi, integral_prod _ hi]
  dsimp only [f]
  simp_rw [load_pair_eq hu.int]
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_left (by linarith only [hu.abs_mass])
    (integral_nonneg fun _ => sq_nonneg _)

#print axioms Raw.abs_mass
#print axioms load_pair_eq
#print axioms compact_square
#print axioms spread_total

end NonLocalLib.Application.E7Fifth.Viscous

namespace NonLocalLib.Application.E7Fifth.Viscous
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {a b c d k s r T t A B C L D M η δ μ α β : ℝ}
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {q h w v n g Q P F ρ ε m B₀ : ℝ} {ℓ : StrongDual ℝ E}

variable {G V Z J : E → E} {f p : E → ℝ} {W H : ℝ → E → ℝ}
    {Gw Zw Jw : ℝ → E → E}

open Dissipation
variable {l D₀ : ℝ}

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
omit [InnerProductSpace ℝ E] in
theorem outer_gain (hy : 1 ≤ ‖y‖) (α : ℝ) :
    gain (2*α) (2*α-2) y = (radial α y * ‖y‖)^2 := by
  have hp : 0 < ‖y‖ := lt_of_lt_of_le zero_lt_one hy
  rw [gain,min_eq_right hy,one_rpow,mul_one,radial,radial,mul_pow,
    show -(2*α-2) = -α*2+2 by ring,Real.rpow_add hp,
    Real.rpow_two,Real.rpow_mul (norm_nonneg y),Real.rpow_two]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem inner_gain (hl : 0 < l) (hy : ‖y‖ ≤ 1) (α c : ℝ)
    (V : E → E) (u : E → ℝ) (x : E) :
    radial α y * (c*⟪V x,y⟫*(u (x+y)-u (x-y))) ≤
      l * gain 2 α y * ‖V x‖^2 + (c^2/l) * (jumpSquare α u y x + jumpSquare α u (-y) x) := by
  have ht : 0 ≤ radial α y := by unfold radial; positivity
  have h₁ := double_square (c:=c) hl ⟪V x,y⟫ (u (x+y)) (u (x-y)) (u x)
  have h₂ := sq_le_sq.mpr ((abs_real_inner_le_norm (V x) y).trans (le_abs_self _))
  rw [mul_pow] at h₂
  rw [gain,min_eq_left hy,Real.rpow_two,jumpSquare,jumpSquare,← sub_eq_add_neg,
    show radial α (-y) = radial α y by simp [radial]]
  linarith only [mul_le_mul_of_nonneg_left h₁ ht,
    mul_le_mul_of_nonneg_left h₂ (mul_nonneg hl.le ht)]

#print axioms outer_gain
#print axioms inner_gain

end NonLocalLib.Application.E7Fifth.Viscous

namespace NonLocalLib.Application.E7Fifth.Viscous
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {a b c d k s r T t A B C L D M η δ μ α β : ℝ}
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {q h w v n g Q P F ρ ε m B₀ : ℝ} {ℓ : StrongDual ℝ E}

variable {G V Z J : E → E} {f p : E → ℝ} {W H : ℝ → E → ℝ}
    {Gw Zw Jw : ℝ → E → E}

open Dissipation
variable {l D₀ : ℝ}

def major (l α c : ℝ) (V : E → E) (u : E → ℝ) (y x : E) :=
  l * (gain 2 α y * ‖V x‖^2 + loadPair V u y x) +
    (c^2/l) * ((jumpSquare α u y x + jumpSquare α u (-y) x) +
      gain (2*α) (2*α-2) y * (|u (x+y)|+|u (x-y)|))

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem major_at (hl : 0 < l) (hc : 0 < c) (α : ℝ)
    (V : E → E) (u : E → ℝ) (y x : E) :
    radial α y * interaction c k u 0 V y x ≤ major l α c V u y x := by
  simp only [major,interaction,Pi.zero_apply,mul_zero,zero_mul,zero_add]
  have ha := gain_pos 2 α y
  have hb := gain_pos (2*α) (2*α-2) y
  have hp : 0 ≤ loadPair V u y x := by unfold loadPair; positivity
  rcases le_total ‖y‖ 1 with hy|hy
  · have ht : 0 ≤ c^2/l * (gain (2*α) (2*α-2) y * (|u (x+y)|+|u (x-y)|)) := by positivity
    linarith only [inner_gain hl hy α c V u x,ht,mul_nonneg hl.le hp]
  · have hz := outer_square hl hc (show 0 ≤ radial α y by unfold radial; positivity)
      (abs_real_inner_le_norm (V x) y) (u (x+y)) (u (x-y))
    rw [← outer_gain hy] at hz
    have h₁ : 0 ≤ l * (gain 2 α y * ‖V x‖^2) := by positivity
    have h₂ : 0 ≤ c^2/l * (jumpSquare α u y x + jumpSquare α u (-y) x) :=
      mul_nonneg (by positivity) (add_nonneg (jump_pos _ _ _ _) (jump_pos _ _ _ _))
    unfold loadPair
    linarith only [hz,h₁,h₂]

omit [Nontrivial E] in
theorem interaction_zero (hu : Integrable u) (hv : Continuous V) (hg : HasCompactSupport V)
    (c k : ℝ) (y : E) : Integrable (interaction c k u 0 V y) := by
  have h := (cut_pair (hv.inner continuous_const) (pair_small hg y) (skew_int hu y)).const_mul c
  unfold interaction
  simpa only [Pi.zero_apply,mul_zero,zero_mul,zero_add,skew,mul_assoc] using h

#print axioms major_at
#print axioms interaction_zero

end NonLocalLib.Application.E7Fifth.Viscous
