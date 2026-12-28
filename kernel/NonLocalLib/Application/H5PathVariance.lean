module

public import NonLocalLib.Application.H5PathAcross
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability
import Mathlib.Tactic.Ring
/-!
# H5 · The Feller square-increment function

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1701–1702 and 1715–1717.
DOI 10.1214/13-AOP905.
Expand the squared increment of a C₀ function at a deterministic
lag using the semigroup. Its dependence on the initial state is
continuous and its bound is independent of both state and delay.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo ProbabilityTheory

variable {X : Type*} [NormedAddCommGroup X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X] {c t s r a v : ℝ} {x : X}
    {z : X × ℝ} {u w : ℝ≥0}

variable {P Q : Measure (Path X)} {A : Action (Phase X)} {L : Family X}
    {I : Finset ℝ≥0} {D : ℝ≥0 → Set (X × ℝ)}

variable {f : Payoff X} {C : ℝ}

variable {F : Flow X} {T : Path X → ℝ} {B : Set (Path X)}
    {p : Path X} {d : ℝ}


variable {U V : Path X → ℝ≥0} {b : ℝ≥0}

variable {W : ℕ → Path X → ℝ≥0}

def squareStep (A : Action (Phase X)) (g : Phase X) (b : ℝ≥0) (z : X × ℝ) :=
  A.T b (g*g) z - (2 * g z) * A.T b g z + (g z)^2

omit [MeasurableSpace X] [BorelSpace X] [ProperSpace X] in
theorem step_cont (A : Action (Phase X)) (g : Phase X) (b : ℝ≥0) :
    Continuous (squareStep A g b) :=
  ((map_continuous (A.T b (g*g))).sub ((continuous_const.mul (map_continuous g)).mul
    (map_continuous (A.T b g)))).add ((map_continuous g).pow 2)

omit [ProperSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem square_bound (g : Phase X) (y z : X × ℝ) :
    ‖(g y-g z)^2‖ ≤ (‖g‖+‖g‖)^2 := by
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
    (add_le_add (g.toBCF.norm_coe_le_norm _) (g.toBCF.norm_coe_le_norm _))) _

omit [ProperSpace X] [BorelSpace X] in
theorem Canonical.at_time (hc : Canonical A L) (g : Phase X) (b : ℝ≥0) (z : X × ℝ) :
    (∫ p, g (p b) ∂L z) = A.T b g z := by
  have := (hc.laws z).prob
  have he := (hc.laws z).markov 0 b zero_le ∅ (by simp) (fun _ => univ)
    (fun _ => MeasurableSet.univ) g
  simp only [NNReal.coe_zero,sub_zero,strip,Finset.coe_empty,Set.empty_pi,preimage_univ,
    Measure.restrict_univ] at he
  rw [he,integral_congr_ae (show (fun p : Path X => A.T b g (p 0)) =ᵐ[L z]
    (fun _ => A.T b g z) from (hc.laws z).initial.mono fun _ h => congrArg (A.T b g) h)]
  simp

omit [ProperSpace X] in
theorem Canonical.square (hc : Canonical A L) (g : Phase X) (b : ℝ≥0) (z : X × ℝ) :
    (∫ p, (g (p b)-g z)^2 ∂L z) = squareStep A g b z := by
  have := (hc.laws z).prob
  have hi (f : Phase X) : Integrable (fun p => f (p b)) (L z) :=
    (integrable_const ‖f‖).mono'
      ((map_continuous f).measurable.comp (slot_meas b)).aestronglyMeasurable
      (Eventually.of_forall fun _ => f.toBCF.norm_coe_le_norm _)
  have he (p : Path X) : (g (p b)-g z)^2 =
      (g*g) (p b) - 2 * g z * g (p b) + (g z)^2 := by
    change _ = g (p b) * g (p b) - _ + _
    ring
  simp only [he]
  have hj := (hi g).const_mul (2*g z)
  have hk : Integrable (fun p => (g*g) (p b) - 2*g z*g (p b)) (L z) := (hi (g*g)).sub hj
  rw [integral_add hk (integrable_const ((g z)^2)),integral_sub (hi (g*g)) hj,
    integral_const_mul,hc.at_time,hc.at_time,integral_const,probReal_univ,one_smul]
  rfl

#print axioms Canonical.square

end NonLocalLib.Application.H5Path
