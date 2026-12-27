module

public import NonLocalLib.Application.C9ScaleAction
public import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The exact p-sum graph norm on the scalar and Euclidean gradient fields
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C9.Scale
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped FourierTransform RealInnerProductSpace ComplexConjugate SchwartzMap
open NonLocalLib.Kernel

variable {n : ℕ} {s a b c C t r : ℝ}
local notation "X" => Space n

open Dirichlet Rotation
open C10.Inversion hiding riesz
open scoped ContDiff

variable {u f v : Space n → ℝ} {z w : Space n → ℂ} {p q : ℝ≥0∞}

open C10.Average

variable {U V W : Field n} {T : Field n →L[ℝ] Field n}

variable [Fact (1 ≤ ENNReal.ofReal r)]


abbrev LpV (n : ℕ) (r : ℝ) := Lp (Space n) (ENNReal.ofReal r) (volume : Measure (Space n))
abbrev Graph (n : ℕ) (r : ℝ) := WithLp (ENNReal.ofReal r) (LpR n r × LpV n r)

theorem graph_norm (hr : 1 < r) (z : Graph n r) :
    ‖z‖ ^ r = ‖z.fst‖ ^ r + ‖z.snd‖ ^ r := by
  have hp : 0 < r := by linarith
  have h := WithLp.prod_norm_eq_add (p:=ENNReal.ofReal r) (by simpa [hp.le] using hp) z
  rw [ENNReal.toReal_ofReal hp.le] at h
  rw [h,← Real.rpow_mul (by positivity),one_div,inv_mul_cancel₀ hp.ne',Real.rpow_one]

def insertV (j : Fin n) : LpR n r →L[ℝ] LpV n r :=
  (Dirichlet.axis j).compLpL _ volume

def readV (j : Fin n) : LpV n r →L[ℝ] LpR n r :=
  (EuclideanSpace.proj j (𝕜 := ℝ)).compLpL _ volume

theorem read_ae (j : Fin n) (V : LpV n r) :
    ∀ᵐ x ∂volume, readV j V x = V x j :=
  (EuclideanSpace.proj j (𝕜 := ℝ)).coeFn_compLpL V

theorem read_insert (i j : Fin n) (u : LpR n r) :
    readV i (insertV j u) = if i = j then u else 0 := by
  apply Lp.ext
  have h : ∀ᵐ x ∂volume, insertV j u x = Dirichlet.axis j (u x) :=
    (Dirichlet.axis j).coeFn_compLpL u
  filter_upwards [read_ae i (insertV j u),h] with x hx he
  rw [hx,he]
  by_cases hij : i = j
  · subst i
    simp [Dirichlet.axis]
  simp [Dirichlet.axis,EuclideanSpace.single,hij]

theorem read_ext {U V : LpV n r} (h : ∀ i, readV i U = readV i V) : U = V := by
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr (fun j => read_ae j U),
    ae_all_iff.mpr (fun j => read_ae j V)] with x hu hv
  exact PiLp.ext fun j => by rw [← hu,← hv,h j]

def unpack (z : Graph n r) : Coordinates n r := (z.fst,fun j => readV j z.snd)

def assemble (z : Coordinates n r) : Graph n r :=
  WithLp.toLp _ (z.1,∑ j, insertV j (z.2 j))

theorem unpack_assemble (z : Coordinates n r) : unpack (assemble z) = z := by
  refine Prod.ext rfl ?_
  funext i
  change readV i (∑ j, insertV j (z.2 j)) = z.2 i
  rw [map_sum]
  simp [read_insert]

theorem unpack_inj : Function.Injective (unpack (n:=n) (r:=r)) := by
  intro u v h
  apply WithLp.ofLp_injective
  have e := congrArg Prod.fst h
  have d (i : Fin n) := congrArg (fun z : Coordinates n r => z.2 i) h
  exact Prod.ext e (read_ext d)

theorem unpack_cont : Continuous (unpack (n:=n) (r:=r)) := by unfold unpack; fun_prop

theorem assemble_cont : Continuous (assemble (n:=n) (r:=r)) := by
  apply (WithLp.prod_continuous_toLp _ _ _).comp
  fun_prop

end NonLocalLib.Application.C9.Scale
