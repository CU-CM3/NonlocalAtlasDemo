module

public import NonLocalLib.Application.H6Expectation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

@[expose] public section
noncomputable section

/-!
# H6 · symbol and resolvent of the fractional Cauchy problem

The combined increment contains κ times the ordinary increment.
This is the coefficient in (2.8), required also when κ = 0.
-/

namespace NonLocalLib.Application.H6Dynamics
open MeasureTheory Set Filter Topology NonLocalLib.Application.H6Subordinator NonLocalLib.Application.H6Laplace
open NonLocalLib.Application.H6Generator NonLocalLib.Application.H6Memory NonLocalLib.Application.H6Tail
open NonLocalLib.Application.H6Expectation

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → ℝ → ℝ} {φ : ℝ → ℝ} {κ : ℝ} {μ : Measure ℝ} [SFinite μ]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : ℝ → E →L[ℝ] E} {x y : E} {u v : ℝ → E} {a t : ℝ}

def drift (κ : ℝ) (μ : Measure ℝ) (x : E) (u : ℝ → E) (t : ℝ) :=
  κ • (u t-x) + conv (w μ) (fun z => u z-x) t

/-- A Banach solution of (2.8), with the time curves extended by their
initial values to negative times. The second curve records Lu. -/
structure Solves (T : ℝ → E →L[ℝ] E) (κ : ℝ) (μ : Measure ℝ) (x : E)
    (u v : ℝ → E) : Prop where
  state : Curve u
  field : Curve v
  start : ∀ t ≤ 0, u t = x
  generator : ∀ t ≥ 0, graph T (u t) (v t)
  memory : ∀ t > 0, IntegrableOn (fun r => w μ r • (u (t-r)-x)) (Ioc 0 t)
  rate : ∀ t > 0, HasDerivAt (drift κ μ x u) (v t) t

omit [CompleteSpace E] [IsProbabilityMeasure P] in
theorem drift_good (h : Process P U φ κ μ) (hu : Curve u) (x : E) :
    Good (drift κ μ x u) := by
  have hi := (hu.sub (curve_const x)).good
  have hs := good_conv (good h) hi
  intro a ha
  have eq (t : ℝ) : weighted a (drift κ μ x u) t =
      κ • weighted a (fun t => u t-x) t + weighted a (conv (w μ) (fun t => u t-x)) t := by
    rw [weighted,drift,smul_add,weighted,weighted,smul_comm]
  rw [show weighted a (drift κ μ x u) = _ from funext eq]
  exact ((hi a ha).smul κ).add (hs a ha)

omit [CompleteSpace E] [IsProbabilityMeasure P] in
theorem drift_cont (h : Process P U φ κ μ) (hu : Curve u) (hx : ∀ t ≤ 0, u t = x) :
    Continuous (drift κ μ x u) :=
  (continuous_const.smul (hu.cont.sub continuous_const)).add
    (conv_cont (good h) (support μ) (hu.sub (curve_const x))
      (fun t ht => sub_eq_zero.mpr (hx t ht)))

theorem symbol (h : Process P U φ κ μ) (hu : Curve u) (x : E) (ha : 0 < a) :
    lap a (drift κ μ x u) = (φ a / a) • (lap a u - (1/a) • x) := by
  let z := fun t => u t-x
  have hi : Good z := (hu.sub (curve_const x)).good
  have hs := good_conv (good h) hi
  have eq (t : ℝ) : weighted a (drift κ μ x u) t =
      κ • weighted a z t + weighted a (conv (w μ) z) t := by
    unfold weighted drift z
    rw [smul_add,smul_comm]
  rw [lap]
  simp_rw [eq]
  rw [integral_add (show IntegrableOn (fun t => κ • weighted a z t) (Ioi 0) volume from
      (hi a ha).smul κ) (hs a ha),integral_smul, ← lap, ← lap,
    lap_conv (good h) hi ha, ← add_smul,H6Tail.symbol h ha]
  unfold z
  rw [lap_sub ha hu.good (curve_const x).good, lap_const ha]

theorem criterion (h : Process P U φ κ μ) (hu : Curve u) (hv : Curve v)
    (hx : ∀ t ≤ 0, u t = x) :
    (∀ t > 0, HasDerivAt (drift κ μ x u) (v t) t) ↔
      ∀ a > 0, lap a v = φ a • lap a u - (φ a/a) • x := by
  have h₀ : drift κ μ x u 0 = 0 := by simp [drift,conv,hx _ le_rfl]
  rw [lap_primitive_iff (drift_good h hu x) hv.good (drift_cont h hu hx) hv.cont h₀]
  refine forall_congr' fun a => forall_congr' fun ha => ?_
  rw [symbol h hu x ha]
  have eq : (φ a/a) • (lap a u - (1/a) • x) =
      (1/a) • (φ a • lap a u - (φ a/a) • x) := by
    rw [smul_sub,smul_sub,smul_smul,smul_smul,smul_smul,one_div,
      ← div_eq_inv_mul, mul_comm (φ a/a)]
  rw [eq,eq_comm]
  exact (smul_right_injective E (show (1:ℝ)/a ≠ 0 by positivity)).eq_iff

theorem transformed (h : Process P U φ κ μ) (hT : Action T) (q : Solves T κ μ x u v)
    (ha : 0 < a) :
    lap a u = (φ a/a) • lap (φ a) (orbit T x) := by
  obtain ⟨S,hS,_⟩ := h.regularize
  have hp := hS.pos ha
  have hg := hT.weighted_graph q.state.good q.field.good q.generator ha
  have eq := hT.identity.mp hg (φ a) hp
  obtain ⟨R,hR⟩ := hT.resolvent hp
  have hq := (criterion h q.state q.field q.start).mp q.rate a ha
  rw [← hR,← hR,hq, map_sub,map_smul,map_smul] at eq
  rw [← hR]
  exact (sub_right_inj.mp eq).symm

#print axioms transformed

end NonLocalLib.Application.H6Dynamics
