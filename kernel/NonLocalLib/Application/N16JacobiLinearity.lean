module

public import NonLocalLib.Application.N16JacobiEigenvalue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite linearity before taking the principal value
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N16.Jacobi
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped Real RealInnerProductSpace
open NonLocalLib.Kernel Module

variable {s t a b c d w p q r R δ ε : ℝ} {i j k m n : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
variable {x y z u v : E}

local notation "S" => sphere (0 : E) 1
local notation "σ" => Measure.toSphere (volume : Measure E)
variable {f g : E → ℝ} {h : E}
open Finset

structure Value (s : ℝ) (x : E) (f : E → ℝ) (a : ℝ) : Prop where
  finite : ∀ ε, 0 < ε → Integrable (integrand s f x ε)
  limit : Tendsto (fun ε => normalization (finrank ℝ E) s * integralCut s f x ε)
    (𝓝[>] 0) (𝓝 a)

omit [Nontrivial E] in
theorem Value.times (hv : Value s x f a) (c : ℝ) :
    Value s x (fun y => c*f y) (c*a) := by
  have he (ε : ℝ) : integrand s (fun y => c*f y) x ε =
      fun h => c * integrand s f x ε h := by
    funext h
    simp only [integrand]
    ring
  constructor
  · intro ε hε
    rw [he]
    exact (hv.finite ε hε).const_mul _
  apply (hv.limit.const_mul c).congr'
  filter_upwards with ε
  rw [translated,translated,he,integral_const_mul,mul_left_comm]

omit [Nontrivial E] in
theorem value_sum {F : ℕ → E → ℝ} {A : ℕ → ℝ} (I : Finset ℕ) (hv : ∀ i, Value s x (F i) (A i)) :
    Value s x (fun y => ∑ i ∈ I, F i y) (∑ i ∈ I, A i) := by
  have he (ε : ℝ) : integrand s (fun y => ∑ i ∈ I, F i y) x ε =
      fun h => ∑ i ∈ I, integrand s (F i) x ε h := by
    funext h
    simp only [integrand,← Finset.sum_sub_distrib,Finset.sum_mul]
  constructor
  · intro ε hε
    rw [he]
    exact integrable_finsetSum I (fun i _ => (hv i).finite ε hε)
  apply (tendsto_finsetSum I (fun i _ => (hv i).limit)).congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  simp_rw [translated,he]
  rw [integral_finsetSum I (fun i _ => (hv i).finite ε hε),Finset.mul_sum]

omit [Nontrivial E] in
theorem value_row {F : ℕ → E → ℝ} {A : ℕ → ℝ} (k : ℕ) (hv : ∀ i, Value s x (F i) (A i)) :
    Value s x (fun y => row k (fun j => F j y)) (row k A) :=
  value_sum (range (k+1)) (fun i => (hv i).times (k.choose i:ℝ))

theorem weighted_value (hs : 0 < s) (hl : s < 1) (hx : ‖x‖ < 1) (j : ℕ) :
    Value s x (weight (s+j)) (normalization (finrank ℝ E) s * (surface (finrank ℝ E) / 2) *
      averaged (finrank ℝ E) s j (1-‖x‖^2) (‖x‖^2)) := by
  refine ⟨fun _ he => weight_int hs (by positivity) x he,?_⟩
  have h := (pv_power hs hl hx j).const_mul (normalization (finrank ℝ E) s)
  rw [average_eq,N16.area] at h
  unfold surface
  convert h using 2
  ring

end NonLocalLib.Application.N16.Jacobi
