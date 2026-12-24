module

public import NonLocalLib.Application.F5
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Filter Topology Set Metric
open scoped Classical RealInnerProductSpace ContDiff NNReal ENNReal

noncomputable section

namespace NonLocalLib.Application.F5

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Distance to the boundary, with the sign convention of §6.1. -/
def signedDistance (E : Set X) (x : X) : ℝ :=
  if x ∈ E then -infDist x (frontier E) else infDist x (frontier E)

omit [InnerProductSpace ℝ X] in
theorem distanceZero (E : Set X) {x : X} (hx : x ∈ frontier E) :
    signedDistance E x = 0 := by
  simp [signedDistance,infDist_zero_of_mem hx]

def quadratic (l : X →L[ℝ] ℝ) (B : X →L[ℝ] X →L[ℝ] ℝ) (v : X) := l v + B v v

/-- A centered chord with a second-order normal displacement. -/
theorem traceOnChord (l : X →L[ℝ] ℝ) (B : X →L[ℝ] X →L[ℝ] ℝ)
    (ν e : X) (t : ℕ → ℝ) (ht : ∀ k, 0 < t k) (κ : ℕ → ℝ) (c : ℝ)
    (v w : ℕ → X) (hv : Tendsto v atTop (𝓝 e)) (hw : Tendsto w atTop (𝓝 (-e)))
    (hc : Tendsto κ atTop (𝓝 c))
    (hm : ∀ k, v k + w k = t k • κ k • ν)
    (hq : ∀ᶠ k in atTop,
      0 ≤ quadratic l B (t k • v k) + quadratic l B (t k • w k)) :
    0 ≤ c * l ν + 2 * B e e := by
  have hcont : Continuous (fun x => B x x) := by fun_prop
  have hV : Tendsto (fun k => B (v k) (v k)) atTop (𝓝 (B e e)) :=
    (hcont.tendsto _).comp hv
  have hW : Tendsto (fun k => B (w k) (w k)) atTop (𝓝 (B (-e) (-e))) :=
    (hcont.tendsto _).comp hw
  have h := (hc.mul_const (l ν)).add (hV.add hW)
  rw [show B (-e) (-e) = B e e by simp,← two_mul] at h
  apply ge_of_tendsto h
  filter_upwards [hq] with k hk
  have hl := congrArg l (hm k)
  simp only [map_add,map_smul,smul_eq_mul] at hl
  simp only [quadratic,map_smul,smul_eq_mul] at hk
  change 0 ≤ t k * l (v k) + t k * (t k * B (v k) (v k)) +
    (t k * l (w k) + t k * (t k * B (w k) (w k))) at hk
  apply nonneg_of_mul_nonneg_left _ (sq_pos_of_pos (ht k))
  linarith only [hk, congrArg (fun a => t k * a) hl]

#print axioms traceOnChord


-- claim: F5-t6-5@1
/-- Theorem 6.5, p. 15, viscosity test at a regular classical point.
Assume paired tangential boundary chords whose rescaled normal
displacements have zero sum in the limit (zero mean curvature), and a
normal segment realizing the signed distances. Every touching quadratic
then has the correct Laplacian sign. Use sign +1 for an upper test and
−1 with the negated quadratic for a lower test. Deriving these geometric
inputs from minimality and treating singular points remain open. -/
theorem signedTrace {n : ℕ} (E : Set X) {x : X} (hx : x ∈ frontier E)
    (b : OrthonormalBasis (Fin (n+1)) ℝ X)
    (t : ℕ → ℝ) (ht : ∀ k, 0 < t k) (ht0 : Tendsto t atTop (𝓝 0))
    (v w : Fin n → ℕ → X) (κ : Fin n → ℕ → ℝ) (c : Fin n → ℝ)
    (hv : ∀ i, Tendsto (v i) atTop (𝓝 (b i.castSucc)))
    (hw : ∀ i, Tendsto (w i) atTop (𝓝 (-b i.castSucc)))
    (hc : ∀ i, Tendsto (κ i) atTop (𝓝 (c i))) (hmin : ∑ i, c i = 0)
    (hm : ∀ i k, v i k + w i k = t k • κ i k • b (Fin.last n))
    (hb : ∀ i k, x + t k • v i k ∈ frontier E ∧ x + t k • w i k ∈ frontier E)
    (hn : ∀ k, signedDistance E (x + t k • b (Fin.last n)) = t k ∧
      signedDistance E (x + t k • (-b (Fin.last n))) = -t k)
    (a : ℝ) (l : X →L[ℝ] ℝ) (B : X →L[ℝ] X →L[ℝ] ℝ)
    (h : ∀ᶠ y in 𝓝 (0:X), a * (signedDistance E (x+y) - signedDistance E x) ≤
      quadratic l B y) :
    0 ≤ ∑ j, 2 * B (b j) (b j) := by
  simp only [distanceZero E hx,sub_zero] at h
  let ν := b (Fin.last n)
  have he (u : ℕ → X) {d : X} (hu : Tendsto u atTop (𝓝 d)) :
      ∀ᶠ k in atTop, a * signedDistance E (x+t k • u k) ≤ quadratic l B (t k • u k) := by
    have h0 : Tendsto (fun k => t k • u k) atTop (𝓝 (0:X)) := by
      simpa using ht0.smul hu
    exact h0.eventually h
  have hT (i : Fin n) : 0 ≤ c i * l ν + 2 * B (b i.castSucc) (b i.castSucc) := by
    apply traceOnChord l B ν _ t ht (κ i) _ (v i) (w i) (hv i) (hw i) (hc i) (hm i)
    filter_upwards [he _ (hv i),he _ (hw i)] with k h₁ h₂
    simpa only [distanceZero E (hb i k).1,distanceZero E (hb i k).2,mul_zero,
      add_zero] using add_le_add h₁ h₂
  have hN : 0 ≤ 0 * l ν + 2 * B ν ν := by
    apply traceOnChord l B ν ν t ht (fun _ => 0) 0 (fun _ => ν) (fun _ => -ν)
      tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds (by simp)
    filter_upwards [he (fun _ => ν) tendsto_const_nhds,
      he (fun _ => -ν) tendsto_const_nhds] with k h₁ h₂
    simpa only [ν,(hn k).1,(hn k).2,mul_neg,add_neg_cancel] using add_le_add h₁ h₂
  have hS := Finset.sum_nonneg (s:=Finset.univ) fun i _ => hT i
  rw [Finset.sum_add_distrib,← Finset.sum_mul,hmin,zero_mul,zero_add] at hS
  rw [zero_mul,zero_add] at hN
  rw [Fin.sum_univ_castSucc]
  exact add_nonneg hS hN

#print axioms signedTrace

end NonLocalLib.Application.F5
