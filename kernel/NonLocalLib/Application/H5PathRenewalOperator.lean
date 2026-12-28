module

public import NonLocalLib.Application.H5PathFirstAbove
import Mathlib.Tactic.Linarith

/-!
# H5 · Operators on the actual position and remaining lifetime

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1701–1702, 1708–1709
and 1715–1717. DOI 10.1214/13-AOP905.
Use the law started at (y,s+r) after the residual has run out. At equality
the expectation branch applies. The formula does not require time homogeneity.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H5Path

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

variable {X : Type*} [NormedAddCommGroup X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {A : Action (Phase X)} {L : Family X} {J : X × ℝ → Flow X}
    {p : Path X} {z : X × ℝ}

def renewalQ (L : Family X) (s t : ℝ) (g : X × ℝ≥0 → ℝ) (y : X × ℝ≥0) : ℝ :=
  if t - s < y.2 then g (y.1, ((y.2:ℝ) - (t-s)).toNNReal)
  else ∫ p, g (crossing t p) ∂L (y.1,s+y.2)

omit [ProperSpace X] [BorelSpace X] in
theorem renewalQ_zero (L : Family X) {s t : ℝ} (hst : s ≤ t)
    (g : X × ℝ≥0 → ℝ) (x : X) :
    renewalQ L s t g (x,0) = ∫ p, g (crossing t p) ∂L (x,s) := by
  simp [renewalQ,not_lt.mpr (sub_nonneg.mpr hst)]

omit [ProperSpace X] [BorelSpace X] in
theorem renewalQ_residual (L : Family X) (s t : ℝ)
    (g : X × ℝ≥0 → ℝ) (x : X) (r : ℝ≥0) :
    renewalQ L s t g (x,r) =
      if t - s < r then g (x, ((r:ℝ) - (t-s)).toNNReal)
      else renewalQ L (s+r) t g (x,0) := by
  by_cases hr : t - s < r
  · simp [renewalQ,hr]
  have ha : s + r ≤ t := by linarith
  rw [ite_eq_right hr,renewalQ_zero L ha]
  exact ite_eq_right hr

omit [ProperSpace X] [BorelSpace X] in
theorem FullData.renewal_eq (h : FullData A L J) :
    renewalQ L = transition L := by
  funext s t g y
  rw [transition_formula,renewalQ]
  split
  · rfl
  exact integral_congr_ae <| (h.regular _).mono fun p hp => congrArg g (hp.crossing_eq _)

theorem FullData.adapted_crossing (h : FullData A L J) (z : X × ℝ) (t : ℝ) :
    Measurable[observed h z t] (crossing t) := by
  intro B hb
  have hm : MeasurableSet[observed h z t] (leading t ⁻¹' B) :=
    h.raw.state_meas z t hb
  rw [h.observed_iff] at hm ⊢
  intro u
  apply (h.usual z).change (hm u)
  filter_upwards [h.regular z] with p hp
  simp only [mem_inter_iff,mem_preimage,hp.crossing_eq]

omit [ProperSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem Regular.crossing_paths (hp : Regular p) :
    (∀ t, Tendsto (fun u => crossing u p) (𝓝[>] t) (𝓝 (crossing t p))) ∧
    ∀ t, ∃ y, Tendsto (fun u => crossing u p) (𝓝[<] t) (𝓝 y) := by
  simp only [hp.crossing_eq]
  exact hp.withLimits

theorem FullData.crossing_quasi (h : FullData A L J)
    {S : ℕ → Path X → ℝ} {T : Path X → ℝ}
    (hs : ∀ n, Time (observed h z) (S n)) (ht : Time (observed h z) T)
    (hw : ∀ᵐ p ∂L z, Monotone (fun n => S n p) ∧
      Tendsto (fun n => S n p) atTop (𝓝 (T p))) :
    ∀ᵐ p ∂L z, Tendsto (fun n => crossing (S n p) p) atTop (𝓝 (crossing (T p) p)) := by
  filter_upwards [h.regular z,h.raw.positive_quasi z S T hs ht hw] with p hp he
  simp only [hp.crossing_eq]
  exact he

#print axioms FullData.renewal_eq
#print axioms FullData.crossing_quasi

end NonLocalLib.Application.H5Path
