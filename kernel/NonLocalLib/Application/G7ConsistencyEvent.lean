module

public import NonLocalLib.Application.G7Radial
public import NonLocalLib.Application.G7Taylor
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# G7 · Simultaneous degree and graph-Laplacian consistency

Work in the scaled shortest displacement coordinates of one center.
The sampling density is specified locally by change of variables for
supported observables. The reference moments and their symmetries are
computed on the whole radius-two ball before sampling.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G7ConsistencyEvent

open MeasureTheory Set Metric NonLocalLib.Application.G7Moments NonLocalLib.Application.G7Radial
open NonLocalLib.Application.G7Tests NonLocalLib.Application.G7Taylor

variable {d n : ℕ} {E : Type} [MeasurableSpace E] {μ : Measure E}
    {h B F δ β : ℝ} {Φ : ℝ → ℝ}

/-- Density in centered flat charts. Within the injectivity radius the
law is just the density of r = (y−x)/h with Jacobian h^d. -/
structure LocalLaw (d : ℕ) (μ : Measure E) (h F : ℝ) where
  r : E → E → Vec d
  f : E → Vec d → ℝ
  diagonal : ∀ x, r x x = 0
  meas : Measurable (Function.uncurry r)
  density : ∀ x, DensityBound (f x) h F
  distribution : ∀ x (q : Vec d → ℝ), Measurable q → (∀ z, 2 ≤ ‖z‖ → q z = 0) →
    (∫ y, q (r x y) ∂μ) = h^d * (∫ z in ball (0:Vec d) 2, q z * f x (h • z))

def weight (L : LocalLaw d μ h F) (Φ : ℝ → ℝ) (x y : E) := Φ ‖L.r x y‖

theorem near (L : LocalLaw d μ h F) (R : Radial Φ B) (x y : E)
    (hxy : weight L Φ x y ≠ 0) : ‖L.r x y‖ < 2 :=
  lt_of_not_ge fun h => hxy (R.cutoff _ h)

def chart (L : LocalLaw d μ h F) (hh : 0 < h) (hf : 0 < F)
    (R : Radial Φ B) (o : Fin d) : Chart (profile R o) μ h where
  D := L.r
  w := weight L Φ
  f := fun x => L.f x 0
  g := fun x => grad (L.f x)
  ρ := fun x z => L.f x (h • z)
  B := B
  F := 2*F
  positive := R.pos
  pos := by positivity
  measD := L.meas
  measW := R.meas.comp L.meas.norm
  bound := fun _ _ => R.bound _ (norm_nonneg _)
  supp := by
    intro x y hxy i
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ _).trans (near L R x y hxy).le
  meas := fun x => (L.density x).smooth.continuous.measurable.comp
    (show Measurable (fun z : Vec d => h • z) by fun_prop)
  base := fun x => ((L.density x).val _ (mem_ball_self (by positivity))).trans (by linarith)
  size := by
    intro x
    filter_upwards [support Φ d] with z hz
    have h : ‖z‖ < 2 := by simpa using hz
    exact ((L.density x).val _ (displacement hh h)).trans (by linarith)
  order := by
    intro x
    filter_upwards [support Φ d] with z hz
    exact density_order hh (L.density x) (by simpa using hz)
  taylor := by
    intro x
    filter_upwards [support Φ d] with z hz
    exact density_second hh (L.density x) (by simpa using hz)
  law := by
    intro x q hq _
    have e := L.distribution x (fun z => Φ ‖z‖ * q z)
      ((R.meas.comp measurable_norm).mul hq) (fun z hz => by rw [R.cutoff _ hz,zero_mul])
    change _ = h^d * (∫ z, q z * L.f x (h • z) ∂κ d Φ)
    rw [integral_kernel R]
    simpa only [weight,mul_assoc] using e

def coefficient (d : ℕ) (Φ : ℝ → ℝ) (B F : ℝ) :=
  ((d:ℝ)+(d:ℝ)^2/2+1)*((mass d Φ*(2*F)/B+1)*(4*B)+4*mass d Φ*(2*F)+mass d Φ*(2*F))

def continuum (L : LocalLaw d μ h F) (o : Fin d) (Φ : ℝ → ℝ) (x : E)
    (u : Vec d → ℝ) :=
  moment Φ o * (2*(∑ k, grad (L.f x) k * grad u k) + L.f x 0 * ∑ k, hess u k k)

def graphDegree (L : LocalLaw d μ h F) (Φ : ℝ → ℝ) (O : Finset E)
    (z : Fin n → E) (i : Fin n) :=
  ((∑ j, weight L Φ (z i) (z j)) + ∑ y ∈ O, weight L Φ (z i) y) / ((n:ℝ)*h^d)

def graphLap (L : LocalLaw d μ h F) (Φ : ℝ → ℝ) (O : Finset E)
    (z : Fin n → E) (i : Fin n) (u : Vec d → ℝ) :=
  let a (y : E) := weight L Φ (z i) y * (u (h • L.r (z i) y) - u 0)
  ((∑ j, a (z j)) + ∑ y ∈ O, a y) / ((n:ℝ)*h^(d+2))

theorem event [IsProbabilityMeasure μ] (L : LocalLaw d μ h F) (hh : 0 < h) (hf : 0 < F)
    (R : Radial Φ B) (o : Fin d) (hle : h ≤ δ) (hd : δ*h ≤ 1) (n : ℕ) :
    let N := (n:ℝ)+1
    ∃ S : Set (Fin (n+1) → E), MeasurableSet S ∧
      1 - Fintype.card (Index d) * (N * (2*Real.exp (2-N*h^d*(δ*h)^2))) ≤
        (G7Sampling.sample μ (n+1)).real S ∧
      ∀ z ∈ S, ∀ i (O : Finset E), (∀ y ∈ O, 2 < ‖L.r (z i) y‖) →
        |graphDegree L Φ O z i-mass d Φ * L.f (z i) 0| ≤ coefficient d Φ B F*δ*h ∧
        ∀ u β, Cubic u h β → |graphLap L Φ O z i u-continuum L o Φ (z i) u| ≤
          coefficient d Φ B F * (4*β) * δ := by
  intro N
  let A := chart L hh hf R o
  obtain ⟨S,hm,hs,hS⟩ := simultaneous A hh hle hd n
  have he : C A = coefficient d Φ B F := by
    unfold C K Chart.boundK Chart.Q
    rw [mass_eq]
    rfl
  refine ⟨S,hm,hs,fun z hz i O ho => ?_⟩
  have hw (y : E) (hy : y ∈ O) : weight L Φ (z i) y = 0 := R.cutoff _ (ho y hy).le
  obtain ⟨h₁,h₂⟩ := hS z hz i
  rw [he,mass_eq] at h₁
  constructor
  · rw [graphDegree,Finset.sum_eq_zero hw,add_zero]
    exact h₁
  intro u β hu
  let φ (y : E) := u (h • L.r (z i) y)
  have h0 : φ (z i) = u 0 := by simp [φ,L.diagonal]
  have h : Test A (z i) φ (grad u) (hess u) (4*β) :=
    chart_test hh (near L R (z i)) hu h0 (fun _ _ => rfl)
  have H := h₂ _ _ _ _ h
  rw [he] at H
  have eq : graphLap L Φ O z i u = G7Tests.laplacian A z i φ := by
    let a (y : E) := weight L Φ (z i) y * (φ y-u 0)
    have hsum : (∑ y ∈ O, a y) = 0 := Finset.sum_eq_zero fun y hy => by simp [a,hw y hy]
    change ((∑ j, a (z j)) + ∑ y ∈ O, a y) / _ = _
    rw [hsum,add_zero,G7Tests.laplacian,h0]
    rfl
  rw [eq]
  exact H

#print axioms event

end NonLocalLib.Application.G7ConsistencyEvent

namespace NonLocalLib.Application.G7Flat


open MeasureTheory Set Metric NonLocalLib.Application.G7Moments NonLocalLib.Application.G7Radial
open NonLocalLib.Application.G7Taylor NonLocalLib.Application.G7ConsistencyEvent

variable {d n : ℕ} {E : Type} [MeasurableSpace E] {μ : Measure E}
    {h B F δ β : ℝ} {Φ : ℝ → ℝ}

/-- Shortest displacement coordinates on the unit flat torus.
The density law specifies the probability of local observables in
the injectivity ball. It contains no graph or bandwidth parameter. -/
structure Flat (d : ℕ) (μ : Measure E) (F : ℝ) where
  v : E → E → Vec d
  f : E → Vec d → ℝ
  diagonal : ∀ x, v x x = 0
  meas : Measurable (Function.uncurry v)
  density : ∀ x r, 0 < r → DensityBound (f x) r F
  law : ∀ x (q : Vec d → ℝ), Measurable q → (∀ z, 1/2 ≤ ‖z‖ → q z = 0) →
    (∫ y, q (v x y) ∂μ) = ∫ z, q z * f x z

def scale (L : Flat d μ F) (hh : 0 < h) (hs : h ≤ 1/4) : LocalLaw d μ h F where
  r := fun x y => h⁻¹ • L.v x y
  f := L.f
  diagonal := fun x => by simp [L.diagonal]
  meas := by
    change Measurable (fun z : E × E => h⁻¹ • Function.uncurry L.v z)
    have hm := L.meas
    fun_prop
  density := fun x => L.density x h hh
  distribution := by
    intro x q hm hz
    have hn (z : Vec d) (he : 1/2 ≤ ‖z‖) : q (h⁻¹ • z) = 0 := by
      apply hz
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hh.le),← div_eq_inv_mul,
        le_div_iff₀ hh]
      linarith
    have e := L.law x (fun z => q (h⁻¹ • z)) (hm.comp
      (show Measurable (fun z : Vec d => h⁻¹ • z) by fun_prop)) hn
    rw [e]
    let g (z : Vec d) := q z * L.f x (h • z)
    have H := Measure.integral_comp_inv_smul_of_nonneg volume g hh.le
    simp only [g,smul_inv_smul₀ hh.ne',smul_eq_mul,Vec,finrank_euclideanSpace,
      Fintype.card_fin] at H
    rw [H]
    congr 1
    rw [← integral_indicator measurableSet_ball]
    apply integral_congr_ae
    filter_upwards with z
    by_cases h : z ∈ ball (0:Vec d) 2
    · rw [indicator_of_mem h]
    have h' : 2 ≤ ‖z‖ := le_of_not_gt (by simpa using h)
    rw [indicator_of_notMem h,hz z h',zero_mul]

def degree (L : Flat d μ F) (h : ℝ) (Φ : ℝ → ℝ) (O : Finset E)
    (z : Fin n → E) (i : Fin n) :=
  let w (y : E) := Φ (‖L.v (z i) y‖/h)
  ((∑ j, w (z j)) + ∑ y ∈ O, w y) / ((n:ℝ)*h^d)

def lap (L : Flat d μ F) (h : ℝ) (Φ : ℝ → ℝ) (O : Finset E)
    (z : Fin n → E) (i : Fin n) (u : Vec d → ℝ) :=
  let a (y : E) := Φ (‖L.v (z i) y‖/h)*(u (L.v (z i) y) - u 0)
  ((∑ j, a (z j)) + ∑ y ∈ O, a y) / ((n:ℝ)*h^(d+2))

def limit (L : Flat d μ F) (o : Fin d) (Φ : ℝ → ℝ) (x : E) (u : Vec d → ℝ) :=
  moment Φ o * (2*(∑ k, grad (L.f x) k * grad u k) + L.f x 0 * ∑ k, hess u k k)

def Conclusion (L : Flat d μ F) (o : Fin d) (Φ : ℝ → ℝ) (z : Fin n → E) (h δ K : ℝ) :=
  ∀ i (O : Finset E), (∀ y ∈ O, 2*h < ‖L.v (z i) y‖) →
    |degree L h Φ O z i-mass d Φ * L.f (z i) 0| ≤ K*δ*h ∧
    ∀ u β, Cubic u h β → (∀ v ∈ ball (0:Vec d) (2*h), |u v| ≤ β) →
      |lap L h Φ O z i u-limit L o Φ (z i) u| ≤ K*β*δ

theorem small [IsProbabilityMeasure μ] (L : Flat d μ F) (hh : 0 < h) (hs : h ≤ 1/4)
    (hf : 0 < F) (R : Radial Φ B) (o : Fin d) (hle : h ≤ δ) (hd : δ*h ≤ 1)
    (n : ℕ) {K : ℝ} (hk : 4*|coefficient d Φ B F| ≤ K) :
    let N := (n:ℝ)+1
    ∃ S : Set (Fin (n+1) → E), MeasurableSet S ∧
      1 - Fintype.card (Index d) * (N * (2*Real.exp (2-N*h^d*(δ*h)^2))) ≤
        (G7Sampling.sample μ (n+1)).real S ∧
      ∀ z ∈ S, Conclusion L o Φ z h δ K := by
  intro N
  obtain ⟨S,hm,hl,hS⟩ := event (scale L hh hs) hh hf R o hle hd n
  have hδ := hh.trans_le hle
  have h₀ := le_abs_self (coefficient d Φ B F)
  have h₁ := abs_nonneg (coefficient d Φ B F)
  have he (x y : E) : ‖(scale L hh hs).r x y‖ = ‖L.v x y‖/h := by
    change ‖h⁻¹ • L.v x y‖ = _
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hh.le),div_eq_inv_mul]
  refine ⟨S,hm,hl,fun z hz i O ho => ?_⟩
  obtain ⟨hd',ht⟩ := hS z hz i O (fun y hy => by rw [he,lt_div_iff₀ hh]; exact ho y hy)
  have hd'' : graphDegree (scale L hh hs) Φ O z i = degree L h Φ O z i := by
    simp only [graphDegree,degree,weight,he]
  rw [hd''] at hd'
  refine ⟨hd'.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith) hδ.le) hh.le),?_⟩
  intro u β hu _
  have hlap : graphLap (scale L hh hs) Φ O z i u = lap L h Φ O z i u := by
    have e (x y : E) : h • (scale L hh hs).r x y = L.v x y :=
      smul_inv_smul₀ hh.ne' _
    simp only [graphLap,lap,weight,he,e]
  have H := ht u β hu
  rw [hlap] at H
  refine H.trans (mul_le_mul_of_nonneg_right ?_ hδ.le)
  rw [← mul_assoc, mul_comm _ (4:ℝ)]
  exact mul_le_mul_of_nonneg_right (by linarith) hu.nonneg

#print axioms small

end NonLocalLib.Application.G7Flat
