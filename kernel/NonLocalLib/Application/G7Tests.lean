module

public import NonLocalLib.Application.G7Moments
public import NonLocalLib.Application.G7Consistency
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# G7 · Simultaneous control of graph tests

The random event depends on finitely many moments per center. No
measurability of a supremum over an uncountable class is required.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G7Tests

open MeasureTheory Set NonLocalLib.Application.G7Moments

variable {d n : ℕ} {E : Type} [MeasurableSpace E] {μ : Measure E}
    {h δ β : ℝ} {P : Profile d} {A : Chart P μ h}

def quad (M : Fin d → Fin d → ℝ) (v : Vec d) :=
  ∑ k, ∑ l, M k l * (v k * v l)

def residual (A : Chart P μ h) (x : E) (φ : E → ℝ) (p : Fin d → ℝ)
    (M : Fin d → Fin d → ℝ) (y : E) :=
  φ y - φ x - h * linear p (A.D x y) - (h^2 / 2) * quad M (A.D x y)

/-- The constant β bounds the absolute local derivatives and the
scaled cubic Taylor remainder over the weight support. -/
structure Test (A : Chart P μ h) (x : E) (φ : E → ℝ) (p : Fin d → ℝ)
    (M : Fin d → Fin d → ℝ) (β : ℝ) : Prop where
  pos : 0 ≤ β
  first : ∀ k, |p k| ≤ β
  second : ∀ k l, |M k l| ≤ β
  third : ∀ y, A.w x y ≠ 0 → |residual A x φ p M y| ≤ β*h^3

def degree (A : Chart P μ h) (z : Fin n → E) (i : Fin n) :=
  (∑ j, A.w (z i) (z j)) / ((n:ℝ)*h^d)

def laplacian (A : Chart P μ h) (z : Fin n → E) (i : Fin n) (φ : E → ℝ) :=
  (∑ j, A.w (z i) (z j)*(φ (z j)-φ (z i))) / ((n:ℝ)*h^(d+2))

def target (A : Chart P μ h) (x : E) (p : Fin d → ℝ) (M : Fin d → Fin d → ℝ) :=
  P.C * (2*(∑ k, A.g x k * p k) + A.f x * ∑ k, M k k)

def remTerm (A : Chart P μ h) (z : Fin n → E) (i : Fin n) (φ : E → ℝ)
    (p : Fin d → ℝ) (M : Fin d → Fin d → ℝ) :=
  (∑ j, A.w (z i) (z j) * residual A (z i) φ p M (z j)) / ((n:ℝ)*h^(d+2))

variable {φ : E → ℝ} {p : Fin d → ℝ} {M : Fin d → Fin d → ℝ}
    {z : Fin n → E} {i : Fin n}

theorem remainder (hh : 0 < h) (ht : Test A (z i) φ p M β) :
    |remTerm A z i φ p M| ≤ degree A z i * β * h := by
  have hb (j : Fin n) :
      |A.w (z i) (z j)*residual A (z i) φ p M (z j)| ≤ A.w (z i) (z j)*(β*h^3) := by
    by_cases hw : A.w (z i) (z j) = 0
    · simp [hw]
    rw [abs_mul,abs_of_nonneg (A.bound _ _).1]
    exact mul_le_mul_of_nonneg_left (ht.third _ hw) (A.bound _ _).1
  rw [remTerm,abs_div,abs_of_nonneg (show 0 ≤ (n:ℝ)*h^(d+2) by positivity)]
  refine (div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (fun j _ => hb j))) (by positivity)).trans_eq ?_
  have hn : 0 < (n:ℝ) := by exact_mod_cast (Fin.pos i)
  rw [← Finset.sum_mul,degree,pow_add]
  field_simp

theorem expand (hh : 0 < h) (A : Chart P μ h) (z : Fin n → E) (i : Fin n)
    (φ : E → ℝ) (p : Fin d → ℝ) (M : Fin d → Fin d → ℝ) :
    laplacian A z i φ =
      (∑ k, p k * (A.empirical z i (some (k,none))/h)) +
      (∑ k, ∑ l, M k l * A.empirical z i (some (k,some l))) / 2 +
      remTerm A z i φ p M := by
  let w (j : Fin n) := A.w (z i) (z j)
  let v (j : Fin n) := A.D (z i) (z j)
  have hn : 0 < (n:ℝ) := by exact_mod_cast (Fin.pos i)
  have h1 : (∑ k, p k * (A.empirical z i (some (k,none))/h)) =
      ∑ j, w j * (h*linear p (v j)) / ((n:ℝ)*h^(d+2)) := by
    simp only [Chart.empirical,Chart.score,term,Finset.sum_div,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [linear,Finset.mul_sum,Finset.sum_div]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    unfold w v
    rw [pow_add]
    field_simp
  have h2 : (∑ k, ∑ l, M k l * A.empirical z i (some (k,some l))) / 2 =
      ∑ j, w j * (h^2/2*quad M (v j)) / ((n:ℝ)*h^(d+2)) := by
    have he (k : Fin d) : (∑ l, M k l * A.empirical z i (some (k,some l))) / 2 =
        ∑ j, ∑ l, w j * (h^2/2*(M k l * (v j k*v j l))) / ((n:ℝ)*h^(d+2)) := by
      simp only [Chart.empirical,Chart.score,term,Finset.sum_div,Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun l _ => ?_))
      unfold w v
      rw [pow_add]
      field_simp
    rw [Finset.sum_div]
    simp_rw [he]
    rw [Finset.sum_comm]
    simp only [quad,Finset.mul_sum,Finset.sum_div]
  rw [h1,h2,laplacian,remTerm,Finset.sum_div,Finset.sum_div,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  unfold residual w v
  ring

theorem limit (hh : 0 < h) (A : Chart P μ h) (x : E)
    (p : Fin d → ℝ) (M : Fin d → Fin d → ℝ) :
    target A x p M =
      (∑ k, p k * (A.limit x (some (k,none))/h)) +
      (∑ k, ∑ l, M k l * A.limit x (some (k,some l))) / 2 := by
  have hl (k : Fin d) : p k * (A.limit x (some (k,none))/h) =
      2*P.C*(A.g x k * p k) := by
    simp only [Chart.limit,mul_div_cancel_left₀ _ hh.ne']
    ring
  have hm (k : Fin d) : (∑ l, M k l * A.limit x (some (k,some l))) =
      (2*P.C*A.f x)*M k k := by
    simp [Chart.limit,mul_ite,mul_comm]
  simp_rw [hl,hm,← Finset.mul_sum]
  unfold target
  ring

def K (A : Chart P μ h) := A.boundK + P.mass*A.F

def C (A : Chart P μ h) := ((d:ℝ) + (d:ℝ)^2/2 + 1) * K A

theorem bounds (A : Chart P μ h) : 0 < K A ∧ A.boundK ≤ K A ∧ K A ≤ C A := by
  have hf := A.pos
  have hp : 0 ≤ P.mass := measureReal_nonneg
  have hf' := A.bound_pos
  have hk : 0 < K A := by unfold K; positivity
  exact ⟨hk,le_add_of_nonneg_right (by positivity),le_mul_of_one_le_left hk.le
    (le_add_of_nonneg_left (by positivity))⟩

def Good (A : Chart P μ h) (z : Fin n → E) (i : Fin n) (δ : ℝ) :=
  ∀ k, |A.empirical z i k-A.limit (z i) k| ≤ A.boundK*tolerance h δ k

theorem deg (hh : 0 < h) (hle : h ≤ δ) (hd : δ*h ≤ 1) (hg : Good A z i δ) :
    |degree A z i-P.mass * A.f (z i)| ≤ C A*δ*h ∧ degree A z i ≤ K A := by
  have ht := hg none
  simp only [Chart.empirical,Chart.score,term,mul_one,Chart.limit,tolerance] at ht
  have hk := bounds A
  have hp : 0 ≤ P.mass := measureReal_nonneg
  have hδ := hh.trans_le hle
  constructor
  · rw [mul_assoc]
    exact ht.trans (mul_le_mul_of_nonneg_right (hk.2.1.trans hk.2.2) (by positivity))
  have h₁ := mul_le_mul_of_nonneg_left hd A.bound_pos.le
  have h₂ := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (A.base (z i))) hp
  unfold degree K
  linarith only [h₁,h₂,(abs_le.mp ht).2]

theorem lap (hh : 0 < h) (hle : h ≤ δ) (hd : δ*h ≤ 1)
    (hg : Good A z i δ) (ht : Test A (z i) φ p M β) :
    |laplacian A z i φ-target A (z i) p M| ≤ C A * β * δ := by
  let x := z i
  let m (k : Fin d) := A.empirical z i (some (k,none))/h - A.limit x (some (k,none))/h
  let T (k l : Fin d) := A.empirical z i (some (k,some l))-A.limit x (some (k,some l))
  let r := remTerm A z i φ p M
  have hk := bounds A
  have he := hh.trans_le hle
  have hm (k : Fin d) : |m k| ≤ K A*δ := by
    unfold m
    rw [← sub_div,abs_div,abs_of_pos hh,div_le_iff₀ hh,mul_assoc]
    exact (hg (some (k,none))).trans (mul_le_mul_of_nonneg_right hk.2.1 (mul_nonneg he.le hh.le))
  have hM (k l : Fin d) : |T k l| ≤ K A*δ :=
    (hg (some (k,some l))).trans (mul_le_mul_of_nonneg_right hk.2.1 he.le)
  have hr : |r| ≤ K A * β * h :=
    (remainder hh ht).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (deg hh hle hd hg).2 ht.pos) hh.le)
  have hx : laplacian A z i φ-target A (z i) p M =
      (∑ k, p k * m k) + (∑ k, ∑ l, M k l * T k l)/2 + r := by
    rw [expand hh A z i φ p M,limit hh]
    simp only [m,T,x,r,mul_sub,Finset.sum_sub_distrib]
    ring
  simpa only [C,Fintype.card_fin] using G7Consistency.moment_error
    hle hk.1.le ht.pos he.le ht.first ht.second hm hM hr hx

theorem simultaneous [IsProbabilityMeasure μ] (A : Chart P μ h) (hh : 0 < h)
    (hle : h ≤ δ) (hd : δ*h ≤ 1) (n : ℕ) :
    let N := (n:ℝ)+1
    ∃ S : Set (Fin (n+1) → E), MeasurableSet S ∧
      1 - Fintype.card (Index d) * (N * (2*Real.exp (2-N*h^d*(δ*h)^2))) ≤
        (G7Sampling.sample μ (n+1)).real S ∧
      ∀ z ∈ S, ∀ i,
        |degree A z i-P.mass * A.f (z i)| ≤ C A*δ*h ∧
        ∀ φ p M β, Test A (z i) φ p M β →
          |laplacian A z i φ-target A (z i) p M| ≤ C A * β * δ := by
  intro N
  obtain ⟨S,hm,hs,hS⟩ := A.moments hh hle hd n
  exact ⟨S,hm,hs,fun z hz i => ⟨(deg hh hle hd (hS z hz i)).1,
    fun _ _ _ _ ht => lap hh hle hd (hS z hz i) ht⟩⟩

#print axioms simultaneous

end NonLocalLib.Application.G7Tests
