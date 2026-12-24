module

public import NonLocalLib.Application.G7Sampling
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# G7 · Finite profile moments in scaled torus coordinates

The reference measure is the radial profile on the radius-two ball.
The local density is expressed after the change of variables y = x + hz.
The first-order Taylor remainder is uniform over all centers.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G7Moments

open MeasureTheory Set

abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Index (d : ℕ) := Option (Fin d × Option (Fin d))

variable {d : ℕ} {E : Type} [MeasurableSpace E]

def term (k : Index d) (z : Vec d) : ℝ :=
  match k with
  | none => 1
  | some (i, none) => z i
  | some (i, some j) => z i * z j

theorem term_meas (k : Index d) : Measurable (term k) := by
  rcases k with _|⟨i,_|j⟩
  · exact measurable_const
  · exact (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).measurable
  exact (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).measurable.mul (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) j).measurable

theorem term_bound {z : Vec d} (hz : ∀ i, |z i| ≤ 2) (k : Index d) :
    |term k z| ≤ 4 := by
  rcases k with _|⟨i,_|j⟩
  · norm_num [term]
  · exact (hz i).trans (by norm_num)
  simp only [term,abs_mul]
  exact (mul_le_mul (hz i) (hz j) (abs_nonneg _) (by norm_num)).trans (by norm_num)

structure Profile (d : ℕ) where
  κ : Measure (Vec d)
  finite : IsFiniteMeasure κ
  C : ℝ
  support : ∀ᵐ z ∂κ, ∀ i : Fin d, |z i| ≤ 2
  odd : ∀ i : Fin d, (∫ z, z i ∂κ) = 0
  second : ∀ i j : Fin d, (∫ z, z i * z j ∂κ) = if i = j then 2*C else 0

attribute [local instance] Profile.finite

def Profile.mass (P : Profile d) := P.κ.real univ

def linear (g : Fin d → ℝ) (z : Vec d) := ∑ i, g i * z i

variable {μ : Measure E} {h : ℝ}

/-- Scaled displacement D(x,y), kernel weight w(x,y), density f and first
derivatives g. The law is the change of variables against weighted samples.
The scaled density ρ and its remainders are only needed on the profile. -/
structure Chart (P : Profile d) (μ : Measure E) (h : ℝ) where
  D : E → E → Vec d
  w : E → E → ℝ
  f : E → ℝ
  g : E → Fin d → ℝ
  ρ : E → Vec d → ℝ
  B : ℝ
  F : ℝ
  positive : 0 < B
  pos : 0 < F
  measD : Measurable (Function.uncurry D)
  measW : Measurable (Function.uncurry w)
  bound : ∀ x y, w x y ∈ Icc 0 B
  supp : ∀ x y, w x y ≠ 0 → ∀ i, |D x y i| ≤ 2
  meas : ∀ x, Measurable (ρ x)
  base : ∀ x, |f x| ≤ F
  size : ∀ x, ∀ᵐ z ∂P.κ, |ρ x z| ≤ F
  order : ∀ x, ∀ᵐ z ∂P.κ, |ρ x z - f x| ≤ F*h
  taylor : ∀ x, ∀ᵐ z ∂P.κ, |ρ x z - (f x + h * linear (g x) z)| ≤ F*h^2
  law : ∀ x (q : Vec d → ℝ), Measurable q → (∀ᵐ z ∂P.κ, |q z| ≤ 4) →
    (∫ y, w x y * q (D x y) ∂μ) = h^d * (∫ z, q z * ρ x z ∂P.κ)

variable {P : Profile d}

def Chart.score (A : Chart P μ h) (k : Index d) (x y : E) := A.w x y * term k (A.D x y)

theorem Chart.score_meas (A : Chart P μ h) (k : Index d) :
    Measurable (Function.uncurry (A.score k)) :=
  A.measW.mul ((term_meas k).comp A.measD)

theorem Chart.score_bound (A : Chart P μ h) (k : Index d) (x y : E) :
    |A.score k x y| ≤ 4*A.w x y := by
  by_cases hz : A.w x y = 0
  · simp [score,hz]
  rw [score,abs_mul,abs_of_nonneg (A.bound x y).1,mul_comm]
  exact mul_le_mul_of_nonneg_right (term_bound (A.supp x y hz) _) (A.bound x y).1

theorem Chart.score_eq (A : Chart P μ h) (k : Index d) (x : E) :
    (∫ y, A.score k x y ∂μ) = h^d * (∫ z, term k z * A.ρ x z ∂P.κ) := by
  apply A.law x _ (term_meas k)
  filter_upwards [P.support] with z hz
  exact term_bound hz k

private theorem bounded {f : Vec d → ℝ} {K : ℝ} (hm : Measurable f)
    (hf : ∀ᵐ z ∂P.κ, |f z| ≤ K) : Integrable f P.κ :=
  (integrable_const K).mono' hm.aestronglyMeasurable (by simpa [Real.norm_eq_abs] using hf)

theorem Chart.int_term (A : Chart P μ h) (k : Index d) (x : E) :
    Integrable (fun z => term k z * A.ρ x z) P.κ := by
  refine bounded ((term_meas k).mul (A.meas x)) (K := 4*A.F) ?_
  filter_upwards [P.support,A.size x] with z hz hs
  rw [abs_mul]
  exact mul_le_mul (term_bound hz _) hs (abs_nonneg _) (by norm_num)

theorem Chart.average (A : Chart P μ h) (hh : 0 < h) (x : E) :
    (∫ y, A.w x y ∂μ) ≤ h^d * (P.mass*A.F) := by
  have he := A.score_eq none x
  simp only [score,term,mul_one,one_mul] at he
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hi : Integrable (A.ρ x) P.κ := bounded (A.meas x) (A.size x)
  have H : (∫ z, A.ρ x z ∂P.κ) ≤ ∫ _z, A.F ∂P.κ :=
    integral_mono_ae hi (integrable_const _) ((A.size x).mono (fun z hz => (le_abs_self _).trans hz))
  simpa [Profile.mass] using H

def Chart.Q (A : Chart P μ h) := P.mass*A.F/A.B

theorem Chart.variance [IsProbabilityMeasure μ] (A : Chart P μ h) (hh : 0 < h) (k : Index d) (x : E) :
    (∫ y, A.score k x y ^ 2 ∂μ) ≤ (4*A.B)^2*A.Q*h^d := by
  have hi : Integrable (A.w x) μ := by
    refine G7Sampling.bounded (A.measW.comp (measurable_const.prodMk measurable_id))
      (B := A.B) (fun y => ?_)
    rw [abs_of_nonneg (A.bound x y).1]; exact (A.bound x y).2
  have h : (∫ y, A.score k x y ^ 2 ∂μ) ≤ ∫ y, 16*A.B*A.w x y ∂μ := by
    apply integral_mono_of_nonneg (ae_of_all _ (fun _ => sq_nonneg _)) (hi.const_mul _)
    filter_upwards with y
    have hw := A.bound x y
    have h₁ := pow_le_pow_left₀ (abs_nonneg _) (A.score_bound k x y) 2
    rw [sq_abs] at h₁
    nlinarith only [h₁,mul_le_mul_of_nonneg_right hw.2 hw.1]
  rw [integral_const_mul] at h
  have hp := A.positive
  refine h.trans ((mul_le_mul_of_nonneg_left (A.average hh x) (by positivity)).trans_eq ?_)
  unfold Q
  field_simp
  ring

theorem Profile.int_term (P : Profile d) (k : Index d) : Integrable (term k) P.κ := by
  refine bounded (term_meas _) (K := 4) ?_
  filter_upwards [P.support] with z hz
  exact term_bound hz k

theorem Profile.linear_int (P : Profile d) (g : Fin d → ℝ) :
    Integrable (linear g) P.κ := by
  exact integrable_finsetSum _ (fun i _ => (P.int_term (some (i,none))).const_mul (g i))

theorem Profile.odd_linear (P : Profile d) (g : Fin d → ℝ) :
    (∫ z, linear g z ∂P.κ) = 0 := by
  unfold linear
  have hi (i : Fin d) : Integrable (fun z : Vec d => g i*z i) P.κ :=
    (P.int_term (some (i,none))).const_mul _
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp [integral_const_mul,P.odd]

theorem Profile.first (P : Profile d) (g : Fin d → ℝ) (i : Fin d) :
    Integrable (fun z => z i * linear g z) P.κ ∧
    (∫ z, z i * linear g z ∂P.κ) = 2*P.C * g i := by
  have he (z : Vec d) : z i * linear g z = ∑ j, g j*(z i*z j) := by
    rw [linear,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hi (j : Fin d) : Integrable (fun z => g j * (z i * z j)) P.κ :=
    (P.int_term (some (i,some j))).const_mul (g j)
  simp_rw [he]
  refine ⟨integrable_finsetSum _ (fun j _ => hi j),?_⟩
  rw [integral_finsetSum _ (fun j _ => hi j)]
  simp [integral_const_mul,P.second,mul_ite,mul_comm]

def Chart.limit (A : Chart P μ h) (x : E) (k : Index d) : ℝ :=
  match k with
  | none => P.mass * A.f x
  | some (i,none) => h*(2*P.C*A.g x i)
  | some (i,some j) => if i = j then 2*P.C*A.f x else 0

def Chart.expansion (A : Chart P μ h) (x : E) (k : Index d) (z : Vec d) : ℝ :=
  match k with
  | none => A.f x + h * linear (A.g x) z
  | some (i,none) => A.f x*z i + h*(z i * linear (A.g x) z)
  | some (i,some j) => A.f x * (z i * z j)

theorem Chart.expand (A : Chart P μ h) (x : E) (k : Index d) :
    Integrable (A.expansion x k) P.κ ∧
      (∫ z, A.expansion x k z ∂P.κ) = A.limit x k := by
  rcases k with _|⟨i,_|j⟩
  · have hi := (P.linear_int (A.g x)).const_mul h
    refine ⟨(integrable_const _).add hi,?_⟩
    simp only [expansion,limit]
    rw [integral_add (integrable_const _) hi,integral_const_mul,P.odd_linear]
    simp [Profile.mass]
  · have hi : Integrable (fun z : Vec d => A.f x * z i) P.κ :=
      (P.int_term (some (i,none))).const_mul _
    have hj := (P.first (A.g x) i).1.const_mul h
    refine ⟨hi.add hj,?_⟩
    simp only [expansion,limit]
    rw [integral_add hi hj,integral_const_mul,integral_const_mul,P.odd,(P.first _ _).2]
    ring
  refine ⟨(P.int_term (some (i,some j))).const_mul (A.f x),?_⟩
  simp only [expansion,limit]
  rw [integral_const_mul,P.second]
  split <;> ring

def tolerance (h δ : ℝ) (k : Index d) : ℝ :=
  match k with
  | some (_,some _) => δ
  | _ => δ*h

theorem Chart.bias (A : Chart P μ h) {δ : ℝ} (hh : 0 < h) (hle : h ≤ δ) (x : E) (k : Index d) :
    |(∫ z, term k z * A.ρ x z ∂P.κ) - A.limit x k| ≤ 4*P.mass*A.F*tolerance h δ k := by
  have he := A.expand x k
  have hd := A.int_term k x
  let K := 4*A.F*tolerance h δ k
  have hh' := A.pos
  have hδ := hh.trans_le hle
  rw [← he.2,← integral_sub hd he.1]
  refine abs_integral_le_integral_abs.trans
    ((integral_mono_ae (hd.sub he.1).abs (integrable_const K) ?_).trans_eq ?_)
  · filter_upwards [P.support,A.taylor x,A.order x] with z hz ht ho
    have hf' : A.F*h^2 ≤ A.F*δ*h := by
      nlinarith only [mul_le_mul_of_nonneg_left hle (mul_pos hh' hh).le]
    change |term k z*A.ρ x z-A.expansion x k z| ≤ K
    rcases k with _|⟨i,_|j⟩
    · simp only [term,one_mul,expansion]
      simp only [K,tolerance]
      linarith only [ht,hf',abs_nonneg (A.ρ x z-(A.f x+h*linear (A.g x) z))]
    · simp only [term,expansion]
      rw [show z i * A.ρ x z - (A.f x*z i + h*(z i*linear (A.g x) z)) =
        z i * (A.ρ x z - (A.f x+h*linear (A.g x) z)) by ring,abs_mul]
      refine (mul_le_mul (hz i) (ht.trans hf') (abs_nonneg _) (by norm_num)).trans ?_
      simp only [K,tolerance]
      linarith [show 0 ≤ A.F*δ*h by positivity]
    simp only [term,expansion]
    rw [mul_comm (A.f x), ← mul_sub,abs_mul]
    have hij : |z i*z j| ≤ 4 := term_bound hz (some (i,some j))
    refine (mul_le_mul hij ho (abs_nonneg _) (by norm_num)).trans ?_
    simp only [K,tolerance]
    linarith only [mul_le_mul_of_nonneg_left hle hh'.le]
  rw [integral_const,smul_eq_mul]
  unfold K Profile.mass
  ring

def Chart.empirical (A : Chart P μ h) {n : ℕ} (z : Fin n → E) (i : Fin n) (k : Index d) :=
  (∑ j, A.score k (z i) (z j)) / ((n:ℝ)*h^d)

def Chart.boundK (A : Chart P μ h) := (A.Q+1)*(4*A.B) + 4*P.mass*A.F

theorem Chart.bound_pos (A : Chart P μ h) : 0 < A.boundK := by
  have hb := A.positive
  have hf := A.pos
  have hp : 0 ≤ P.mass := measureReal_nonneg
  unfold boundK Q
  positivity

theorem Chart.moments [IsProbabilityMeasure μ] (A : Chart P μ h) {δ : ℝ}
    (hh : 0 < h) (hle : h ≤ δ) (hd : δ*h ≤ 1) (n : ℕ) :
    let N := (n:ℝ)+1
    ∃ S : Set (Fin (n+1) → E), MeasurableSet S ∧
      1 - Fintype.card (Index d) * (N * (2*Real.exp (2-N*h^d*(δ*h)^2))) ≤
        (G7Sampling.sample μ (n+1)).real S ∧
      ∀ z ∈ S, ∀ i k, |A.empirical z i k-A.limit (z i) k| ≤ A.boundK*tolerance h δ k := by
  intro N
  have hb := A.positive
  have hf := A.pos
  have hp : 0 ≤ P.mass := measureReal_nonneg
  have he := hh.trans_le hle
  have hQ : 0 ≤ A.Q := by unfold Q; positivity
  obtain ⟨S,hm,hs,hS⟩ := G7Sampling.concentration A.score A.score_meas
    (fun k x y => (A.score_bound k x y).trans (mul_le_mul_of_nonneg_left
      (A.bound x y).2 (by norm_num))) (mul_pos he hh) hd (by positivity)
    (by positivity) hQ (A.variance hh) n
  refine ⟨S,hm,hs,fun z hz i k => ?_⟩
  let m := ∫ q, term k q * A.ρ (z i) q ∂P.κ
  let B := (A.Q+1)*(4*A.B)
  have hN : 0 < N := by unfold N; positivity
  have h₁ : |A.empirical z i k-m| ≤ B*(δ*h) := by
    have e := hS z hz i k
    rw [G7Sampling.deviation,A.score_eq,Nat.cast_add,Nat.cast_one] at e
    rw [empirical,Nat.cast_add,Nat.cast_one,div_sub' (by positivity),abs_div,
      abs_of_pos (show 0 < ((n:ℝ)+1)*h^d by positivity),div_le_iff₀ (by positivity)]
    unfold m B
    convert e using 1 <;> ring_nf
  have hlo : h ≤ 1 := by nlinarith
  have ht : δ*h ≤ tolerance h δ k := by
    rcases k with _|⟨i,_|j⟩ <;> simp [tolerance]
    exact mul_le_of_le_one_right he.le hlo
  refine (abs_sub_le _ m _).trans ?_
  rw [boundK,add_mul]
  exact add_le_add (h₁.trans (mul_le_mul_of_nonneg_left ht (by unfold B; positivity)))
    (A.bias hh hle _ _)

#print axioms Chart.moments

end NonLocalLib.Application.G7Moments
