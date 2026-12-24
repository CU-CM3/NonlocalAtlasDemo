module

public import NonLocalLib.Application.P9Navier
public import NonLocalLib.Application.P9Expansion
public import NonLocalLib.Application.P9Jets
public import NonLocalLib.Kernel.FourthMoments
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Module
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P9.Linear.Kernel

open Set MeasureTheory Filter Topology Module
open NonLocalLib.Application.P9.Interior NonLocalLib.Application.P9Expansion
open scoped RealInnerProductSpace

variable {d : ℕ} (K : Kernel d)

/-!
# P9 · Interior expansion of the rank-one operator

The coefficients are given by their uncontracted directional integrals
on p. 860. Filtering out odd derivatives leaves exactly the orders in
(3.3)–(3.5). For the second derivative the contraction is carried out
explicitly, including the sign of the radial modulus.
-/

def applied (f : V d → V d) (x : V d) :=
  ∫ z, term K.modulus (fun z => f (x+z) - f x) z

def residual (f : V d → V d) (x : V d) (m : ℕ) (z : V d) :=
  f (x+z) - poly m f x z 1

def error (f : V d → V d) (x : V d) (m : ℕ) :=
  ∫ z, term K.modulus (residual f x m) z

def orders (m : ℕ) := (Finset.range (m+1)).filter (fun j => 2 < j ∧ Even j)

def higher (f : V d → V d) (x : V d) (m : ℕ) :=
  ∑ j ∈ orders m, K.coefficient f x j

private theorem term_major (g : V d → V d) (z : V d) :
    ‖term K.modulus g z‖ ≤ K.kernel z * ‖g z‖ := by
  rw [term,norm_smul,Real.norm_eq_abs,abs_mul]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (abs_real_inner_le_norm z (g z)) (abs_nonneg _)) (norm_nonneg _)).trans_eq
    (by unfold kernel; ring)

private theorem local_int {g : V d → V d}
    (c : ContinuousOn g (Metric.closedBall 0 K.δ)) : Integrable (term K.modulus g) := by
  classical
  let A := Metric.closedBall (0 : V d) K.δ
  let q := A.piecewise g (fun _ => 0)
  have m : Measurable q := c.measurable_piecewise continuousOn_const measurableSet_closedBall
  have e : term K.modulus g = term K.modulus q := by
    funext z
    by_cases h : z ∈ A
    · simp only [q,term,Set.piecewise,h,ite_true]
    have hh : K.δ < ‖z‖ := by simpa [A,Metric.mem_closedBall] using h
    simp [term,K.zero _ hh.le]
  have z : 0 ∈ A := Metric.mem_closedBall_self K.radius.le
  obtain ⟨L,hl⟩ := (isCompact_closedBall (0 : V d) K.δ).exists_bound_of_continuousOn c
  rw [e]
  apply (K.finite.mul_const L).mono'
  · have := K.meas
    unfold term
    exact (show Measurable _ by fun_prop).aestronglyMeasurable
  filter_upwards with x
  refine (K.term_major q x).trans (mul_le_mul_of_nonneg_left ?_ (K.nonneg x))
  by_cases h : x ∈ A
  · simpa [q,Set.piecewise,h] using hl x h
  simpa [q,Set.piecewise,h] using (norm_nonneg _).trans (hl 0 z)

private theorem jet_cont (n : ℕ) (f : V d → V d) (x : V d) :
    Continuous (jet n f x) := by
  have cont : Continuous (fun z : V d => fun _ : Fin n => z) :=
    continuous_pi fun _ => continuous_id
  exact (continuous_const (y := (n.factorial:ℝ)⁻¹)).smul
    ((iteratedFDeriv ℝ n f x).cont.comp cont)

private theorem jet_int (n : ℕ) (f : V d → V d) (x : V d) :
    Integrable (term K.modulus (jet n f x)) := K.local_int (jet_cont n f x).continuousOn

private theorem odd_jet {n : ℕ} (h : Odd n) (f : V d → V d) (x : V d) :
    K.coefficient f x n = 0 := by
  apply P9Expansion.odd
  intro z
  have e := (iteratedFDeriv ℝ n f x).map_smul_univ (fun _ => (-1:ℝ)) (fun _ => z)
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,h.neg_one_pow,neg_one_smul] at e
  rw [jet,jet,e,smul_neg]

private theorem jet_bound (n : ℕ) (f : V d → V d) (x z : V d) :
    ‖jet n f x z‖ ≤ ‖iteratedFDeriv ℝ n f x‖ * ‖z‖^n := by
  have h : 1 ≤ (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  rw [jet,norm_smul_of_nonneg (by positivity : 0 ≤ (n.factorial:ℝ)⁻¹)]
  refine (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ h)).trans ?_
  simpa using (iteratedFDeriv ℝ n f x).le_opNorm (fun _ => z)

private theorem jet_split (f : V d → V d) (x : V d) (m : ℕ) (z : V d) :
    term K.modulus (fun t => f (x+t) - f x) z =
      (∑ j ∈ (Finset.range (m+1)).erase 0, term K.modulus (jet j f x) z) +
      term K.modulus (residual f x m) z := by
  have e : (∑ j ∈ (Finset.range (m+1)).erase 0, jet j f x z) + f x =
      poly m f x z 1 := by
    rw [poly]
    simp only [one_pow,one_smul]
    simpa only [jet_zero] using
      Finset.sum_erase_add (Finset.range (m+1)) (fun j => jet j f x z)
        (show 0 ∈ Finset.range (m+1) from Finset.mem_range.mpr (Nat.succ_pos m))
  have p : f (x+z) - f x =
      (∑ j ∈ (Finset.range (m+1)).erase 0, jet j f x z) + residual f x m z := by
    rw [residual,← e]
    abel
  simp only [term,p,inner_add_right,inner_sum,Finset.mul_sum,mul_add,add_smul,Finset.sum_smul]

private theorem reduce [NeZero d] {μ : ℝ} (cal : K.τ = 2 * d * (d+2:ℝ) * μ)
    (m : ℕ) (hm : 2 ≤ m) {f : V d → V d} {x : V d} (hf : ContDiffAt ℝ 2 f x) :
    (∑ j ∈ (Finset.range (m+1)).erase 0, K.coefficient f x j) =
      navier μ f x + K.higher f x m := by
  have nj : 2 ∉ orders m := by simp [orders]
  have sub : insert 2 (orders m) ⊆ (Finset.range (m+1)).erase 0 := by
    intro i hi
    simp only [Finset.mem_insert,orders,Finset.mem_filter,Finset.mem_range,Finset.mem_erase] at hi ⊢
    omega
  have van (i : ℕ) (hi : i ∈ (Finset.range (m+1)).erase 0)
      (hj : i ∉ insert 2 (orders m)) : K.coefficient f x i = 0 := by
    apply K.odd_jet
    rw [← Nat.not_even_iff_odd]
    intro ev
    apply hj
    simp only [Finset.mem_insert,orders,Finset.mem_filter,Finset.mem_range,Finset.mem_erase] at hi ⊢
    have : i % 2 = 0 := Nat.even_iff.mp ev
    exact or_iff_not_imp_left.mpr fun h => ⟨hi.2,by omega,ev⟩
  rw [← Finset.sum_subset sub van,Finset.sum_insert nj,
    K.navier_eq cal hf (K.jet_int 2 f x),higher]

variable {Ω D C : Set (V d)} {R : ℝ}

theorem expansion [NeZero d] {μ : ℝ} (cal : K.τ = 2 * d * (d+2:ℝ) * μ)
    (S : Region Ω D C R) (hr : K.δ ≤ R) (m : ℕ) (hm : 2 ≤ m)
    {f : V d → V d} (hf : ContDiffOn ℝ m f Ω) {x : V d} (hx : x ∈ D) :
    K.applied f x = navier μ f x + K.higher f x m + K.error f x m := by
  have c : ContinuousOn (residual f x m) (Metric.closedBall 0 K.δ) := by
    have g : ContinuousOn (fun z => f (x+z)) (Metric.closedBall 0 K.δ) := by
      apply hf.continuousOn.comp (continuous_const.add continuous_id).continuousOn
      intro z hz
      exact S.sub (S.tube x hx z ((by simpa [Metric.mem_closedBall] using hz :
        ‖z‖ ≤ K.δ).trans hr))
    have hc : Continuous (fun z => poly m f x z 1) := by
      simp only [poly,one_pow,one_smul]
      exact continuous_finsetSum _ fun j _ => jet_cont j f x
    exact g.sub hc.continuousOn
  let s := (Finset.range (m+1)).erase 0
  have i (j : ℕ) (_ : j ∈ s) := K.jet_int j f x
  have a : ContDiffAt ℝ 2 f x :=
    (hf.contDiffAt (S.openBody.mem_nhds (S.sub (S.center hx)))).of_le (by exact_mod_cast hm)
  unfold applied
  simp_rw [K.jet_split f x m]
  rw [integral_add (integrable_finsetSum s i) (K.local_int c),integral_finsetSum s i]
  change (∑ j ∈ (Finset.range (m+1)).erase 0, K.coefficient f x j) + K.error f x m = _
  rw [K.reduce cal m hm a]

theorem signed_bound (m : ℕ) {ε : ℝ} (p : 0 ≤ ε) {g : V d → V d}
    (b : ∀ z, ‖z‖ ≤ K.δ → ‖g z‖ ≤ ε * ‖z‖^m) :
    ‖∫ z, term K.modulus g z‖ ≤ ε * K.δ ^ m * K.mass := by
  unfold mass
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le (K.finite.const_mul _)
  filter_upwards with z
  by_cases hz : ‖z‖ ≤ K.δ
  · rw [mul_comm (ε*K.δ^m)]
    exact (K.term_major g z).trans (mul_le_mul_of_nonneg_left ((b z hz).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz m) p)) (K.nonneg _))
  simp [term,K.zero _ ((lt_of_not_ge hz).le)]

theorem positive_bound (hp : ∀ r, 0 ≤ K.modulus r)
    (m : ℕ) (hm : 2 ≤ m) {ε : ℝ} (p : 0 ≤ ε) {g : V d → V d}
    (b : ∀ z, ‖z‖ ≤ K.δ → ‖g z‖ ≤ ε * ‖z‖^m) :
    ‖∫ z, term K.modulus g z‖ ≤ ε * K.δ ^ (m-2) * K.τ := by
  have c := remainder (K := K.modulus) (δ := K.δ) p
    (fun _ h => K.zero _ h.le) K.absFourth_int (m-2) (R := g)
    (by rwa [Nat.sub_add_cancel hm])
  simpa only [abs_of_nonneg (hp _),τ,signedFourth] using c

theorem coefficient_le (hp : ∀ r, 0 ≤ K.modulus r)
    (m : ℕ) (hm : 2 ≤ m) (f : V d → V d) (x : V d) :
    ‖K.coefficient f x m‖ ≤ ‖iteratedFDeriv ℝ m f x‖ * K.δ ^ (m-2) * K.τ :=
  K.positive_bound hp m hm (norm_nonneg _) (fun z _ => jet_bound m f x z)

variable {L : ℕ → Kernel d} {f : V d → V d}

private theorem uniform_remainder
    (S : Region Ω D C R) (hl : Tendsto (fun n => (L n).δ) atTop (𝓝 0))
    (m : ℕ) (hm : 2 ≤ m) (hf : ContDiffOn ℝ m f Ω) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ D,
      ‖(L n).error f x m‖ ≤ ε * (L n).δ^m * (L n).mass ∧
      ((∀ r, 0 ≤ (L n).modulus r) →
        ‖(L n).error f x m‖ ≤ ε * (L n).δ^(m-2) * (L n).τ) := by
  obtain ⟨r,j,h⟩ := small S m hf p
  filter_upwards [hl.eventually (gt_mem_nhds j.1)] with n hn x hx
  have b (z : V d) (hz : ‖z‖ ≤ (L n).δ) : ‖residual f x m z‖ ≤ ε * ‖z‖^m := by
    simpa only [residual,one_smul] using
      h x hx z (hz.trans hn.le) 1 (right_mem_Icc.mpr zero_le_one)
  exact ⟨(L n).signed_bound m p.le b,fun hp => (L n).positive_bound hp m hm p.le b⟩

private theorem positive_remainder [NeZero d] {μ : ℝ} (hm : 0 < μ)
    (cal : ∀ n, (L n).τ = 2 * d * (d+2:ℝ) * μ) (pos : ∀ n r, 0 ≤ (L n).modulus r)
    (S : Region Ω D C R) (hl : Tendsto (fun n => (L n).δ) atTop (𝓝 0))
    (m : ℕ) (h : 2 ≤ m) (hf : ContDiffOn ℝ m f Ω) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ D, ‖(L n).error f x m‖ ≤ ε * (L n).δ^(m-2) := by
  have d₀ : 0 < (d:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have t : 0 < 2 * d * (d+2:ℝ) * μ := by positivity
  filter_upwards [uniform_remainder S hl m h hf (div_pos p t)] with n hn x hx
  exact ((hn x hx).2 (pos n)).trans_eq (by rw [cal]; field_simp)

theorem convergence [NeZero d] {μ : ℝ} (hm : 0 < μ)
    (cal : ∀ n, (L n).τ = 2 * d * (d+2:ℝ) * μ) (pos : ∀ n r, 0 ≤ (L n).modulus r)
    (S : Region Ω D C R) (hl : Tendsto (fun n => (L n).δ) atTop (𝓝 0))
    (hr : ∀ n, (L n).δ ≤ R) (hf : ContDiffOn ℝ 2 f Ω) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ D, ‖(L n).applied f x - navier μ f x‖ ≤ ε := by
  have q : orders 2 = ∅ := by
    ext i
    simp only [orders,Finset.mem_filter,Finset.mem_range,Finset.notMem_empty,iff_false]
    omega
  intro ε p
  filter_upwards [positive_remainder hm cal pos S hl 2 le_rfl hf p] with n hn x hx
  rw [(L n).expansion (cal n) S (hr n) 2 le_rfl hf hx]
  simpa [higher,q] using hn x hx

-- claim: P9-t3-2@1
/-- Theorem 3.2, pp. 859–861. Identity at every interior point, growth
of the absolute moment, the signed error, and the stronger bounds and
uniform local limit for nonnegative moduli. Calibration is (2.10) in
Cartesian coordinates. The higher terms are the exact directional
integrals before conversion to polar coordinates. -/
theorem interiorLimit [NeZero d] {μ : ℝ} (hμ : 0 < μ)
    (cal : ∀ n, (L n).τ = 2 * d * (d+2:ℝ) * μ)
    (S : Region Ω D C R) (hl : Tendsto (fun n => (L n).δ) atTop (𝓝 0))
    (hr : ∀ n, (L n).δ ≤ R)
    (m : ℕ) (hm : 2 ≤ m) (hf : ContDiffOn ℝ m f Ω) :
    (∀ n, 2 * d * (d+2:ℝ) * μ ≤ (L n).mass * (L n).δ^2) ∧
    (∀ n, ∀ x ∈ D, (L n).applied f x =
      navier μ f x + (L n).higher f x m + (L n).error f x m) ∧
    (∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ D,
      ‖(L n).error f x m‖ ≤ ε * (L n).δ^m * (L n).mass) ∧
    ((∀ n r, 0 ≤ (L n).modulus r) →
      (∀ n, ∀ j ∈ orders m, ∀ x ∈ D,
        ‖(L n).coefficient f x j‖ ≤ ‖iteratedFDeriv ℝ j f x‖ * (L n).δ^(j-2) * (L n).τ) ∧
      (∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ D,
        ‖(L n).error f x m‖ ≤ ε * (L n).δ^(m-2)) ∧
      (∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ D,
        ‖(L n).applied f x - navier μ f x‖ ≤ ε)) := by
  refine ⟨fun n => (cal n).symm.le.trans (L n).moment_le,
    fun n _ h => (L n).expansion (cal n) S (hr n) m hm hf h,?_,?_⟩
  · intro ε p
    filter_upwards [uniform_remainder S hl m hm hf p] with n hn x hx
    exact (hn x hx).1
  intro pos
  exact ⟨fun n j hj x _ => (L n).coefficient_le (pos n) j (Finset.mem_filter.mp hj).2.1.le f x,
    fun _ hp => positive_remainder hμ cal pos S hl m hm hf hp,
    convergence hμ cal pos S hl hr (hf.of_le (by exact_mod_cast hm))⟩

#print axioms interiorLimit



end NonLocalLib.Application.P9.Linear.Kernel
end
