module

public import NonLocalLib.Application.H9ContinueExpansion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H9 · The Taylor generating functions of (15) and (40)

Differentiate the finite expansion together with its holomorphic
remainder. This derives every power sum, rather than assuming the
generating functions of the separate Taylor modes as inputs.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open Complex Finset
open scoped Real


variable {n : ℕ} {F : ℂ → ℂ} {w : ℕ → ℂ}

def moment : ℕ → ℂ → ℂ
  | 0 => fun z => 1/(1-z)
  | k+1 => fun z => z * deriv (moment k) z

def switched (j : ℕ) : ℂ := if j = 0 then 0 else 1

theorem prefix_derivative (w : ℕ → ℂ) (n : ℕ) (z : ℂ) :
    z * deriv (prefixSum w n) z = prefixSum (fun j => (j:ℂ)*w j) n z := by
  have hd : HasDerivAt (prefixSum w n)
      (∑ j ∈ range (n+1), ((j:ℂ)*z^(j-1)) * w j) z := by
    unfold prefixSum
    simp only [smul_eq_mul]
    exact HasDerivAt.fun_sum (fun j _ => (hasDerivAt_pow j z).mul_const (w j))
  rw [hd.deriv,prefixSum,mul_sum]
  apply sum_congr rfl
  intro j _
  cases j with
  | zero => simp
  | succ j =>
    rw [smul_eq_mul,pow_succ,Nat.add_sub_cancel]
    ring

theorem Expansion.euler (h : Expansion n F w) :
    Expansion n (fun z => z * deriv F z) (fun j => (j:ℂ)*w j) := by
  obtain ⟨G,hG,he⟩ := h
  refine ⟨fun z => (↑(n+1:ℕ):ℂ) * G z + z * deriv G z,
    ((differentiableOn_const _).mul hG).fun_add
      (differentiableOn_id.mul (hG.deriv disc_open)),?_⟩
  intro z hz
  have heq : Set.EqOn F (fun x => prefixSum w n x + x^(n+1) * G x) disc := he
  have hd := ((diff_prefix w n).hasDerivAt (disc_open.mem_nhds hz)).fun_add
    ((hasDerivAt_pow (n+1) z).mul (hG.hasDerivAt (disc_open.mem_nhds hz)))
  simp only [Pi.mul_apply] at hd
  dsimp only
  rw [heq.deriv disc_open hz,hd.deriv,← prefix_derivative,smul_eq_mul,Nat.add_sub_cancel,pow_succ]
  ring

theorem expansion_geometric (n : ℕ) : Expansion n (moment 0) (fun _ => 1) := by
  have hh : DifferentiableOn ℂ (moment 0) disc :=
    (differentiableOn_const _).div ((differentiableOn_const _).sub differentiableOn_id)
      fun _ hz => disc_ne_one hz
  refine ⟨moment 0,hh,fun z hz => ?_⟩
  simp only [moment,prefixSum,smul_eq_mul,mul_one]
  have he := geom_sum_mul z (n+1)
  have hb := disc_ne_one hz
  field_simp
  linear_combination he

theorem expansion_moment (ℓ n : ℕ) :
    Expansion n (moment ℓ) (fun j => (j:ℂ)^ℓ) := by
  induction ℓ with
  | zero => simpa only [pow_zero] using expansion_geometric n
  | succ ℓ ih =>
    simp only [moment,pow_succ']
    exact ih.euler

theorem expansion_switched (n : ℕ) : Expansion n (fun z => z/(1-z)) switched := by
  have he := (expansion_geometric n).sub (Expansion.startup (fun _ => (1:ℂ)) 0 n)
  have hh : Expansion n (fun z => moment 0 z - prefixSum (fun _ => (1:ℂ)) 0 z) switched := by
    apply he.replace
    intro i _
    cases i <;> simp [switched,startup]
  obtain ⟨G,hG,hs⟩ := hh
  refine ⟨G,hG,fun z hz => ?_⟩
  rw [← hs z hz]
  simp [moment,prefixSum]
  have hb := disc_ne_one hz
  field_simp
  ring

theorem moment_differentiable (ℓ : ℕ) : DifferentiableOn ℂ (moment ℓ) {(1:ℂ)}ᶜ := by
  induction ℓ with
  | zero =>
    exact (differentiableOn_const _).div ((differentiableOn_const _).sub differentiableOn_id)
      (fun _ hz => sub_ne_zero.mpr (Ne.symm hz))
  | succ ℓ ih =>
    exact differentiableOn_id.mul (ih.deriv isClosed_singleton.isOpen_compl)

#print axioms expansion_moment

end NonLocalLib.Application.H9Continue
