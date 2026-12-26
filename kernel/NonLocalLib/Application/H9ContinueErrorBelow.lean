module

public import NonLocalLib.Application.H9ContinueErrorSample
import all NonLocalLib.Application.H9Generating
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H9 · Uniqueness of a length k−1 starting correction
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open Complex Finset
open scoped Real

open Set Filter Topology

variable {k m n j : ℕ} {α β ρ τ δ R θ φ r x C : ℝ} {z d : ℂ} {cfl : Prop}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Submodule ℂ (E × E)} {A : E →L[ℂ] E} {a : ℝ}

open NonLocalLib.Application.H9Generating

variable {F G : ℂ → E} {u v : ℕ → E} {P : ℂ → E →L[ℂ] E}
  {B : ℕ → E →L[ℂ] E} {f : ℂ → ℂ} {w : ℕ → ℂ} {t : ℝ}

variable {H L : ℂ → ℂ}

def below (n : ℕ) (H : ℂ → ℂ) : Prop :=
  ∃ c : ℕ → ℂ, ∀ z, H z = ∑ i ∈ range n, c i * (1-z)^i

theorem below.add (h : below n H) (g : below n L) : below n (fun z => H z+L z) := by
  obtain ⟨c,h⟩ := h
  obtain ⟨d,g⟩ := g
  exact ⟨fun i => c i+d i,fun z => by simp only [h,g,add_mul,sum_add_distrib]⟩

theorem below.sub (h : below n H) (g : below n L) : below n (fun z => H z-L z) := by
  obtain ⟨c,h⟩ := h
  obtain ⟨d,g⟩ := g
  exact ⟨fun i => c i-d i,fun z => by simp only [h,g,sub_mul,sum_sub_distrib]⟩

theorem below.sum {A : ℕ → ℂ → ℂ} (s : Finset ℕ) (h : ∀ i ∈ s, below n (A i)) :
    below n (fun z => ∑ i ∈ s, A i z) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0,fun z => by simp⟩
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem below.monomial (hj : j < n) (x : ℂ) : below n (fun z => z^j*x) := by
  refine ⟨fun i => (-1:ℂ)^i * (j.choose i:ℂ) * x,fun z => ?_⟩
  have he : z^j = ∑ i ∈ range (j+1),
      ((-1:ℂ)*(1-z))^i * 1^(j-i) * (j.choose i:ℂ) := by
    rw [← add_pow,show (-1:ℂ)*(1-z)+1=z by ring]
  dsimp only
  rw [he,Finset.sum_mul,← sum_subset (range_mono (show j+1 ≤ n from hj))
    (f := fun i => (-1:ℂ)^i * (j.choose i:ℂ) * x * (1-z)^i) ?_]
  · exact sum_congr rfl fun i _ => by rw [mul_pow,one_pow]; ring
  · intro i _ hi
    have h : j < i := not_lt.mp (mt mem_range.mpr hi)
    rw [Nat.choose_eq_zero_of_lt h,Nat.cast_zero,mul_zero,zero_mul,zero_mul]

theorem atOne.cancel (h : atOne (n+1) H)
    (he : ∀ z : ℂ, z ≠ 1 → H z = (1-z) * L z) : atOne n L := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [h,self_mem_nhdsWithin] with z hz hz'
  have hn : z ≠ 1 := hz'
  rw [he z hn,Complex.norm_mul,pow_succ,← mul_assoc,mul_comm (C * _)] at hz
  exact le_of_mul_le_mul_left hz (norm_pos_iff.mpr (sub_ne_zero.mpr hn.symm))

theorem atOne.zero (h : atOne (n+1) H) (hd : Continuous H) : H 1 = 0 := by
  obtain ⟨C,_,h⟩ := h
  have hc : Continuous (fun z : ℂ => C * ‖1-z‖^(n+1)) := by fun_prop
  have hi : Tendsto (fun z : ℂ => C * ‖1-z‖^(n+1)) (𝓝[≠] 1) (𝓝 0) := by
    simpa using (hc.continuousWithinAt (s := {(1:ℂ)}ᶜ) (x := 1)).tendsto
  have hz : Tendsto H (𝓝[≠] 1) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall (fun _ => norm_nonneg _)) h hi)
  exact tendsto_nhds_unique hd.continuousWithinAt.tendsto hz

theorem below.vanish (h : below n H) (hl : Continuous L) (hu : L 1 = 1)
    (he : atOne n (fun z => L z * H z)) : ∀ z, H z = 0 := by
  induction n generalizing H with
  | zero =>
    obtain ⟨c,h⟩ := h
    intro z
    simp [h]
  | succ n ih =>
    obtain ⟨c,h⟩ := h
    let G := fun z : ℂ => ∑ i ∈ range n, c (i+1) * (1-z)^i
    have hx (z : ℂ) : H z = (1-z) * G z + c 0 := by
      rw [h,sum_range_succ']
      simp only [G,pow_zero,mul_one,Finset.mul_sum]
      congr 1
      exact sum_congr rfl fun i _ => by rw [pow_succ]; ring
    have hc : Continuous H := by
      rw [show H = fun z => (1-z) * G z + c 0 from funext hx]
      unfold G
      fun_prop
    have hz : c 0 = 0 := by simpa [hu,hx] using he.zero (hl.mul hc)
    have hg := ih (H := G) ⟨fun i => c (i+1),fun z => rfl⟩
      (he.cancel (fun z _ => by rw [hx,hz]; ring))
    intro z
    rw [hx,hz,hg z,mul_zero,add_zero]

#print axioms below.vanish

end NonLocalLib.Application.H9Continue
