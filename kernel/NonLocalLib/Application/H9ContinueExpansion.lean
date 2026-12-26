module

public import NonLocalLib.Application.H9Generating
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# H9 · Finite coefficient calculus in the open unit disc

Instead of assuming convergence of the computed solution sequence,
keep its first n+1 entries and a holomorphic remainder. A finite
correction polynomial or a finite extension of the sampled forcing
has an expansion to every requested coefficient.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open Complex Finset
open scoped Real


variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {n m : ℕ} {F G : ℂ → E} {u v : ℕ → E}

def disc : Set ℂ := Metric.ball 0 1

theorem disc_open : IsOpen disc := Metric.isOpen_ball

theorem disc_convex : Convex ℝ disc := convex_ball 0 1

theorem disc_ne_one {z : ℂ} (hz : z ∈ disc) : 1-z ≠ 0 := by
  apply sub_ne_zero.mpr
  intro he
  rw [← he] at hz
  simp [disc] at hz

def prefixSum (u : ℕ → E) (n : ℕ) (z : ℂ) := ∑ i ∈ range (n+1), z^i • u i

def Expansion (n : ℕ) (F : ℂ → E) (u : ℕ → E) : Prop :=
  ∃ G : ℂ → E, DifferentiableOn ℂ G disc ∧
    ∀ z ∈ disc, F z = prefixSum u n z + z^(n+1) • G z

theorem diff_prefix (u : ℕ → E) (n : ℕ) : DifferentiableOn ℂ (prefixSum u n) disc := by
  apply DifferentiableOn.fun_sum
  intro i _
  exact (differentiableOn_id.pow i).smul_const (u i)

theorem Expansion.differentiable (h : Expansion n F u) : DifferentiableOn ℂ F disc := by
  obtain ⟨G,hG,he⟩ := h
  exact ((diff_prefix u n).fun_add ((differentiableOn_id.pow (n+1)).smul hG)).congr he

theorem Expansion.polynomial (u : ℕ → E) (n : ℕ) : Expansion n (prefixSum u n) u :=
  ⟨fun _ => 0,differentiableOn_const _,fun z _ => by rw [smul_zero,add_zero]⟩

theorem Expansion.replace (h : Expansion n F u) (he : ∀ i ≤ n, u i = v i) :
    Expansion n F v := by
  obtain ⟨G,hG,h⟩ := h
  refine ⟨G,hG,fun z hz => ?_⟩
  rw [h z hz]
  congr 1
  exact sum_congr rfl fun i hi => by rw [he i (Nat.le_of_lt_succ (mem_range.mp hi))]

theorem Expansion.add (h : Expansion n F u) (k : Expansion n G v) :
    Expansion n (fun z => F z + G z) (fun i => u i+v i) := by
  obtain ⟨A,hA,h⟩ := h
  obtain ⟨B,hB,k⟩ := k
  refine ⟨fun z => A z+B z,hA.fun_add hB,fun z hz => ?_⟩
  simp only [h z hz,k z hz,prefixSum,smul_add,sum_add_distrib]
  abel

theorem Expansion.sub (h : Expansion n F u) (k : Expansion n G v) :
    Expansion n (fun z => F z-G z) (fun i => u i-v i) := by
  obtain ⟨A,hA,h⟩ := h
  obtain ⟨B,hB,k⟩ := k
  refine ⟨fun z => A z-B z,hA.sub hB,fun z hz => ?_⟩
  simp only [h z hz,k z hz,prefixSum,smul_sub,sum_sub_distrib]
  abel

theorem Expansion.scale (h : Expansion n F u) (c : ℂ) :
    Expansion n (fun z => c • F z) (fun i => c • u i) := by
  obtain ⟨A,hA,h⟩ := h
  refine ⟨fun z => c • A z,hA.const_smul _,fun z hz => ?_⟩
  simp only [h z hz,prefixSum,smul_add,Finset.smul_sum,smul_comm c]

theorem Expansion.apply_const {a : ℂ → ℂ} {b : ℕ → ℂ} (h : Expansion n a b) (x : E) :
    Expansion n (fun z => a z • x) (fun i => b i • x) := by
  obtain ⟨A,hA,h⟩ := h
  refine ⟨fun z => A z • x,hA.smul_const _,fun z hz => ?_⟩
  simp only [h z hz,prefixSum,add_smul,Finset.sum_smul,smul_eq_mul,smul_smul]

theorem Expansion.finite_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → E} {a : ι → ℕ → E}
    (h : ∀ i ∈ s, Expansion n (f i) (a i)) :
    Expansion n (fun z => ∑ i ∈ s, f i z) (fun j => ∑ i ∈ s, a i j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 0,differentiableOn_const _,fun z _ => ?_⟩
    simp [prefixSum]
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Expansion.truncated (u : ℕ → E) (hn : n ≤ m) :
    Expansion n (prefixSum u m) u := by
  let tail := fun z : ℂ => ∑ i ∈ range (m-n), z^i • u (n+1+i)
  have hd : DifferentiableOn ℂ tail disc := by
    apply DifferentiableOn.fun_sum
    intro i _
    exact (differentiableOn_id.pow i).smul_const _
  refine ⟨tail,hd,fun z _ => ?_⟩
  have he := sum_range_add (fun i => z^i • u i) (n+1) (m-n)
  rw [show n+1+(m-n)=m+1 by omega] at he
  rw [prefixSum,he,prefixSum]
  unfold tail
  simp only [Finset.smul_sum,pow_add,smul_smul]

/-- A finite initial correction, extended by zero beyond its support. -/
def startup (m : ℕ) (a : ℕ → E) (j : ℕ) := if j ≤ m then a j else 0

theorem Expansion.startup (a : ℕ → E) (m n : ℕ) :
    Expansion n (prefixSum a m) (H9Continue.startup m a) := by
  rcases le_total n m with h|h
  · apply (Expansion.truncated a h).replace
    intro i hi
    simp [H9Continue.startup,hi.trans h]
  · have he : prefixSum a m = prefixSum (H9Continue.startup m a) n := by
      funext z
      rw [prefixSum,prefixSum]
      have hs : range (m+1) ⊆ range (n+1) := range_mono (Nat.succ_le_succ h)
      rw [← sum_subset hs (f := fun i => z^i • H9Continue.startup m a i) (by
        intro i _ hi
        have ht : ¬ i ≤ m := by simpa using hi
        simp [H9Continue.startup,ht])]
      exact sum_congr rfl fun i hi => by
        simp [H9Continue.startup,Nat.le_of_lt_succ (mem_range.mp hi)]
    rw [he]
    exact Expansion.polynomial _ _

end NonLocalLib.Application.H9Continue
