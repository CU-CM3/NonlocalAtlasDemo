module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Conservative pairwise updates on the integer lattice

A monotone two-point flux and a row CFL bound give an order-preserving map.
For two states whose difference is summable, conservation is proved on the
difference of their fluxes. The states themselves may have nonzero limits at
infinity. An application to a shift gives a total variation estimate on ℤ.
-/

@[expose] public section

noncomputable section
namespace NonLocalLib.Kernel.ConservativeStep

open Set

variable {ι : Type*} {a b A B : ℝ} {g : ℝ → ℝ → ℝ} {u v : ℤ → ℝ}

/-- Monotonicity and separate one-sided Lipschitz bounds on a value interval. -/
structure Flux (g : ℝ → ℝ → ℝ) (a b A B : ℝ) : Prop where
  first : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → ∀ z ∈ Icc a b,
    0 ≤ g y z - g x z ∧ g y z - g x z ≤ A * (y - x)
  second : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → ∀ z ∈ Icc a b,
    0 ≤ g z x - g z y ∧ g z x - g z y ≤ B * (y - x)

/-- Each coefficient includes the time step. -/
structure Stencil (ι : Type*) where
  active : Finset ι
  offset : ι → ℤ
  coeff : ι → ℝ
  nonneg : ∀ k ∈ active, 0 ≤ coeff k

namespace Stencil

variable (s : Stencil ι)

def cfl (A B : ℝ) : Prop := (∑ k ∈ s.active, s.coeff k) * (A + B) ≤ 1

def step (g : ℝ → ℝ → ℝ) (u : ℤ → ℝ) (i : ℤ) : ℝ :=
  u i - ∑ k ∈ s.active, s.coeff k *
    (g (u i) (u (i + s.offset k)) - g (u (i - s.offset k)) (u i))

theorem step_const (g : ℝ → ℝ → ℝ) (c : ℝ) (i : ℤ) :
    s.step g (fun _ => c) i = c := by
  simp [step]

theorem order (hg : Flux g a b A B) (hc : s.cfl A B)
    (hu : ∀ i, u i ∈ Icc a b) (hv : ∀ i, v i ∈ Icc a b) (huv : u ≤ v) :
    s.step g u ≤ s.step g v := by
  intro i
  unfold step
  have rearrange (x y c d : ℝ) : x - c ≤ y - d ↔ d - c ≤ y - x := by
    constructor <;> intro h <;> linarith
  rw [rearrange, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ k ∈ s.active, s.coeff k * ((A + B) * (v i - u i)) := by
      apply Finset.sum_le_sum
      intro k hk
      rw [← mul_sub]
      apply mul_le_mul_of_nonneg_left _ (s.nonneg k hk)
      have h1 := (hg.first _ (hu i) _ (hv i) (huv i) _ (hu (i + s.offset k))).2
      have h2 := (hg.second _ (hu (i + s.offset k)) _ (hv (i + s.offset k))
        (huv _) _ (hv i)).1
      have h3 := (hg.first _ (hu (i - s.offset k)) _ (hv (i - s.offset k))
        (huv _) _ (hv i)).1
      have h4 := (hg.second _ (hu i) _ (hv i) (huv i) _ (hu (i - s.offset k))).2
      linarith only [h1, h2, h3, h4]
    _ ≤ _ := by
      rw [← Finset.sum_mul, ← mul_assoc]
      exact mul_le_of_le_one_left (sub_nonneg.mpr (huv i)) hc

theorem range (hg : Flux g a b A B) (hc : s.cfl A B) (hu : ∀ i, u i ∈ Icc a b) :
    ∀ i, s.step g u i ∈ Icc a b := by
  have hab := (hu 0).1.trans (hu 0).2
  have ha : ∀ _ : ℤ, a ∈ Icc a b := fun _ => ⟨le_rfl, hab⟩
  have hb : ∀ _ : ℤ, b ∈ Icc a b := fun _ => ⟨hab, le_rfl⟩
  intro i
  constructor
  · simpa only [step_const] using s.order hg hc (u := fun _ => a) ha hu (fun j => (hu j).1) i
  · simpa only [step_const] using s.order hg hc (v := fun _ => b) hu hb (fun j => (hu j).2) i

/-- Conservation of an ordered, summable difference. Infinite sums of the
two individual states or of their fluxes need not exist. -/
theorem ordered_mass (hg : Flux g a b A B)
    (hu : ∀ i, u i ∈ Icc a b) (hv : ∀ i, v i ∈ Icc a b) (huv : u ≤ v)
    (hd : Summable (fun i => v i - u i)) :
    Summable (fun i => s.step g v i - s.step g u i) ∧
      (∑' i, (s.step g v i - s.step g u i)) = ∑' i, (v i - u i) := by
  let f := fun (k : ι) (i : ℤ) =>
    g (v i) (v (i + s.offset k)) - g (u i) (u (i + s.offset k))
  have hf (k : ι) : Summable (f k) := by
    have hshift : Summable (fun i => v (i + s.offset k) - u (i + s.offset k)) :=
      (Equiv.addRight (s.offset k)).summable_iff.mpr hd
    apply Summable.of_norm_bounded ((hd.mul_left A).add (hshift.mul_left B))
    intro i
    obtain ⟨h1, h2⟩ := hg.first _ (hu i) _ (hv i) (huv i) _ (hv (i + s.offset k))
    obtain ⟨h3, h4⟩ := hg.second _ (hu (i + s.offset k)) _ (hv (i + s.offset k))
      (huv _) _ (hu i)
    simp only [f, Real.norm_eq_abs]
    rw [abs_le]
    constructor <;> linarith only [h1, h2, h3, h4]
  let row := fun k i => s.coeff k * (f k i - f k (i - s.offset k))
  have hback (k : ι) : Summable (fun i => f k (i - s.offset k)) :=
    (Equiv.subRight (s.offset k)).summable_iff.mpr (hf k)
  have hr (k : ι) (_ : k ∈ s.active) : Summable (row k) :=
    ((hf k).sub (hback k)).mul_left _
  have hz : (∑' i, ∑ k ∈ s.active, row k i) = 0 := by
    rw [Summable.tsum_finsetSum hr]
    apply Finset.sum_eq_zero
    intro k _
    have h : (∑' i, f k (i - s.offset k)) = ∑' i, f k i := (Equiv.subRight _).tsum_eq _
    simp only [row, tsum_mul_left, (hf k).tsum_sub (hback k), h, sub_self, mul_zero]
  have he : (fun i => s.step g v i - s.step g u i) =
      fun i => (v i - u i) - ∑ k ∈ s.active, row k i := by
    funext i
    rw [step, step, sub_sub_sub_comm, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    simp only [row, f, sub_add_cancel]
    ring
  rw [he]
  exact ⟨hd.sub (summable_sum hr), by rw [hd.tsum_sub (summable_sum hr), hz, sub_zero]⟩

/-- The maximum/minimum comparison proves ℓ¹ contraction on the full line. -/
theorem contraction (hg : Flux g a b A B) (hc : s.cfl A B)
    (hu : ∀ i, u i ∈ Icc a b) (hv : ∀ i, v i ∈ Icc a b)
    (hd : Summable (fun i => |u i - v i|)) :
    Summable (fun i => |s.step g u i - s.step g v i|) ∧
      (∑' i, |s.step g u i - s.step g v i|) ≤ ∑' i, |u i - v i| := by
  let p := fun i => min (u i) (v i)
  let q := fun i => max (u i) (v i)
  have hp (i) : p i ∈ Icc a b := ⟨le_min (hu i).1 (hv i).1, (min_le_left _ _).trans (hu i).2⟩
  have hq (i) : q i ∈ Icc a b := ⟨(hu i).1.trans (le_max_left _ _), max_le (hu i).2 (hv i).2⟩
  have he : (fun i => q i - p i) = fun i => |u i - v i| :=
    funext fun i => max_sub_min_eq_abs' _ _
  obtain ⟨hs, hmass⟩ := s.ordered_mass hg hp hq
    (fun _ => (min_le_left _ _).trans (le_max_left _ _)) (by rwa [he])
  rw [he] at hmass
  have hdom (i) : |s.step g u i - s.step g v i| ≤ s.step g q i - s.step g p i := by
    have h1 := s.order hg hc hp hu (fun _ => min_le_left _ _) i
    have h2 := s.order hg hc hp hv (fun _ => min_le_right _ _) i
    have h3 := s.order hg hc hu hq (fun _ => le_max_left _ _) i
    have h4 := s.order hg hc hv hq (fun _ => le_max_right _ _) i
    exact abs_sub_le_iff.mpr ⟨sub_le_sub h3 h2, sub_le_sub h4 h1⟩
  have hnew := Summable.of_nonneg_of_le (fun i => abs_nonneg _) hdom hs
  exact ⟨hnew, (hnew.tsum_le_tsum hdom hs).trans_eq hmass⟩

theorem shift (g : ℝ → ℝ → ℝ) (u : ℤ → ℝ) (i : ℤ) :
    s.step g (fun j => u (j+1)) i = s.step g u (i+1) := by
  unfold step
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  dsimp only
  rw [show i + s.offset k + 1 = i + 1 + s.offset k by ring,
    show i - s.offset k + 1 = i + 1 - s.offset k by ring]

/-- Range preservation and nonincrease of total variation after any number
of time steps. The initial variation is required to be finite. -/
theorem iterate (hg : Flux g a b A B) (hc : s.cfl A B) (hu : ∀ i, u i ∈ Icc a b)
    (hd : Summable (fun i => |u (i+1) - u i|)) (n : ℕ) :
    let U := (s.step g)^[n] u
    (∀ i, U i ∈ Icc a b) ∧ Summable (fun i => |U (i+1) - U i|) ∧
      (∑' i, |U (i+1) - U i|) ≤ ∑' i, |u (i+1) - u i| := by
  induction n with
  | zero => exact ⟨hu, hd, le_rfl⟩
  | succ n ih =>
    obtain ⟨hU, htv, hle⟩ := ih
    have h := s.contraction hg hc (u := fun i => (s.step g)^[n] u (i+1))
      (fun i => hU (i+1)) hU htv
    simp only [shift] at h
    rw [Function.iterate_succ_apply']
    exact ⟨s.range hg hc hU, h.1, h.2.trans hle⟩

end Stencil
end NonLocalLib.Kernel.ConservativeStep
