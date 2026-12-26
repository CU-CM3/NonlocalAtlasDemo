module

public import NonLocalLib.Application.F4InteriorPositive
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F4, the small-volume consequence on translated balls

For a nonnegative supersolution, a sufficiently small center value
and source force a prescribed small volume of the high level set.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F4.Weak
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical
open Viscosity

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


open NonLocalLib.Kernel NonLocalLib.Kernel.Pucci NonLocalLib.Kernel.Fractional

variable {a b σ s C T r R t A B m : ℝ} {u v q : Space n → ℝ}
  {x y z : Space n} {Ω : Set (Space n)}

variable {θ η : ℝ}

def high (u : X → ℝ) (x : X) (r t : ℝ) := ball x r ∩ {z | t < u z}

def Small (n : ℕ) (a b s θ η : ℝ) :=
  ∀ σ ∈ Ico s 2, ∀ r > (0:ℝ), ∀ C : ℝ, 0 ≤ C → ∀ x : Space n,
  ∀ u : Space n → ℝ, (∀ z, 0 ≤ u z) → Lower a b σ C u (ball x (2*r)) →
  ∀ t > (0:ℝ), u x + C*r^σ ≤ θ*t → volume.real (high u x r t) ≤ η*r^n

theorem center_mass (hu : Measurable u) (x : X) (r t : ℝ) :
    Pucci.tail (recenter u x 0) r t = volume.real (high u x r t) := by
  have hm : MeasurableSet (high u x r t) := measurableSet_ball.inter
    (measurableSet_lt measurable_const hu)
  rw [← (measurePreserving_add_left vol x).measureReal_preimage hm.nullMeasurableSet]
  unfold Pucci.tail
  congr 1
  ext z
  simp [Pucci.level,high,recenter]

theorem small_volume (n : ℕ) [NeZero n] (ha : 0 < a) (hab : a ≤ b) (hs : 0 < s)
    (hη : 0 < η) : ∃ θ ∈ Ioo (0:ℝ) 1, Small n a b s θ η := by
  obtain ⟨K,hK,ε,hε,h⟩ := scaled_distribution n ha hab hs
  have hlim : Tendsto (fun θ : ℝ => K*θ^ε) (𝓝[>] 0) (𝓝 0) := by
    have hlin : Tendsto (fun θ : ℝ => θ) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa [Real.zero_rpow hε.ne'] using
      (tendsto_const_nhds (x := K)).mul (hlin.rpow_const (Or.inr hε.le))
  have hi : ∀ᶠ θ : ℝ in 𝓝[>] 0, θ ∈ Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨θ,⟨hθ,hθ'⟩,ht⟩ := (hi.and
    (hlim.eventually (gt_mem_nhds hη))).exists
  refine ⟨θ,⟨hθ,hθ'⟩,?_⟩
  intro σ hσ r hr C hC x u hn hu t ht' hh
  have hv := hu.recentered (Subset.refl _) 0
  have hn' (z : Space n) : 0 ≤ recenter u x 0 z := by simpa [recenter] using hn (x+z)
  have hq := h σ hσ r hr C hC _ hn' hv _ ht'
  rw [center_mass hu.meas] at hq
  simp only [recenter,add_zero,sub_zero] at hq
  have hs' := Real.rpow_le_rpow (add_nonneg (hn x) (mul_nonneg hC (Real.rpow_nonneg hr.le σ)))
    hh hε.le
  have hcost := mul_le_mul_of_nonneg_left hs' (show 0 ≤ K*r^n*t^(-ε) by positivity)
  rw [Real.mul_rpow hθ.le ht'.le] at hcost
  have he : t^(-ε)*t^ε = 1 := by rw [← Real.rpow_add ht',neg_add_cancel,Real.rpow_zero]
  have hh' := congrArg (fun z => K*r^n*θ^ε*z) he
  linarith [mul_lt_mul_of_pos_right ht (pow_pos hr n)]

theorem Lower.restrict (hu : Lower a b σ C u Ω) {U : Set X} (h : U ⊆ Ω) :
    Lower a b σ C u U :=
  ⟨hu.meas,fun _ hx => hu.lsc _ (h hx),fun _ hx _ hr hd =>
    hu.tests _ (h hx) _ hr (hd.trans h)⟩

theorem Small.local_test [NeZero n] (h : Small n a b s θ η)
    (ha : 0 < a) (hab : a ≤ b) (hs : 0 < s) (hσ : σ ∈ Ico s 2)
    (hr : 0 < r) (hC : 0 ≤ C) (hT : 0 ≤ T) (ht : 0 < t)
    (hu : Lower a b σ C u Ω) (hd : ball x (2*r) ⊆ Ω)
    (hn : ∀ w ∈ ball x (2*r), 0 ≤ u w) (hbnd : ∀ w, u w ≤ B)
    (herr : ∀ w ∈ ball x (2*r), Drain σ u w T)
    (hh : u x + (C+2*b*T)*r^σ ≤ θ*t) :
    volume.real (high u x r t) ≤ η*r^n := by
  have hb := ha.trans_le hab
  have hv := (hu.restrict hd).positive_part hn hbnd (hs.trans_le hσ.1) hσ.2 ha hab herr
  have he : high (positive u) x r t = high u x r t := by
    ext z
    simp [high,positive,lt_max_iff,ht.not_gt]
  have h0 : positive u x = u x := max_eq_left (hn _ (mem_ball_self (by positivity)))
  rw [← he]
  exact h _ hσ _ hr _ (by positivity) x (positive u) (fun _ => le_max_right _ _) hv _ ht (by rwa [h0])

#print axioms small_volume
#print axioms Small.local_test

end NonLocalLib.Application.F4.Weak
