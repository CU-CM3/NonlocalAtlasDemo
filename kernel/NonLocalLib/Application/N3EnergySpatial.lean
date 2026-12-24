module

public import NonLocalLib.Application.N3EnergyContact
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · The physical barrier inequality

Tao, Tian and Du (2017), pp. 289–290, (24) and Lemma 3.7.
For the positive operator of (24) we use b(x)=x²+2x.
Then −Lδ b ≥ 1 on the open interval, independently of
the horizon. We show integrability separately from the
signed comparison for the jump.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N3.Mixed
open MeasureTheory Set Filter Topology Function NonLocalLib.Kernel.HalfRow
open scoped Classical NNReal

local notation "J" => Ioo (0 : ℝ) 1


variable {δ x L : ℝ} {u v : ℝ → ℝ} {k : ℝ → ℝ≥0}

def action (δ : ℝ) (k : ℝ → ℝ≥0) (u : ℝ → ℝ) (x : ℝ) :=
  ∫ y, spatial δ k u x y

def FiniteRows (δ : ℝ) (k : ℝ → ℝ≥0) (u : ℝ → ℝ) : Prop :=
  ∀ x ∈ J, Integrable (spatial δ k u x)

theorem combine_row (a b : ℝ) (hu : Integrable (spatial δ k u x))
    (hv : Integrable (spatial δ k v x)) :
    Integrable (spatial δ k (fun y => a*u y+b*v y) x) ∧
    action δ k (fun y => a*u y+b*v y) x = a*action δ k u x + b*action δ k v x := by
  have e : spatial δ k (fun y => a*u y+b*v y) x =
      fun y => a*spatial δ k u x y + b*spatial δ k v x y := by
    funext y
    simp only [spatial,indicator]
    split <;> ring
  unfold action
  rw [e, integral_add (hu.const_mul a) (hv.const_mul b),integral_const_mul,integral_const_mul]
  exact ⟨(hu.const_mul a).add (hv.const_mul b),rfl⟩

theorem spatial_integrable (p : Radial k δ) (hi : MomentOne k)
    (hL : 0 ≤ L) (hu : Measurable u)
    (h : ∀ y ∈ Icc 0 (1+δ), |u x - u y| ≤ L*|y-x|) : Integrable (spatial δ k u x) := by
  have hk := p.measurable
  have hm : Measurable (spatial δ k u x) := by
    apply Measurable.indicator _ measurableSet_Icc
    fun_prop
  have h1 : Integrable (fun s : ℝ => (k |s| : ℝ)*|s|) := hi
  refine ((h1.comp_sub_right x).const_mul (2*L)).mono' hm.aestronglyMeasurable ?_
  filter_upwards with y
  change ‖spatial δ k u x y‖ ≤ 2*L*((k |y-x| : ℝ)*|y-x|)
  by_cases hy : y ∈ Icc 0 (1+δ)
  · rw [spatial,indicator_of_mem hy,Real.norm_eq_abs,abs_mul,abs_of_nonneg
      (by positivity : 0 ≤ 2*(k |y-x| : ℝ))]
    refine (mul_le_mul_of_nonneg_left (h y hy) (by positivity : 0 ≤ 2*(k |y-x| : ℝ))).trans_eq ?_
    ring
  · rw [spatial,indicator_of_notMem hy,norm_zero]
    positivity

theorem spatial_jump (p : Radial k δ) (hx : x ∈ J)
    (hu : Integrable (spatial δ k u x)) :
    Integrable (jump u x) (increments k) ∧
    (∫ s, jump u x s ∂increments k) = action δ k u x := by
  have e (s : ℝ) (hs : 0 < s) : 2*(k s : ℝ)*jump u x s =
      spatial δ k u x (x+s) + spatial δ k u x (x-s) := by
    have h := coordinates p u (fun _ => 0) ⟨hx.1.le,hx.2⟩ hs
    simpa [correction, reflected] using h
  have h := p.transfer (g := jump u x) (F := fun s =>
    spatial δ k u x (x+s) + spatial δ k u x (x-s))
      ((hu.comp_add_left x).add (hu.comp_sub_left x)).integrableOn e
  exact ⟨h.1,h.2.trans (halves hu x)⟩

theorem barrier_rows (p : Radial k δ) (hi : MomentOne k)
    (hd : 0 < δ) (hx : x ∈ J) :
    Integrable (spatial δ k barrier x) ∧ action δ k barrier x ≤ -1 := by
  have hb : Integrable (spatial δ k barrier x) := by
    apply spatial_integrable (L := 4+δ) p hi (by positivity) (by unfold barrier; fun_prop)
    intro y hy
    rw [show barrier x - barrier y = (x+y+2)*(x-y) by unfold barrier; ring,abs_mul,
      abs_sub_comm x y,abs_of_nonneg (by linarith [hx.1,hy.1] : 0 ≤ x+y+2)]
    exact mul_le_mul_of_nonneg_right (by linarith [hx.2,hy.2]) (abs_nonneg _)
  obtain ⟨hj,he⟩ := spatial_jump p hx hb
  refine ⟨hb,?_⟩
  have h : (∫ s, s^2 ∂increments k) ≤ ∫ s, -jump barrier x s ∂increments k := by
    apply integral_mono_ae p.horizon.finite hj.neg
    filter_upwards [p.horizon.range] with s hs
    exact cost_ge hx.1.le hs.1
  rw [p.horizon.unit, integral_neg, he] at h
  linarith

#print axioms barrier_rows

end NonLocalLib.Application.N3.Mixed
