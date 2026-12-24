module

public import NonLocalLib.Kernel.HalfRow
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# A direct quadratic estimate including the free left endpoint

An equation for positive increments is tested at the maximum of the
perturbed error. Only the actual corrected integrand and second moment
must be integrable. There is no assumed comparison principle and no
division by a small tail integral.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.HalfRow
open MeasureTheory Set Filter

structure Horizon (ν : Measure ℝ) (δ : ℝ) : Prop where
  range : ∀ᵐ s ∂ν, s ∈ Icc 0 δ
  finite : Integrable (fun s => s^2) ν
  unit : (∫ s, s^2 ∂ν) = 1

/-- The correction is on the left of the equality. The volume constraint
is imposed separately on [1,1+δ]. -/
structure Solves (ν : Measure ℝ) (v f : ℝ → ℝ) (Ω : Set ℝ := Ico 0 1) : Prop where
  finite : ∀ x ∈ Ω, Integrable (fun s => jump v x s + correction f x s) ν
  body : ∀ x ∈ Ω, (∫ s, jump v x s + correction f x s ∂ν) = f x

variable {ν : Measure ℝ} {u v f : ℝ → ℝ} {x s δ A : ℝ}

theorem Solves.center {Ω : Set ℝ} (h : Solves ν v f Ω) (p : Horizon ν δ) (hx : x ∈ Ω) :
    Integrable (defect v f x) ν ∧ (∫ s, defect v f x s ∂ν) = 0 := by
  have i := p.finite.mul_const (f x)
  refine ⟨(h.finite x hx).sub i, ?_⟩
  unfold defect
  rw [integral_sub (h.finite x hx) i,h.body x hx,integral_mul_const,p.unit,one_mul,sub_self]

theorem jump_max {w : ℝ → ℝ} (hx : x ∈ Ico 0 1) (hs : s ∈ Icc 0 δ)
    (h : ∀ y ∈ Icc 0 (1+δ), w y ≤ w x) :
    0 ≤ jump w x s := by
  have h₁ := hx.1
  have h₂ := hx.2
  have h₃ := hs.1
  have h₄ := hs.2
  apply add_nonneg (sub_nonneg.mpr (h _ ⟨by linarith, by linarith⟩))
  split
  · exact sub_nonneg.mpr (h _ ⟨by linarith,by linarith⟩)
  · exact le_rfl

def perturbed (u v : ℝ → ℝ) (K σ x : ℝ) :=
  σ*(v x - u x) + K*barrier x

theorem jump_perturbed (u v f : ℝ → ℝ) (K σ x s : ℝ) :
    jump (perturbed u v K σ) x s =
      σ * defect v f x s - σ * defect u f x s - K * cost x s := by
  unfold cost defect jump perturbed
  split <;> ring

/-- The extra positive δ² in the coefficient gives strict positivity on
average. This works for a measure with atoms, including at zero. -/
theorem exclude (p : Horizon ν δ) (pos : 0 < δ) (hA : 0 ≤ A)
    (r : Regular δ A u f) (eq : Solves ν v f)
    {σ : ℝ} (sign : |σ| = 1) (hx : x ∈ Ico 0 1)
    (top : ∀ y ∈ Icc 0 (1+δ), perturbed u v ((6*A+1)*δ^2) σ y ≤
      perturbed u v ((6*A+1)*δ^2) σ x) : False := by
  obtain ⟨hi,hz⟩ := eq.center p hx
  have impossible : (∫ s, δ^2 * s^2 ∂ν) ≤ (∫ s, σ * defect v f x s ∂ν) := by
    apply integral_mono_ae (p.finite.const_mul _) (hi.const_mul _)
    filter_upwards [p.range] with s hs
    have jm := jump_max hx hs top
    rw [jump_perturbed _ _ f] at jm
    have low : -(6*A*δ^2 * cost x s) ≤ σ * defect u f x s := by
      apply (abs_le.mp ?_).1
      rw [abs_mul,sign,one_mul]
      exact relative hA r hx hs
    change δ^2*s^2 ≤ σ * defect v f x s
    linarith only [jm,low,mul_le_mul_of_nonneg_left (cost_ge hx.1 hs.1) (sq_nonneg δ)]
  rw [integral_const_mul,integral_const_mul,p.unit,hz,mul_one,mul_zero] at impossible
  exact (sq_pos_of_pos pos).not_ge impossible

/-- For regular data at both ends this gives a constant independent
of the horizon and of the particular positive increment measure. -/
theorem uniform_error (p : Horizon ν δ) (pos : 0 < δ) (small : δ ≤ 1) (hA : 0 ≤ A)
    (r : Regular δ A u f) (eq : Solves ν v f)
    (cont : ContinuousOn (fun x => v x - u x) (Icc 0 (1+δ)))
    (collar : ∀ y ∈ Icc 1 (1+δ), v y = u y) :
    ∀ x ∈ Icc 0 1, |v x-u x| ≤ (8*(6*A+1))*δ^2 := by
  let K := (6*A+1)*δ^2
  have hk : 0 ≤ K := by unfold K; positivity
  have bound (σ : ℝ) (sign : |σ| = 1) (x : ℝ) (hx : x ∈ Icc 0 1) :
      σ*(v x-u x) ≤ (8*(6*A+1))*δ^2 := by
    have hp : ContinuousOn (perturbed u v K σ) (Icc 0 (1+δ)) := by
      unfold perturbed barrier
      exact (continuousOn_const.mul cont).add (by fun_prop)
    have mem : x ∈ Icc 0 (1+δ) := ⟨hx.1,hx.2.trans (le_add_of_nonneg_right pos.le)⟩
    obtain ⟨z,hz,maximum⟩ := isCompact_Icc.exists_isMaxOn ⟨x,mem⟩ hp
    have hz1 : 1 ≤ z := by
      by_contra! h
      exact exclude p pos hA r eq sign ⟨hz.1,h⟩ (fun _ h => maximum h)
    have b : barrier z ≤ 8 := by
      unfold barrier
      have z2 := hz.2.trans (by linarith : 1+δ ≤ 2)
      nlinarith [hz.1]
    calc
      _ ≤ perturbed u v K σ x :=
        le_add_of_nonneg_right (mul_nonneg hk (by unfold barrier; have := hx.1; positivity))
      _ ≤ perturbed u v K σ z := maximum mem
      _ = K * barrier z := by simp [perturbed,collar z ⟨hz1,hz.2⟩]
      _ ≤ K * 8 := mul_le_mul_of_nonneg_left b hk
      _ = _ := by unfold K; ring
  intro x hx
  rw [abs_le]
  have plus := bound 1 (by norm_num) x hx
  have minus := bound (-1) (by norm_num) x hx
  constructor <;> linarith

end NonLocalLib.Kernel.HalfRow
