module

public import NonLocalLib.Kernel.NeumannLocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convergence of the weak Neumann problems for varying loads

Self-testing and a uniform Poincaré bound give the energy estimate.
The interval probes identify every strong cluster point by the physical
weak equation, independently of the choice of an extracting sequence.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace NonLocalLib.Kernel.Neumann

open BondScale Isotropic

local notation "J" => Ioo (0 : ℝ) 1
local notation "μ" => volume.restrict J

def Controls (k : ℝ → ℝ) (h C : ℝ) : Prop :=
  ∀ u, Trial k h u → (∫ x in J, u x ^ 2) ≤ C * form J J u k h

theorem inner_eq {f u : ℝ → ℝ} (i : MemLp f 2 μ) (j : MemLp u 2 μ) :
    ⟪i.toLp f, j.toLp u⟫ = ∫ x in J, f x * u x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [i.coeFn_toLp, j.coeFn_toLp] with x hx hy
  rw [hx, hy, Real.inner_apply, mul_comm]

theorem norm_sq {u : ℝ → ℝ} (j : MemLp u 2 μ) : ‖j.toLp u‖ ^ 2 = ∫ x in J, u x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq]
  simp_rw [sq]

theorem Solution.bound {k f u : ℝ → ℝ} {h C : ℝ} (a : Solution k h f u)
    (i : MemLp f 2 μ) (pos : 0 < C) (control : Controls k h C) :
    form J J u k h ≤ C * ‖i.toLp f‖ ^ 2 := by
  have j : MemLp u 2 μ := a.square.memLp.mono_measure Measure.restrict_le_self
  have upper := control u a.toTrial
  rw [← norm_sq j] at upper
  have rhs := real_inner_le_norm (i.toLp f) (j.toLp u)
  rw [inner_eq, ← a.energy] at rhs
  apply le_of_mul_le_mul_left _ pos
  linarith only [upper, mul_le_mul_of_nonneg_left rhs pos.le,
    sq_nonneg (C * ‖i.toLp f‖ - ‖j.toLp u‖)]

variable {k f u₀ : ℝ → ℝ} {w F : ℕ → ℝ → ℝ} {δ : ℕ → ℝ} {C : ℝ}

theorem uniform_energy (sol : ∀ n, Solution k (δ n) (F n) (w n))
    (i : ∀ n, MemLp (F n) 2 μ) (i₀ : MemLp f 2 μ)
    (loads : Tendsto (fun n => (i n).toLp _) atTop (𝓝 (i₀.toLp f)))
    (pos : 0 < C) (control : ∀ n, Controls k (δ n) C) :
    ∃ M, ∀ n, form J J (w n) k (δ n) ≤ M := by
  have lim := (loads.norm.pow 2).const_mul C
  apply uniform_of_eventual (B := C * ‖i₀.toLp f‖ ^ 2 + 1)
  filter_upwards [lim.eventually (gt_mem_nhds (lt_add_one _))] with n hn
  exact ((sol n).bound (i n) pos (control n)).trans hn.le

theorem convergence (p : Profile ℝ k)
    (pos : ∀ n, δ n ∈ Ioc (0 : ℝ) 1) (lim : Tendsto δ atTop (𝓝 0))
    (sol : ∀ n, Solution k (δ n) (F n) (w n)) (target : LocalSolution f u₀)
    (i : ∀ n, MemLp (F n) 2 μ) (i₀ : MemLp f 2 μ)
    (loads : Tendsto (fun n => (i n).toLp _) atTop (𝓝 (i₀.toLp f)))
    (compact : IsCompact (closure (range (fun n => (sol n).square.asLp)))) :
    Tendsto (fun n => (sol n).square.asLp) atTop (𝓝 target.square.asLp) := by
  have a := CompactAt.of_isCompact compact
    (Eventually.of_forall (fun n => subset_closure (mem_range_self n)) : ∀ᶠ n in atTop, (sol n).square.asLp ∈
        closure (range (fun j => (sol j).square.asLp)))
  refine a.tendsto_of_unique target.square.asLp (· = target.square.asLp) ?_ (fun _ _ e => e)
  intro ψ hψ g _ conv
  have sq (n : ℕ) : Square ((w ∘ ψ) n) := (sol (ψ n)).square
  apply target.identify
  · exact limit_mean sq conv measurableSet_Ioo measure_Ioo_lt_top.ne (fun n => (sol (ψ n)).zero)
  · exact limit_outside sq conv measurableSet_Ioo (fun n => (sol (ψ n)).outside)
  · intro q smooth support
    obtain ⟨M, b⟩ := bounds smooth support
    have j : MemLp (test q) 2 μ :=
      (test_square smooth.continuous).memLp.mono_measure Measure.restrict_le_self
    have rhs := (loads.comp hψ).inner (𝕜 := ℝ) (tendsto_const_nhds (x := j.toLp _))
    simp only [Function.comp_apply, inner_eq] at rhs
    have lhs := response_test p b (δ := δ ∘ ψ) (fun n => pos (ψ n)) (lim.comp hψ) sq conv
    simp only [Function.comp_apply, fun n => (sol n).tested p (pos n) smooth support] at lhs
    exact tendsto_nhds_unique lhs rhs

end NonLocalLib.Kernel.Neumann
