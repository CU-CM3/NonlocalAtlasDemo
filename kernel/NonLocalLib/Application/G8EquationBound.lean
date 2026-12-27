module

public import NonLocalLib.Application.G8EquationClip
public import NonLocalLib.Application.G8EquationPaste
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global bound by truncation of the actual weak minimizer
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.WeightedEq
open MeasureTheory Filter Topology Set Metric
open Module Interior Balls Balls.Variational
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y z p q v w : E} {R r s t a b c d A B C M L K σ : ℝ} {i j k : ℕ}
variable {Ω U : Set E} {u F ψ : E → ℝ} {G : E → E →L[ℝ] ℝ}
variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E}
variable [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]
local notation "dim" => finrank ℝ E
local notation "vol₁" => μ.real (ball (0:E) 1)
variable {γ ρ W : E → ℝ} {ι : Type*} [Fintype ι] {p₀ : ι → E} {g : ι → ℝ}
local notation "m" => μ.restrict Ω
local notation "𝓥" => Lp ℝ 2 m
local notation "𝓓" => Lp (E →L[ℝ] ℝ) 2 m
variable {f : Lp ℝ 2 (μ.restrict Ω) × Lp (E →L[ℝ] ℝ) 2 (μ.restrict Ω)}

local notation "O" => Ω \ range p₀
local notation "J" => LinearIsometryEquiv.symm (InnerProductSpace.toDual ℝ E)

variable [Nontrivial E] [Nonempty ι]

theorem bounded_version (d : Region Ω) (D : Densities μ Ω γ ρ) (Z : LabelData μ Ω γ p₀ a b s)
    (hf : admissible μ Ω γ f) (hv : Stationary μ Ω γ ρ p₀ f)
    (he : ⇑f.1 =ᵐ[m] u) (hc : ContinuousOn u Ω) :
    ∃ M > (0:ℝ), ∀ x ∈ Ω, |u x| ≤ M := by
  obtain ⟨B,hB⟩ := (finite_range (fun i => |u (p₀ i)|)).bddAbove
  let M := |B| + 1
  have hM : 0 < M := by unfold M; positivity
  have hg (i) : u (p₀ i) ∈ Ioo (-M) M := by
    apply abs_lt.mp
    exact (show |u (p₀ i)| ≤ B from hB (mem_range_self i)).trans_lt
      (lt_add_of_le_of_pos (le_abs_self _) one_pos)
  obtain ⟨P⟩ := D.sites d.isOpen Z
  obtain ⟨x,rfl⟩ := D.covers hf
  let g := fun i => D.scale.evaluate (P i) x
  have hm := (D.scale.first_variation P g x (fun _ => rfl)).mpr (by
    intro w hw
    rw [← D.pair]
    exact hv _ (D.finite w) hw)
  have h₀ := clip_minimum D.scale d P (D.collars Z) (show -M ≤ M by linarith)
    x (fun _ => rfl) hm he hc Z.interior hg
  refine ⟨M,hM,?_⟩
  apply pointwise_on_open (μ:=μ) d.isOpen hc.abs continuousOn_const
  filter_upwards [h₀] with y hy
  exact abs_le.mpr hy

end NonLocalLib.Application.G8.WeightedEq
