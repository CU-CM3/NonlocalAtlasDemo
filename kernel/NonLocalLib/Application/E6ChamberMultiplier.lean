module

public import NonLocalLib.Application.E6ChamberSpectrum
public import NonLocalLib.Application.E6ChamberDiagonal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The exact modal equation for a Dirichlet resolvent
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder.Trajectories
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {e : HilbertBasis ℕ ℝ H} {a b : ℕ → ℝ} {x y u v : H}

open E6Continue
open E6Continue.Clock (mu mu_pos)
open E6Mild (Resolver width)
open NonLocalLib.Kernel ContractiveExtension E6StepMoment
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {Ω : Set E} {σ m h : ℝ} {hσ : σ ∈ Ioo (0:ℝ) 2}
    {hb : Bornology.IsBounded Ω}
local notation "ν₀" => volume.restrict Ω

variable {D : Modes (Base (volume.restrict Ω))}
  {J : Resolver (volume.restrict Ω)}
  {Z : ℝ → bounded (volume.restrict Ω) → chamber volume Ω hσ}

def Modes.factor (D : Modes H) (σ h : ℝ) (k : ℕ) := h * D.weight σ k

theorem Modes.factor_pos (D : Modes H) (σ : ℝ) (hh : 0 < h) (k : ℕ) :
    0 < D.factor σ h k := mul_pos hh (D.pos σ k)

theorem Modes.factor_limit (D : Modes H) {τ r : ℕ → ℝ}
    (hτ : Tendsto τ atTop (𝓝 σ)) (hr : Tendsto r atTop (𝓝 h)) (k : ℕ) :
    Tendsto (fun n => D.factor (τ n) (r n) k) atTop (𝓝 (D.factor σ h k)) := by
  have ht : Tendsto (fun _ : ℕ => D.val k) atTop (𝓝 (D.val k)) := tendsto_const_nhds
  exact hr.mul (ht.rpow (hτ.div_const 2) (.inl (D.positive k).ne'))

theorem Realization.graph [IsFiniteMeasure (volume.restrict Ω)] (hd : Realization hb D hσ) (ho : IsOpen Ω)
    (hm : 0 < m) (hJ : Resolves volume hb hσ m J Z) (hh : 0 < h)
    (f : bounded (volume.restrict Ω)) :
    Graph D.basis (D.factor σ h) (data (J h f) - data f) (state hm (J h f)) := by
  have S := hJ.scheme ho hm
  intro k
  obtain ⟨P,hP,he⟩ := hd.mode k
  have hx := S.eqn h hh f P
  rw [hP] at hx
  rw [real_inner_comm,hx,← S.trace h hh f,Modes.factor]
  linarith only [congrArg (fun z => -h*z) (he (Z h f))]

end NonLocalLib.Application.E6Cylinder.Trajectories
