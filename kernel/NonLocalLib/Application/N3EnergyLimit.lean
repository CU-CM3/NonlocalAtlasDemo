module

public import NonLocalLib.Application.N3EnergyTrace
public import NonLocalLib.Application.N3EnergyTransfer
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · Strong convergence in physical L²(Ω)

Tao, Tian and Du (2017), pp. 287–289. The limit is through
positive real horizons and requires only a compatible L² load.
The mean-zero conditions, kernel normalization, energy spaces
and distributional local gradients are on the open interval.
The fixed and corrected equations have unique solutions at
every positive horizon. We need them only for small horizons.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N3.Energy
open MeasureTheory Set Filter Topology Function NonLocalLib.Kernel
open NonLocalLib.Kernel.BondScale NonLocalLib.Kernel.Neumann NonLocalLib.Kernel.Isotropic
open scoped Classical ContDiff RealInnerProductSpace

local notation "J" => Ioo (0 : ℝ) 1
local notation "μ" => volume.restrict J
local notation "X" => Lp ℝ 2 (volume : Measure ℝ)
local notation "Y" => Lp ℝ 2 μ

variable {k : ℝ → ℝ} {f u : Y} {U : ℝ → Y}

theorem norm_limit
    (lim : Tendsto (fun δ => extend (U δ)) (𝓝[>] (0:ℝ)) (𝓝 (extend u))) :
    Tendsto (fun δ => ‖U δ - u‖) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h := ((onBar_lipschitz.continuous.tendsto _).comp lim)
  simp only [comp_def,onBar_extend] at h
  simpa only [sub_self,norm_zero] using (h.sub (tendsto_const_nhds (x := u))).norm

-- claim: N3-t3-5@1
/-- Theorem 3.5. For every compatible L² load and all sufficiently
small positive horizons, a family of mean-zero weak solutions
of (10) converges strongly in L²(Ω) to the weak solution of (17).
The limit has classical zero Neumann traces by LocalEquation.traces. -/
theorem fixed_limit (p : Profile ℝ k) (mono : AntitoneOn k (Ioc 0 1))
    (zero : (∫ x in J, f x) = 0) (localEq : LocalEquation f u)
    (eq : ∀ᶠ δ in 𝓝[>] (0:ℝ), Equation k δ f (U δ)) :
    Tendsto (fun δ => ‖U δ - u‖) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  apply norm_limit
  apply fixedLoadLimit p mono (Lp.memLp f) zero (local_iff.mp localEq)
  filter_upwards [eq,self_mem_nhdsWithin] with δ h hd
  exact ⟨_,(equation_iff p hd EventuallyEq.rfl).mp h,rfl⟩

-- claim: N3-c3-6@1
/-- Corollary 3.6. The conclusion of Theorem 3.5 still holds
with the two reflected integrals of (15) in the load of (16).
Both integrals act on the actual L² representative. The load
retains zero mean by corrected_zero. -/
theorem reflected_limit (p : Profile ℝ k) (mono : AntitoneOn k (Ioc 0 1))
    (zero : (∫ x in J, f x) = 0) (localEq : LocalEquation f u)
    (eq : ∀ᶠ δ in 𝓝[>] (0:ℝ), Equation k δ (corrected k δ f) (U δ)) :
    Tendsto (fun δ => ‖U δ - u‖) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  apply norm_limit
  apply reflectedHorizonLimit p mono (Lp.memLp f) zero (local_iff.mp localEq)
  filter_upwards [eq,self_mem_nhdsWithin] with δ h hd
  exact ⟨_,(equation_iff p hd (corrected_ae p hd f)).mp h,rfl⟩

#print axioms fixed_limit
#print axioms reflected_limit

end NonLocalLib.Application.N3.Energy
