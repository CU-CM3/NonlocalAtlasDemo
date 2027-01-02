module

public import NonLocalLib.Application.M11Kernels
public import NonLocalLib.Kernel.RegionMonotone
public import NonLocalLib.Kernel.ViscousUniqueness
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# M11, properties (3.3)–(3.8) and (3.11)–(3.16) for the stationary triples

The explicit solutions are smooth in space. We verify their flux and
chemical laws in both the spatial and the tested representations and
check the full form domain. For uniqueness we allow the larger weak
comparison class of flows, with no spatial gradient required of a
nonlocal phase.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.M11.Limit

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open Function

open NonLocalLib.Kernel ConservedPhase ViscousPhase RegionField RadialMass
open AbsoluteGraph SelectionLimit PhaseTests

variable {d : ℕ} (D : Region d)

abbrev Path (D : Region d) := Curve (vol D) (Vector D)
abbrev Hess (D : Region d) := Fin d → Vector D

def steady (r s : ℝ) : Path D := flat (vol D) (Vector D) r s

theorem selection_const {r s : ℝ} (h : Supports r s) :
    selection Supports (Const (vol D) r) (Const (vol D) s) := by
  filter_upwards [const_ae (vol D) r,const_ae (vol D) s] with x hx hy
  rwa [hx,hy]

theorem steady_flow {r s : ℝ} (hs : Supports r s)
    {B : Field D → Field D → Prop} (hB : B (Const (vol D) r) 0) (τ : ℝ) :
    Flow (grad D) B Supports τ 1 (steady D r s) (fun _ => 0) := by
  have he := flat_weak (grad_const D) (fun _ _ => 0) 1 hs
  refine ⟨continuousOn_const,memLp_const _,he.pde,ae_of_all _ fun _ => ?_,?_⟩
  · refine ⟨grad_const D _,selection_const D hs,?_⟩
    simpa [steady,flat] using hB
  intro _
  exact ⟨(LipschitzWith.const (Const (vol D) r)).lipschitzOnWith.absolutelyContinuousOnInterval,
    ae_of_all _ fun _ => hasDerivAt_const _ _⟩

def StationaryRegularity (c : Path D) : Prop :=
  StateL2 1 c ∧ MemLp c.u ∞ (time 1) ∧ MemLp c.du ∞ (time 1) ∧
  MemLp (fun _ : ℝ => (0 : Field D)) 2 (time 1) ∧
  (∀ t, HasDerivAt c.u (0 : Field D) t) ∧
  ∃ p q : ℝ → Hess D, MemLp p 2 (time 1) ∧ MemLp q 2 (time 1) ∧
    ∀ t, Neumann D (c.u t) (c.du t) (p t) ∧ Neumann D (c.m t) (c.dm t) (q t) ∧
      lap D (p t) = 0 ∧ lap D (q t) = 0

theorem smooth (r s : ℝ) : StationaryRegularity D (steady D r s) :=
  ⟨⟨memLp_const _,memLp_const _,memLp_const _,memLp_const _,memLp_const _⟩,memLp_const _,
   memLp_const _,memLp_const _,fun _ => hasDerivAt_const _ _,fun _ => 0,fun _ => 0,
   memLp_const _,memLp_const _,fun _ => ⟨neumann_constant D r,neumann_constant D s,
     by simp [lap],by simp [lap]⟩⟩

def StationaryLocal (τ : ℝ) (u : Field D) (c : Path D) : Prop :=
  c.u 0 = u ∧ StationaryRegularity D c ∧ Flow (grad D) (minusLap D) Supports τ 1 c (fun _ => 0) ∧
    ∀ t, c.m t = τ • deriv c.u t - lap D 0 + c.q t

def StationaryNonlocal (τ : ℝ) (K : Kernel d) (u : Field D) (c : Path D) : Prop :=
  c.u 0 = u ∧ StationaryRegularity D c ∧ Flow (grad D) (Bonds K) Supports τ 1 c (fun _ => 0) ∧
  (∀ t, Bonds K (c.u t) 0 ∧ c.m t = τ • deriv c.u t + (0 : Field D) + c.q t) ∧
  MemLp (fun t => Real.sqrt (‖c.u t‖^2 + form K (c.u t) (c.u t))) ∞ (time 1) ∧
  MemLp (fun t => (c.u t,(0 : Field D))) 2 (time 1)

theorem steady_local (τ : ℝ) {r s : ℝ} (hs : Supports r s) :
    StationaryLocal D τ (Const (vol D) r) (steady D r s) :=
  ⟨rfl,smooth D r s,steady_flow D hs (constant_law D r) τ,fun _ => by simp [steady,flat,lap]⟩

theorem steady_nonlocal (τ : ℝ) (K : Kernel d) {r s : ℝ} (hs : Supports r s) :
    StationaryNonlocal D τ K (Const (vol D) r) (steady D r s) :=
  ⟨rfl,smooth D r s,steady_flow D hs (flat_law K r) τ,
    fun _ => ⟨flat_law K r,by simp [steady,flat]⟩,
    memLp_const (Real.sqrt (‖Const (vol D) r‖^2 + form K (Const (vol D) r) (Const (vol D) r))),
    memLp_const (Const (vol D) r,(0 : Field D))⟩

end NonLocalLib.Application.M11.Limit
