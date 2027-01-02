module

public import NonLocalLib.Application.P2BodyElastic
public import NonLocalLib.Kernel.PairEnergy
public import NonLocalLib.Kernel.DominatedSlope
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# P2 · Elastic paths with local bounds only at positive times

All fields refer to the same finite body measure. L² representatives
are allowed to vary on null sets at each time. No global integrable
majorant on the full time cylinder is assumed.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P2.Energy

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel.EdgeKernel NonLocalLib.Kernel.Interaction Function

open NonLocalLib.Application.P2.Body NonLocalLib.Kernel.PairEnergy

variable {μ : Measure Vec3} [IsFiniteMeasure μ]

structure Path (μ : Measure Vec3) [IsFiniteMeasure μ] where
  δ : ℝ
  ρ : Vec3 → ℝ
  u : ℝ → Vec3 → Vec3
  v : ℝ → Vec3 → Vec3
  a : ℝ → Vec3 → Vec3
  b : ℝ → Vec3 → Vec3
  U : ℝ → Field μ
  V : ℝ → Field μ
  f : ℝ → Vec3 → Vec3 → Vec3
  T : ℝ → Vec3 → Field μ
  W : Vec3 → Field μ → ℝ

namespace Path

variable (p : Path μ)

def pair (s : ℝ) := localize p.δ (p.f s)
def strain (s : ℝ) := stored p.W p.U p.u s
def motionEnergy (s : ℝ) := kinetic p.ρ p.v s
def density (s : ℝ) (x : Vec3) := p.motionEnergy s x + p.strain s x
def total (s : ℝ) := ∫ x, p.density s x ∂μ
def external (s : ℝ) := ∫ x, ⟪p.v s x,p.b s x⟫ ∂μ
def workRate (s : ℝ) := power p.ρ p.a p.v p.V p.T s

def Envelope (I : Set ℝ) (G : Vec3 → ℝ) : Prop :=
  ∀ᵐ x ∂μ, ∀ s ∈ I, ‖p.v s x‖ ≤ G x ∧ ‖p.ρ x • p.a s x‖ ≤ G x ∧ ‖p.T s x‖ ≤ G x

structure Regular : Prop where
  rho : MemLp p.ρ ∞ μ
  position : ∀ s ≥ 0, ⇑(p.U s) =ᵐ[μ] p.u s
  velocity : ∀ s ≥ 0, ⇑(p.V s) =ᵐ[μ] p.v s
  strains : ∀ s ≥ 0, Integrable (p.strain s) μ
  loads : ∀ s > 0, MemLp (p.b s) 2 μ
  inertia : ∀ s > 0, MemLp (fun x => p.ρ x • p.a s x) 2 μ
  forces : ∀ s > 0, MemLp (uncurry (p.pair s)) 2 (μ.prod μ)
  realize : ∀ s > 0, ∀ᵐ x ∂μ, ⇑(p.T s x) =ᵐ[μ] p.pair s x
  equation : ∀ s > 0, Motion μ (fun x => ball x p.δ) (p.pair s) p.ρ (p.a s) (p.b s)
  paths : ∀ᵐ x ∂μ, ∀ s > 0,
    HasDerivAt (fun r => p.u r x) (p.v s x) s ∧
    HasDerivAt (fun r => p.v r x) (p.a s x) s ∧
    HasFDerivAt (p.W x) (innerSL ℝ (p.T s x)) (bond (p.U s) (p.u s x))
  local_bound : ∀ t > 0, ∃ I ∈ 𝓝 t, I ⊆ Ioi 0 ∧ Convex ℝ I ∧
    ∃ G, MemLp G 2 μ ∧ p.Envelope I G

variable {p} (h : p.Regular)
include h

theorem state_values {s : ℝ} (hs : 0 ≤ s) (x : Vec3) :
    ⇑(bond (p.U s) (p.u s x)) =ᵐ[μ] fun y => p.u s y - p.u s x := by
  filter_upwards [bond_ae (p.U s) (p.u s x), h.position s hs] with y he hy
  rw [he,hy]

theorem square {s : ℝ} (hs : 0 ≤ s) : MemLp (p.v s) 2 μ :=
  (Lp.memLp _).ae_eq (h.velocity s hs)

theorem kinetic_int {s : ℝ} (hs : 0 ≤ s) : Integrable (p.motionEnergy s) μ := by
  have hi : MemLp (fun x => p.ρ x • p.v s x) 2 μ := h.rho.smul (square h hs)
  have hm := integrable_inner (square h hs) hi
  simp_rw [real_inner_smul_right,real_inner_self_eq_norm_sq] at hm
  exact hm.div_const 2

theorem energy_int {s : ℝ} (hs : 0 ≤ s) : Integrable (p.density s) μ :=
  (kinetic_int h hs).add (h.strains s hs)

theorem split {s : ℝ} (hs : 0 ≤ s) : p.total s =
    (∫ x, p.motionEnergy s x ∂μ) + ∫ x, p.strain s x ∂μ :=
  integral_add (kinetic_int h hs) (h.strains s hs)

theorem strong_position {s : ℝ} (hs : 0 < s) : HasDerivAt p.U (p.V s) s := by
  obtain ⟨I,hI,hp,hc,G,hG,he⟩ := h.local_bound s hs
  refine NonLocalLib.Kernel.DominatedSlope.strong (u := p.u) (v := p.v) hc hI
    (fun t ht => h.position t (le_of_lt (hp ht))) (h.velocity s hs.le) hG ?_
  filter_upwards [h.paths,he] with x hx he'
  exact fun t ht => ⟨(hx t (hp ht)).1,(he' t ht).1⟩

end Path

end NonLocalLib.Application.P2.Energy
