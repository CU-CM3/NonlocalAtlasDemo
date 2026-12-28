module

public import NonLocalLib.Application.P2BodyWorkRate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P2 · External work and elastic energy

Silling et al. (2007), Proposition 10.1 on p. 167. K and Φ are the
integrals (62). We keep the time and space requirements visible, in
particular integrability of the power on the space-time cylinder.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P2.Body
open MeasureTheory Filter Topology Set NonLocalLib.Kernel.EdgeKernel Function
open NonLocalLib.Kernel.Interaction Metric
open scoped RealInnerProductSpace

variable {B : Set Vec3} {δ : ℝ} {μ : Measure Vec3} {F : Vec3 → Vec3 → Vec3}
    {Y a b v : Vec3 → Vec3} {ρ : Vec3 → ℝ}

variable [IsFiniteMeasure μ]

def kinetic (ρ : Vec3 → ℝ) (v : ℝ → Vec3 → Vec3) (s : ℝ) (x : Vec3) :=
  ρ x * ‖v s x‖ ^ 2 / 2

def stored (W : Vec3 → Field μ → ℝ) (U : ℝ → Field μ) (u : ℝ → Vec3 → Vec3)
    (s : ℝ) (x : Vec3) := W x (bond (U s) (u s x))

def power (ρ : Vec3 → ℝ) (a v : ℝ → Vec3 → Vec3) (V : ℝ → Field μ)
    (T : ℝ → Vec3 → Field μ) (s : ℝ) (x : Vec3) :=
  ⟪v s x,ρ x • a s x⟫ + ⟪T s x,bond (V s) (v s x)⟫

-- claim: P2-result-4@1
/-- Work equals the kinetic and stored energy integrals for classical
trajectories. The proof computes the Fréchet chain rule for the actual
states, differentiates kinetic energy, derives both integrated power
terms and applies Fubini and the time integral. It does not assume
energy rate identities. Explicit space-time regularity and integrability
are used and are not inferred from a single time slice of (28). -/
theorem elastic_work {t : ℝ} (ht : 0 ≤ t)
    {u v a b : ℝ → Vec3 → Vec3} {U V : ℝ → Field μ} {T : ℝ → Vec3 → Field μ}
    {W : Vec3 → Field μ → ℝ} {f : ℝ → Vec3 → Vec3 → Vec3}
    (pos : ∀ s ∈ Icc 0 t, ⇑(U s) =ᵐ[μ] u s)
    (vel : ∀ s ∈ Icc 0 t, ⇑(V s) =ᵐ[μ] v s)
    (strong : ∀ s ∈ Icc 0 t, HasDerivAt U (V s) s)
    (motion : ∀ s ∈ Icc 0 t, Motion μ (fun x => ball x δ)
      (localize δ (f s)) ρ (a s) (b s))
    (force : ∀ s ∈ Icc 0 t, ∀ᵐ x ∂μ, ⇑(T s x) =ᵐ[μ] localize δ (f s) x)
    (regular : ∀ᵐ x ∂μ, ∀ s ∈ Icc 0 t,
      HasDerivAt (fun r => u r x) (v s x) s ∧
      HasDerivAt (fun r => v r x) (a s x) s ∧
      HasFDerivAt (W x) (innerSL ℝ (T s x)) (bond (U s) (u s x)))
    (hi : ∀ s ∈ Icc 0 t, IntegrableOn (uncurry (f s)) (incident δ) (μ.prod μ))
    (hl : ∀ s ∈ Icc 0 t, Integrable
      (fun z : Vec3 × Vec3 => ⟪v s z.1, localize δ (f s) z.1 z.2⟫) (μ.prod μ))
    (hr : ∀ s ∈ Icc 0 t, Integrable
      (fun z : Vec3 × Vec3 => ⟪v s z.2, localize δ (f s) z.1 z.2⟫) (μ.prod μ))
    (hk : ∀ s ∈ Icc 0 t, Integrable (fun x => ⟪v s x, ρ x • a s x⟫) μ)
    (hb : ∀ s ∈ Icc 0 t, Integrable (fun x => ⟪v s x, b s x⟫) μ)
    (hc : Integrable (uncurry (power ρ a v V T)) ((volume.restrict (Ioc 0 t)).prod μ))
    (hi₀ : Integrable (kinetic ρ v 0) μ) (hit : Integrable (kinetic ρ v t) μ)
    (hw₀ : Integrable (stored W U u 0) μ) (hwt : Integrable (stored W U u t) μ)
    (k₀ : (∫ x, kinetic ρ v 0 x ∂μ) = 0) (w₀ : (∫ x, stored W U u 0 x ∂μ) = 0) :
    (∀ s ∈ Icc 0 t, ∀ x, ⇑(bond (U s) (u s x)) =ᵐ[μ] fun y => u s y - u s x) ∧
    (∫ s in (0:ℝ)..t, ∫ x, ⟪v s x,b s x⟫ ∂μ) =
      (∫ x, kinetic ρ v t x ∂μ) + ∫ x, stored W U u t x ∂μ := by
  constructor
  · intro s hs x
    filter_upwards [bond_ae (U s) (u s x),pos s hs] with y he hy
    rw [he,hy]
  have hd : ∀ᵐ x ∂μ, ∀ s ∈ Icc 0 t,
      HasDerivAt (fun r => kinetic ρ v r x + stored W U u r x) (power ρ a v V T s x) s := by
    filter_upwards [regular] with x hx
    intro s hs
    obtain ⟨h₁,h₂,h₃⟩ := hx s hs
    exact power_density (strong s hs) h₁ h₂ h₃
  have he := integrate_power (e := fun r x => kinetic ρ v r x + stored W U u r x)
    ht (hi₀.add hw₀) (hit.add hwt) hc hd
  rw [integral_add hit hwt,integral_add hi₀ hw₀,k₀,w₀,zero_add,sub_zero] at he
  refine Eq.trans ?_ he
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht] at hs
  have hp := P2Work.internalPower (motion s hs) (symmetry _) (supported _ _)
    (diff_integrable (local_integrable (hi s hs))) (hl s hs) (hr s hs) (hk s hs) (hb s hs)
  obtain ⟨hpi,hpe⟩ := potential_pair _ _ (vel s hs) (force s hs) (hl s hs) (hr s hs)
  dsimp only [power]
  rw [integral_add (hk s hs) hpi,hpe]
  linarith only [hp]

#print axioms elastic_work

end NonLocalLib.Application.P2.Body
