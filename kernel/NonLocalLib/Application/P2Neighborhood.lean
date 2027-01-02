module

public import NonLocalLib.Application.P2PairedMoment
public import NonLocalLib.Application.P2StateBound
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# P2 — simple material laws and collective effects

The common input is the actual deformation state of (36). The force
is obtained by differentiation in the norm (13). The fluid and solid
are the paper's laws. The opposite-bond law is a separate constructed
example under the general definitions, with zero net local moment.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P2.Constitutive

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel NonLocalLib.Kernel.EdgeKernel
open NonLocalLib.Application.P2Isotropy

open UpperTwist Ordinary

variable {δ k α M : ℝ} {w : ℝ → ℝ}

def OrdinaryResponse (a : Radial δ w M) (k α : ℝ) :=
  Law (potential δ k α w) (scalar a k α) ∧
  (∀ U : State δ, Solid.Admissible δ w U ∧
    scalar a k α U =ᵐ[bonds δ] intensity δ k α w U ∧
    elastic a k α U =ᵐ[bonds δ] force δ k α w U ∧
    (free U → HasFDerivAt (potential δ k α w) (innerSL ℝ (elastic a k α U)) U ∧
      HasFDerivAt (scalarEnergy (potential δ k α w))
        (innerSL ℝ (scalar a k α U)) (lengths U))) ∧
  (∀ r : ℝ, ∃ B : ℝ, ∀ U : State δ, ‖U‖ ≤ r → ‖elastic a k α U‖ ≤ B) ∧
  (∀ Y : Vec3 → Vec3, ∀ Q : Vec3 ≃ₗᵢ[ℝ] Vec3,
    energy δ k α w (Q ∘ Y) = energy δ k α w Y ∧
    force δ k α w (Q ∘ Y) = Q ∘ force δ k α w Y) ∧
  ∀ y : Vec3 → Vec3, Continuous y → Function.Injective y → ∀ x,
    let Y := configuration y x
    Noncollapsed Y ∧ Realizes δ (potential δ k α w) (elastic a k α)
      Y (energy δ k α w Y) (force δ k α w Y)

def AngularResponse (δ : ℝ) :=
  (∀ U : State δ, ‖couple δ U‖ ≤ 2 * ‖U‖ ∧
    HasFDerivAt (bend δ) (innerSL ℝ (couple δ U)) U) ∧
  (∀ Y : Vec3 → Vec3, ∀ Q : Vec3 ≃ₗᵢ[ℝ] Vec3,
    bending δ (Q ∘ Y) = bending δ Y ∧ paired (Q ∘ Y) = Q ∘ paired Y) ∧
  ∀ y : Vec3 → Vec3, Continuous y → ∀ x,
    let Y := configuration y x
    Realizes δ (bend δ) (couple δ) Y (bending δ Y) (paired Y) ∧
    Regular δ (fun ξ => crossLeft (Y ξ) (paired Y ξ)) ∧
    (∫ ξ, crossLeft (Y ξ) (paired Y ξ) ∂bonds δ) = 0

def Collective (δ k : ℝ) :=
  Radial δ uniform 1 ∧ Continuous stretch ∧ Function.Injective stretch ∧
  Continuous twist ∧ Function.Injective twist ∧
  configuration stretch 0 = stretch ∧ configuration twist 0 = twist ∧
  (∀ x, ‖twist x‖ = ‖x‖) ∧
  (∀ x, force δ k 0 uniform twist x = 0) ∧
  0 < dilation δ uniform stretch ∧ 0 < bending δ twist ∧
  ∃ S : Set Vec3, S ⊆ ball 0 δ ∧ IsOpen S ∧ 0 < volume S ∧
    ∀ x ∈ S, stretch x = x ∧ twist x = x ∧
      force δ k 0 uniform stretch x ≠ force δ k 0 uniform id x ∧
      ⟪x,-x⟫ < ⟪twist x,twist (-x)⟫ ∧ paired twist x ≠ paired id x

theorem collective_set (hd : 0 < δ) (hk : 0 < k) : Collective δ k := by
  have ho {f : Vec3 → Vec3} (he : f 0 = 0) : configuration f 0 = f := by
    ext x
    simp [configuration,he]
  have ht : stretch 0 = 0 := stretch_fixed le_rfl
  have hs : twist 0 = 0 := twist_fixed le_rfl
  refine ⟨uniform_radial hd,stretch_continuous,stretch_inj,twist_continuous,twist_inj,
    ho ht,ho hs,twist_norm,same_length δ k 0 uniform,dilation_stretch hd,
    twist_energy hd,below δ,fun _ hx => hx.1.1,(below_pos hd).1,(below_pos hd).2,?_⟩
  intro x hx
  have h : x 2 < 0 := hx.1.2
  refine ⟨stretch_fixed h.le,twist_fixed h.le,?_,angle_change hx,?_⟩
  · rw [reference_force]
    exact fluid_affected hd hk hx
  rw [show paired id x = 0 from add_neg_cancel x]
  exact hx.2

-- claim: P2-result-1@2
/-- Definitions 8.1–8.2 and the elastic laws (100)–(105) for bounded
continuous radial influences. At each radius a unilateral stretch and
a length-preserving twist exhibit two distinct collective effects on
an open set of unchanged bonds. The angular energy is additional. -/
theorem neighborhood_laws (hd : 0 < δ) (hk : 0 < k) :
    (∀ (w : ℝ → ℝ) (M : ℝ) (a : Radial δ w M), Continuous w →
      ∀ α : ℝ, 0 ≤ α → OrdinaryResponse a k α) ∧
    AngularResponse δ ∧ Collective δ k := by
  refine ⟨?_,?_,collective_set hd hk⟩
  · intro w M a hw α _
    refine ⟨ordinary_law a k α,fun U => ⟨admissible a U,scalar_ae a U k α,
      stateForce_ae a U k α,fun h =>
        ⟨state_derivative a U h k α,scalar_derivative a U h k α⟩⟩,
      material_bound a k α,ordinary_frame,?_⟩
    intro y hy hi x
    have hn := configuration_zero_iff hi x
    exact ⟨hn,material a hw k α (continuous_state hy x) hn⟩
  refine ⟨fun U => ⟨coupled_bound U,coupled_derivative U⟩,paired_frame,?_⟩
  intro y hy x
  exact ⟨opposite_law δ (continuous_state hy x),paired_moment δ (continuous_state hy x)⟩

#print axioms collective_set
#print axioms neighborhood_laws

end NonLocalLib.Application.P2.Constitutive
