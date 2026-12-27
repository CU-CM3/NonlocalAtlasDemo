module

public import NonLocalLib.Application.E6LocalOrderBoundary
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interior solution limits on the entire parameter domain
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue.Spectral.LocalOrder
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open E6Conservation E12Energy Module FourierTransform
open scoped ContDiff RealInnerProductSpace
open E6TimePairing E6Dissipation E6Coercivity E6EulerSpatial
open Variation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {σ c r m a b h p q K B s d δ ε A D : ℝ} {φ ψ w v : E → ℝ} {ξ z : E}
    {S M H : ℕ → ℝ} {V : ℕ → E → ℝ}

variable [Nontrivial E] {P Q : Energy (bond E σ)}
    {J : Resolver (volume : Measure E)} {R : ℕ → Resolver (volume : Measure E)}
    {x y : bounded (volume : Measure E)}

variable {u : bounded (volume : Measure E)}

variable {F : ℕ → Flow (bounded (volume : Measure E))} {t τ : ℝ≥0} {τs : ℕ → ℝ≥0}
    {f g : State E} {fs : ℕ → State E}

variable {Z : ℕ → domain E} {z : domain E} {p : ℝ × ℝ}

def evaluate (p : extended E) (f : State E) (t : ℝ≥0) : State E :=
  if hp : p.val ∈ domain E then solution E (⟨_,hp⟩,f) t else trajectory p.val.1 f t

def includeDomain (z : domain E) : extended E := ⟨z.val,Or.inl z.property⟩

theorem inside_value (z : domain E) (f : State E) (t : ℝ≥0) :
    evaluate (includeDomain z) f t = solution E (z,f) t := by
  have hp : (includeDomain z).val ∈ domain E := z.property
  rw [evaluate,dite_eq_left hp]
  rfl

def face (hm : 0 < m) (hd : (finrank ℝ E:ℝ) * (1-m) ≤ 2) : extended E :=
  ⟨(m,2),Or.inr ⟨rfl,hm,hd⟩⟩

theorem face_value (hm : 0 < m) (hd : (finrank ℝ E:ℝ) * (1-m) ≤ 2) (f : State E)
    (t : ℝ≥0) : evaluate (face hm hd) f t = trajectory m f t := by
  have hn : (face hm hd).val ∉ domain E := fun h => (lt_irrefl (2:ℝ)) h.2.1.2
  rw [evaluate,dite_eq_right hn]
  rfl

theorem along {p : extended E} (hz : Tendsto (fun n => (Z n).val) atTop (𝓝 p.val))
    (hf : Tendsto fs atTop (𝓝 f)) (ht : Tendsto τs atTop (𝓝 t)) :
    Tendsto (fun n => solution E (Z n,fs n) (τs n)) atTop (𝓝 (evaluate p f t)) := by
  rcases p with ⟨⟨m,σ⟩,hp⟩
  rcases hp with hp|⟨he,hm,hd⟩
  · let z : domain E := ⟨(m,σ),hp⟩
    have hz' : Tendsto Z atTop (𝓝 z) := tendsto_subtype_rng.mpr hz
    change Tendsto _ _ (𝓝 (evaluate (includeDomain z) f t))
    rw [inside_value]
    exact (Variation.simultaneous hz').evolve (solved z) (fun n => solved (Z n)) ht hf
  · change σ = 2 at he
    subst σ
    change Tendsto _ _ (𝓝 (evaluate (face hm hd) f t))
    rw [face_value]
    exact ((approach_two hm hz).path (fun n => solved (Z n)) ht hf).1

theorem approximate (p : extended E) (f : State E) (t : ℝ≥0) (he : 0 < ε) :
    ∃ z : domain E, dist z.val p.val < ε ∧ dist (evaluate p f t) (solution E (z,f) t) < ε := by
  have h : ∃ Z : ℕ → domain E, Tendsto (fun n => (Z n).val) atTop (𝓝 p.val) := by
    rcases p.property with hp|⟨he,hm,hd⟩
    · exact ⟨fun _ => ⟨_,hp⟩,tendsto_const_nhds⟩
    · have he' : p.val = (p.val.1,2) := Prod.ext rfl he
      refine ⟨interior hm hd,?_⟩
      exact (congrArg (fun p : ℝ × ℝ => 𝓝 p) he').symm ▸ interior_limit hm hd
  obtain ⟨Z,hz⟩ := h
  have ht := along (p:=p) hz (tendsto_const_nhds (x:=f)) (tendsto_const_nhds (x:=t))
  obtain ⟨n,h₁,h₂⟩ := ((Metric.tendsto_nhds.mp hz _ he).and (Metric.tendsto_nhds.mp ht _ he)).exists
  exact ⟨Z n,h₁,(dist_comm _ _).trans_lt h₂⟩

end NonLocalLib.Application.E6Continue.Spectral.LocalOrder
