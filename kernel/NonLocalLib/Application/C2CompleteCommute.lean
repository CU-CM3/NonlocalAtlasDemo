module

public import NonLocalLib.Application.C2CompleteFirst
public import NonLocalLib.Kernel.RadialCommutation
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# C2 · Physical graph convergence for Lemma 5.2

Du, Gunzburger, Lehoucq and Zhou (7 September 2011), PDF
pp. 30–31, (5.16). The displayed limits involve the images
Lu, Lv and Lw. The source fields themselves need no H¹
regularity for these particular limits. Under commutation
and H¹ regularity on both sides, the graph relation also
persists for each small radius and at the local limit.
Continuity or closedness of L is never required.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C2Complete.Sobolev
open MeasureTheory FourierTransform TemperedDistribution Filter Topology Function Real Metric
open NonLocalLib.Kernel NonLocalLib.Kernel.RadialDerivative
open scoped SchwartzMap LineDeriv RealInnerProductSpace

variable {n : ℕ} {Φ Ψ : ℝ → ℝ → ℝ}

/-- A distributional image of the right regularity, including
when the domain is a proper subspace of the ambient space. -/
def image {X : Type*} [AddCommGroup X] [Module ℂ X]
    (L : X →ₗ[ℂ] 𝓢'(R n, ℂ)) (u : X) (hu : MemSobolev 1 2 (L u)) : H n 1 :=
  ⟨L u, hu⟩

def vectorImage {Y : Type*} [AddCommGroup Y] [Module ℂ Y]
    (L : Y →ₗ[ℂ] (Fin n → 𝓢'(R n, ℂ))) (v : Y) (hv : ∀ i, MemSobolev 1 2 (L v i)) :
    Fin n → H n 1 := fun i => ⟨L v i, hv i⟩

-- claim: C2-L5.2@2
/-- Lemma 5.2, equation (5.16), in physical L². For the six
displayed limits it suffices that the scalar and vector images
are in H¹. They need not result from bounded operators. The
two curls coincide. The components are the principal-value
realizations in Proposition 5.6. No limit passes through L. -/
theorem image_limits (P : ∀ ε > 0, Normalized n ε (Φ ε))
    (Q : ∀ ε > 0, Normalized 3 ε (Ψ ε))
    {X Y Z : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup Z] [Module ℂ Z]
    (L : X →ₗ[ℂ] 𝓢'(R n, ℂ)) (M : Y →ₗ[ℂ] (Fin n → 𝓢'(R n, ℂ)))
    (N : Z →ₗ[ℂ] (Fin 3 → 𝓢'(R 3, ℂ)))
    (u : X) (v : Y) (w : Z) (hu : MemSobolev 1 2 (L u))
    (hv : ∀ i, MemSobolev 1 2 (M v i)) (hw : ∀ i, MemSobolev 1 2 (N w i)) :
    FieldLimits Φ (image L u hu) (vectorImage M v hv) ∧ CurlLimit Ψ (vectorImage N w hw) :=
  ⟨field_limits P _ _, curl_limit Q _⟩

/-- A linear graph on physical L², with its commutation law
only for pairs whose two entries are represented by H¹ inputs. -/
structure PhysicalCommutes (Φ : ℝ → ℝ → ℝ) (L : Graph (R n)) : Prop where
  nonlocal : ∀ᶠ ε in 𝓝[>] 0, ∀ i : Fin n, ∀ u v : H n 1,
    L.holds (physicalInput n u) (physicalInput n v) →
    L.holds (forward (family Φ ε) i u) (forward (family Φ ε) i v)
  classical : ∀ i : Fin n, ∀ u v : H n 1,
    L.holds (physicalInput n u) (physicalInput n v) →
    L.holds (localDerivative i u) (localDerivative i v)

theorem PhysicalCommutes.component {L : Graph (R n)}
    (h : PhysicalCommutes Φ L) (P : ∀ ε > 0, Normalized n ε (Φ ε))
    {u v : H n 1} (hu : L.holds (physicalInput n u) (physicalInput n v)) (i : Fin n) :
    Tracked L (fun ε => forward (family Φ ε) i u) (fun ε => forward (family Φ ε) i v)
      (localDerivative i u) (localDerivative i v) :=
  ⟨h.nonlocal.mono (fun _ hh => hh i u v hu), h.classical i u v hu,
    first_moving P i tendsto_const_nhds, first_moving P i tendsto_const_nhds⟩

-- claim: C2-L5.2@2
/-- When both the original input and its image lie in H¹,
commutation implies convergence in the graph of the operator
as well as convergence of the image fields themselves. -/
theorem graph_limits (P : ∀ ε > 0, Normalized n ε (Φ ε))
    (Q : ∀ ε > 0, Normalized 3 ε (Ψ ε))
    {L : Graph (R n)} {M : Graph (R 3)} (h : PhysicalCommutes Φ L)
    (g : PhysicalCommutes Ψ M) {u Lu : H n 1} {v Lv : Fin n → H n 1}
    {w Mw : Fin 3 → H 3 1}
    (hu : L.holds (physicalInput n u) (physicalInput n Lu))
    (hv : ∀ i, L.holds (physicalInput n (v i)) (physicalInput n (Lv i)))
    (hw : ∀ i, M.holds (physicalInput 3 (w i)) (physicalInput 3 (Mw i))) :
    Tracked L (fun ε => divergence (forward (family Φ ε)) v)
      (fun ε => divergence (forward (family Φ ε)) Lv)
      (divergence localDerivative v) (divergence localDerivative Lv) ∧
    Tracked L (fun ε => -(divergence (forward (family Φ ε)) v))
      (fun ε => -(divergence (forward (family Φ ε)) Lv))
      (-(divergence localDerivative v)) (-(divergence localDerivative Lv)) ∧
    (∀ i, Tracked L (fun ε => gradient (forward (family Φ ε)) u i)
      (fun ε => gradient (forward (family Φ ε)) Lu i)
      (gradient localDerivative u i) (gradient localDerivative Lu i)) ∧
    (∀ i, Tracked L (fun ε => -(gradient (forward (family Φ ε)) u i))
      (fun ε => -(gradient (forward (family Φ ε)) Lu i))
      (-(gradient localDerivative u i)) (-(gradient localDerivative Lu i))) ∧
    (∀ i, Tracked M (fun ε => rotation (forward (family Ψ ε)) w i)
      (fun ε => rotation (forward (family Ψ ε)) Mw i)
      (rotation localDerivative w i) (rotation localDerivative Mw i)) := by
  have hd := Tracked.sum Finset.univ (fun i => h.component P (hv i) i)
  simp_rw [divergence_apply]
  exact ⟨hd, hd.neg, h.component P hu, fun i => (h.component P hu i).neg,
    fun i => (g.component Q (hw (i+2)) (i+1)).sub (g.component Q (hw (i+1)) (i+2))⟩

#print axioms image_limits
#print axioms graph_limits

end NonLocalLib.Application.C2Complete.Sobolev
