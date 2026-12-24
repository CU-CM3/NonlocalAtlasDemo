module

public import NonLocalLib.Application.C2CompleteNegative
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# C2 · Compositions with one-point bounded coefficients

Du, Gunzburger, Lehoucq and Zhou (7 September 2011), Corollary
5.5, PDF p. 30, equation (5.15). The Atlas reads a tensor
coefficient as an essentially bounded function of a single
point x, consistently with its use in the formula. The inner
operator gives a physical L² field. The outer one acts from
L² to H⁻¹ and has the pairing proved in outer_pair. There is
no positivity, continuity or ellipticity assumption on the
coefficient.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C2Complete.Sobolev
open MeasureTheory FourierTransform TemperedDistribution Filter Topology Function Real Metric
open NonLocalLib.Kernel NonLocalLib.Kernel.RadialDerivative
open scoped SchwartzMap LineDeriv RealInnerProductSpace

variable {n : ℕ} {Φ Ψ : ℝ → ℝ → ℝ}

abbrev MatrixField (n : ℕ) := Fin n → Fin n → Coeff (R n)

/-- Physical tensor multiplication. -/
def matrixTimes (A : MatrixField n) : (Fin n → Data (R n)) →L[ℂ] (Fin n → Data (R n)) :=
  ContinuousLinearMap.pi fun i => divergence (fun j => multiply (A i j))

theorem matrixTimes_ae (A : MatrixField n) (v : Fin n → Data (R n)) (i : Fin n) :
    ⇑(matrixTimes A v i) =ᵐ[volume] fun x => ∑ j, A i j x * v j x := by
  change ⇑(divergence (fun j => multiply (A i j)) v) =ᵐ[volume] _
  rw [divergence_apply]
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  refine (eventuallyEq_sum fun j _ => multiply_ae (A i j) (v j)).trans ?_
  filter_upwards with x
  simp only [Finset.sum_apply]

/-- The three limiting outer maps are the weak divergence,
gradient, and curl of their L² inputs. -/
theorem weak_divergence (v : Fin n → Data (R n)) :
    (divergence localOuter v).dist =
      ∑ i, ∂_{frame n i} (v i : 𝓢'(R n, ℂ)) := by
  rw [← toDist_apply, divergence_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => (toDist_apply _).trans (local_outer_dist i (v i))

theorem weak_gradient (u : Data (R n)) (i : Fin n) :
    (gradient localOuter u i).dist = ∂_{frame n i} (u : 𝓢'(R n, ℂ)) :=
  local_outer_dist i u

theorem weak_rotation (v : Fin 3 → Data (R 3)) (i : Fin 3) :
    (rotation localOuter v i).dist =
      ∂_{frame 3 (i+1)} (v (i+2) : 𝓢'(R 3, ℂ)) -
      ∂_{frame 3 (i+2)} (v (i+1) : 𝓢'(R 3, ℂ)) := by
  rw [rotation_apply, dist_sub, local_outer_dist, local_outer_dist]

theorem divergence_tensor (P : ∀ ε > 0, Normalized n ε (Φ ε))
    (A : MatrixField n) (u : H n 1) :
    Tendsto (fun ε => divergence (outer (family Φ ε))
      (matrixTimes A (-(gradient (forward (family Φ ε)) u))))
      (𝓝[>] 0) (𝓝 (-(divergence localOuter (matrixTimes A (gradient localDerivative u))))) := by
  have hg := ((first_moving P).gradient (tendsto_const_nhds (x := u))).neg
  have hm := (matrixTimes A).continuous.continuousAt.tendsto.comp hg
  simpa only [Function.comp_apply, map_neg] using (outer_moving P).divergence hm

theorem gradient_scalar (P : ∀ ε > 0, Normalized n ε (Φ ε))
    (a : Coeff (R n)) (v : Fin n → H n 1) :
    Tendsto (fun ε => gradient (outer (family Φ ε))
      (multiply a (-(divergence (forward (family Φ ε)) v))))
      (𝓝[>] 0) (𝓝 (-(gradient localOuter (multiply a (divergence localDerivative v))))) := by
  have hd := ((first_moving P).divergence (tendsto_const_nhds (x := v))).neg
  have hm := (multiply a).continuous.continuousAt.tendsto.comp hd
  simpa only [Function.comp_apply, map_neg] using (outer_moving P).gradient hm

theorem rotation_tensor (Q : ∀ ε > 0, Normalized 3 ε (Ψ ε))
    (B : MatrixField 3) (w : Fin 3 → H 3 1) :
    Tendsto (fun ε => rotation (outer (family Ψ ε))
      (matrixTimes B (rotation (forward (family Ψ ε)) w)))
      (𝓝[>] 0) (𝓝 (rotation localOuter (matrixTimes B (rotation localDerivative w)))) :=
  (outer_moving Q).rotation ((matrixTimes B).continuous.continuousAt.tendsto.comp
    ((first_moving Q).rotation (tendsto_const_nhds (x := w))))

-- claim: C2-C5.5@2
/-- Corollary 5.5, equation (5.15). All three limits hold
in the H⁻¹ norm, for fixed H¹ inputs and physical L∞ tensor
and scalar coefficients. The same interpretation as in
Proposition 5.6 is used: symmetric principal values for the
plus rows and their unique bounded extensions at order zero. -/
theorem second_order (P : ∀ ε > 0, Normalized n ε (Φ ε))
    (Q : ∀ ε > 0, Normalized 3 ε (Ψ ε))
    (A : MatrixField n) (a : Coeff (R n)) (B : MatrixField 3)
    (u : H n 1) (v : Fin n → H n 1) (w : Fin 3 → H 3 1) :
    Tendsto (fun ε => divergence (outer (family Φ ε))
      (matrixTimes A (-(gradient (forward (family Φ ε)) u))))
      (𝓝[>] 0) (𝓝 (-(divergence localOuter (matrixTimes A (gradient localDerivative u))))) ∧
    Tendsto (fun ε => gradient (outer (family Φ ε))
      (multiply a (-(divergence (forward (family Φ ε)) v))))
      (𝓝[>] 0) (𝓝 (-(gradient localOuter (multiply a (divergence localDerivative v))))) ∧
    Tendsto (fun ε => rotation (outer (family Ψ ε))
      (matrixTimes B (rotation (forward (family Ψ ε)) w)))
      (𝓝[>] 0) (𝓝 (rotation localOuter (matrixTimes B (rotation localDerivative w)))) :=
  ⟨divergence_tensor P A u, gradient_scalar P a v, rotation_tensor Q B w⟩

#print axioms matrixTimes_ae
#print axioms weak_divergence
#print axioms weak_rotation
#print axioms second_order

end NonLocalLib.Application.C2Complete.Sobolev
