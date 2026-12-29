module
public import NonLocalLib.Kernel.SliceFieldLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Separate a single exterior crossing from the internal bond cost
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open scoped RealInnerProductSpace
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

variable {d : ℕ} {q : Body d} {U O : Set (Body d)}
variable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V]
variable {w : Body d → V} {z : ℕ → Body d → V}
variable {f J : ℝ → ℝ} {a b M C K ε : ℝ} {δ : ℕ → ℝ}
variable (P : Projection (Body d) V)

def exits (U : Set (Body d)) (ε : ℝ) : Set (Body d × Body d) :=
  {p | p.2 + ε • p.1 ∉ U}

theorem exits_meas (hU : MeasurableSet U) (ε : ℝ) : MeasurableSet (exits U ε) :=
  hU.compl.preimage (measurable_snd.add ((measurable_const (a := ε)).smul measurable_fst))

def Projection.cross (U : Set (Body d)) (C : ℝ) (J f : ℝ → ℝ)
    (ε : ℝ) (w : Body d → V) :=
  (exits U ε).indicator (P.density C J f ε w)

def Projection.exiting (U : Set (Body d)) (C : ℝ) (J f : ℝ → ℝ)
    (ε : ℝ) (w : Body d → V) :=
  ∫⁻ p, P.cross U C J f ε w p
    ∂(volume.restrict (ball (0:Body d) 1)).prod (volume.restrict U)

theorem Projection.single_exit (hj : Measurable J) (hf : Measurable f)
    (hw : Measurable w) (hU : MeasurableSet U) (ε C : ℝ) :
    P.potential U C J f ε w = P.paired U C J f ε w + P.exiting U C J f ε w := by
  let F := P.density C J f ε w
  let G := (exits U ε)ᶜ.indicator F
  have hF := P.meas_density hj hf hw C ε
  have hG : Measurable G := hF.indicator (exits_meas hU ε).compl
  have hX : Measurable (P.cross U C J f ε w) := hF.indicator (exits_meas hU ε)
  have h (ξ x : Body d) :
      U.indicator (fun _ => F (ξ,x)) (x+ε • ξ) = G (ξ,x) := by
    by_cases hy : x+ε • ξ ∈ U <;> simp [G,exits,hy]
  change P.potential U C J f ε w =
    (∫⁻ ξ in ball (0:Body d) 1, ∫⁻ x in U, U.indicator (fun _ => F (ξ,x)) (x+ε • ξ)) + _
  simp_rw [h]
  rw [P.position_first hj hf hw,exiting,lintegral_prod _ hX.aemeasurable,
    ← lintegral_add_left hG.lintegral_prod_right']
  apply lintegral_congr
  intro ξ
  have hg : Measurable (fun x => G (ξ,x)) := hG.comp (measurable_const.prodMk measurable_id)
  rw [← lintegral_add_left hg]
  apply lintegral_congr
  intro x
  by_cases h' : (ξ,x) ∈ exits U ε <;> simp [G,F,cross,h']

theorem Projection.double_exit (hs : P.reversible) (hj : Measurable J) (hf : Measurable f)
    (h₀ : f 0 = 0) (hw : Measurable w) (hU : MeasurableSet U) (hz : ∀ x ∉ U, w x = 0)
    (ε C : ℝ) :
    P.potential univ C J f ε w = P.potential U C J f ε w + P.exiting U C J f ε w := by
  have hs' := P.single_exit hj hf hw hU ε C
  by_cases h : P.paired U C J f ε w = ∞
  · rw [hs',h,top_add,top_add]
    exact top_unique (h ▸ P.paired_le_all hj hf hw U ε C)
  apply (ENNReal.add_left_inj h).mp
  rw [P.bond_count hs hj hf h₀ hw hU hz,two_mul,add_assoc,add_comm (P.exiting _ _ _ _ _ _),← hs']

#print axioms exits_meas
#print axioms Projection.single_exit
#print axioms Projection.double_exit

end NonLocalLib.Kernel.SliceLimit
