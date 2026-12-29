module
public import NonLocalLib.Application.P19Assemble
public import NonLocalLib.Kernel.OrientedAgreement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Prove the signed trace compatibility using the actual mean trace definition
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.BoundedDeformation
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit NonLocalLib.Application.BoundedTest
variable {d : ℕ} {U : Set (Body d)} {w : Body d → Body d} {p q : Body d}
  {φ ψ : Body d → ℝ}
open NonLocalLib.Kernel.Slicing NonLocalLib.Application.P19.IntegralGeometry
variable {e ξ : Body d} {r : ℝ}
variable {J A : Set (Body d)} {B : Module.Basis (Fin d) ℝ (Body d)}
variable {h : BD U w}
open NonLocalLib.Kernel.SliceLimit (leftSide rightSide jumps)
variable {k : ℕ}
variable {T : TraceCarrier k U w}

theorem inner_agree (T : TraceCarrier k U w) (hd : d = k+1)
    (ho : IsOpen U) (hi : IntegrableOn w U) (he : ‖e‖ = 1)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    Agreement U T.set T.normal w (fun x => ⟪x,e⟫) e σ := by
  refine T.charts.agree (by simpa [Body] using hd) he hσ _ ?_ ho hi
  intro p q
  rw [← inner_sub_left]
  exact (abs_real_inner_le_norm _ _).trans_eq (by rw [he,mul_one])

theorem TraceCarrier.match_one (T : TraceCarrier k U w) (hd : d = k+1)
    (ho : IsOpen U) (hi : IntegrableOn w U) (he : ‖e‖ = 1)
    (F : SectionsFor U w e) : MatchesOne T e := by
  have hp := inner_agree T hd ho hi he (σ:=1) (Or.inl rfl)
  have hm := inner_agree T hd ho hi he (σ:=-1) (Or.inr rfl)
  unfold Agreement at hp hm
  filter_upwards [hp,hm,F.law] with z hp' hm' hv t ht
  let x := point e z t
  have hx : x ∈ U := T.inside ht
  obtain ⟨hn,ha,hr⟩ := hp' t ht hx
  have hl := (hm' t ht hx).2.2
  obtain ⟨p,m,_,h₁,h₂,h₃⟩ := T.traces x ht
  obtain ⟨l,hleft,hright⟩ := hv.1.traces hx
  let b := l + atomValue (F.sites z) (F.atoms z) t
  have hll : Tendsto (fun s => ⟪w (point e z s),e⟫) (sideAt (-1) t) (𝓝 l) := by
    rw [sideAt,ite_eq_right (by norm_num : (-1:ℝ) ≠ 1)]
    exact hleft
  have hrr : Tendsto (fun s => ⟪w (point e z s),e⟫) (sideAt 1 t) (𝓝 b) := by
    rw [sideAt,ite_eq_left rfl]
    exact hright
  refine ⟨l,b,hleft,hright,?_⟩
  change b - l = orientedValue T.normal e (fun y => ⟪T.jump y,e⟫) x
  change ‖T.normal x‖ = 1 at hn
  change ⟪T.normal x,e⟫ ≠ 0 at ha
  have hn' : ‖-T.normal x‖ = 1 := by rw [norm_neg,hn]
  rw [orientedValue,h₃,inner_sub_left]
  split
  · rename_i hz
    have hL := hl _ hn (by change 0 < -1 * ⟪T.normal x,e⟫; linarith) p l h₁ hll
    have hR := hr _ hn' (by rw [inner_neg_left]; linarith) m b h₂ hrr
    linarith
  rename_i hz
  have hu := lt_of_le_of_ne (not_lt.mp hz) ha.symm
  have hL := hl _ hn' (by rw [inner_neg_left]; linarith) m l h₂ hll
  have hR := hr _ hn (by change 0 < 1 * ⟪T.normal x,e⟫; linarith) p b h₁ hrr
  linarith

theorem TraceCarrier.matches (T : TraceCarrier k U w) (hd : d = k+1)
    (ho : IsOpen U) (hi : IntegrableOn w U) (hs : BasisData U w B) : Matches T B := by
  intro i j hn
  obtain ⟨F⟩ := (hs i j hn).fields hn
  exact T.match_one hd ho hi (normalized_norm hn) F

#print axioms inner_agree
#print axioms TraceCarrier.match_one
#print axioms TraceCarrier.matches

end NonLocalLib.Application.P19.BoundedDeformation
