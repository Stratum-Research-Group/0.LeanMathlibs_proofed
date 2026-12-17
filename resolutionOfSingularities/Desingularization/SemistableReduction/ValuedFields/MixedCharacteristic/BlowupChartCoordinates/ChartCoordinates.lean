import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.GoodSubfields.StandardCoordinateModel
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.ThinThickDichotomy.HenselizationValueGroup
import Desingularization.SemistableReduction.ValuedFields.Charts.Basic
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ChartNormalForm
open Desingularization.SemistableReduction.RegularModels Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications

section
variable (p : ℕ) {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)
  {Ωf : Type u} [Field Ωf] (wf : Valuation Ωf ℝ≥0) (sh : Ωf →*₀ Ω)

theorem root_zero (z : Ωf) : root p 0 z = z := by
  have h := Function.leftInverse_invFun (f := fun y : Ωf => y ^ p ^ 0) (fun a b h => by simpa using h) z
  simpa [root] using h

theorem cmp_zero (z : Ωf) : ReductionImplications.comparison p sh 0 z = sh z := by
  unfold ReductionImplications.comparison
  rw [root_zero]

theorem level_zero {K : IntermediateField k Ω} {n : ℕ} {τf : Fin n → Ωf} (h : ∀ i, sh (τf i) ∈ K) :
    level p sh K τf 0 = K := by
  unfold level
  refine sup_eq_left.2 (adjoin_le_iff.2 ?_)
  rintro _ ⟨i, rfl⟩
  show ReductionImplications.comparison p sh 0 (τf i) ∈ K
  rw [cmp_zero]
  exact h i

variable {p w wf sh}

theorem exists_close_of_flat {K : IntermediateField k Ω} {n : ℕ} {τf : Fin n → Ωf} (h : ∀ i, sh (τf i) ∈ K)
    {z : Ωf} (hz : z ∈ IsFlatOverValuationRing p w wf sh K τf) : ∃ a ∈ K, IsNearWithinTwo p w sh a z := by
  obtain ⟨a, ha, hlt⟩ := hz.2 0
  rw [level_zero p sh h] at ha
  rw [cmp_zero] at hlt
  exact ⟨a, ha, hlt⟩

theorem lt_one_of_pow_le {t : ℝ≥0} {m : ℕ} {q : ℝ≥0} (hq : q < 1) (h : t ^ m ≤ q) : t < 1 := by
  by_contra hcon
  exact absurd (h.trans_lt hq) (not_lt.2 (one_le_pow₀ (not_lt.1 hcon)))

theorem le_one_of_close (hp : w (p : Ω) < 1) {a : Ω} {z : Ωf} (hz : w (sh z) ≤ 1) (h : IsNearWithinTwo p w sh a z) :
    w a ≤ 1 := by
  have h1 : w (sh z - a) < 1 := lt_one_of_pow_le hp h
  rw [show a = sh z - (sh z - a) by ring]
  exact (w.map_sub _ _).trans (max_le hz h1.le)

end

theorem mem_center {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    {K : IntermediateField k Ω} (C : MonomialChart w K) (i : C.Index) : tauConstant w C i ∈ C.R := by
  rcases i with i | j | l
  · exact (C.x_mem i).1
  · exact add_mem (one_mem _) (C.y_mem j).1
  · exact C.W_mem l

theorem coordinates_spec : HasCoordinates.{u} := by
  intro p _ k _ _ Ω _ _ _ w _ hG K n H LL Lf Cf hS1 e
  obtain ⟨E, τ, τf, -, -, hτ, hD⟩ := hS1.datum
  have hp : w (p : Ω) < 1 := Tilting.MixedCharValuedField.wp_lt
  have hτK : ∀ i, Tilting.untiltField p w (τf i) ∈ K := fun i => by
    rw [hτ i]
    exact (τ i).2.1
  have key : ∀ j, ∃ a : Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications.valuationRing w K,
      IsNearWithinTwo p w (Tilting.untiltField p w) (a : Ω) (tauConstant (Tilting.tiltFieldValuation p w) Cf (e j)) := fun j => by
    have hR := mem_center Cf (e j)
    have h1 : Tilting.tiltFieldValuation p w (tauConstant (Tilting.tiltFieldValuation p w) Cf (e j)) ≤ 1 := Cf.le_one hR
    have hLL : tauConstant (Tilting.tiltFieldValuation p w) Cf (e j) ∈ LL := hS1.model.2.2.1 (Cf.mem_field hR)
    obtain ⟨a, ha, hn⟩ := exists_close_of_flat hτK ((hD.ring _ h1).1 hLL)
    exact ⟨⟨a, ha, le_one_of_close hp (by rw [Tilting.norm_fracSharp]; exact h1) hn⟩, hn⟩
  choose τ₂ hτ₂ using key
  exact ⟨τ₂, hτ₂⟩

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ChartNormalForm
