import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.AdicAmbientComparison.ComparisonMap
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.HenselianCriteria.HenselianValuationRing
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.LocalUniformizationTransfer
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.Tilt.SquareRootNorm
open scoped NNReal
open Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.Tilting IntermediateField

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.AmbientLift

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem chart_le {K : IntermediateField k Ω} (C : LocalUniformization.MonomialChart w K) {f : Ω} (hf : f ∈ C.R) : f ∈ valuationRing w K := by
  obtain ⟨B, hB, hR⟩ := C.aff
  have hf' : f ∈ LocalUniformization.valuationCenter w B := by rw [← hR]; exact hf
  obtain ⟨g, hg, h, hh, h1, rfl⟩ := hf'
  exact ⟨(hB.2.2 _).2 ⟨g, hg, h, hh, rfl⟩, by rw [map_div₀, h1, div_one]; exact hB.2.1 g hg⟩

theorem constant_mem {K : IntermediateField k Ω} (C : LocalUniformization.MonomialChart w K) (i : C.Index) : tauConstant w C i ∈ valuationRing w K := by
  rcases i with i | j | l
  · exact chart_le C (C.x_mem i).1
  · exact chart_le C (C.R.add_mem C.R.one_mem (C.y_mem j).1)
  · exact chart_le C (C.W_mem l)

theorem theta_mem {K : IntermediateField k Ω} (C : LocalUniformization.MonomialChart w K) {θ : Ω} {G : Polynomial Ω} (h : IsStandard w C θ G) :
    θ ∈ valuationRing w K := by
  refine chart_le C ?_
  have : θ ∈ LocalUniformization.valuationCenter w (C.base ⊔ Algebra.adjoin (LocalUniformization.valuationRing k w) {θ}) :=
    ⟨θ, (le_sup_right : _ ≤ C.base ⊔ Algebra.adjoin (LocalUniformization.valuationRing k w) {θ}) (Algebra.subset_adjoin rfl), 1, one_mem _, map_one _,
      by rw [div_one]⟩
  rw [← h.2.2.2.2] at this
  exact this

end

variable {p : ℕ} [Fact p.Prime] {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} [MixedCharValuedField p w]

theorem valuation_sub_le {x y : tiltMaximalIdeal p w} (hx : tiltFieldValuation p w x ≤ 1) (hy : tiltFieldValuation p w y ≤ 1) :
    tiltFieldValuation p w (x - y) ≤ max (w (untiltField p w x - untiltField p w y)) (w (p : Ω)) := by
  obtain ⟨a, rfl⟩ := integers_fracValuation.exists_of_le_one hx
  obtain ⟨b, rfl⟩ := integers_fracValuation.exists_of_le_one hy
  rw [← map_sub, fracValuation_algebraMap, untiltField_algebraMap, untiltField_algebraMap, ← valuation_untilt]
  have h := root_sub_le 0 a b
  have e : untilt p w (a - b) = (untilt p w a - untilt p w b) +
      (untilt p w (a - b) - (untilt p w a - untilt p w b)) := by ring
  rw [e]
  exact (w.map_add _ _).trans (max_le_max le_rfl h)

theorem compare_zero (z : tiltMaximalIdeal p w) : ReductionImplications.comparison p (untiltField p w) 0 z = untiltField p w z := by
  change untiltField p w (ReductionImplications.root p 0 z) = _
  rw [ReductionImplications.root_eq, TiltOfAlgebraicClosure.pthRoot_zero]

theorem level_zero {K : IntermediateField k Ω} {n : ℕ} {τf : Fin n → tiltMaximalIdeal p w} (h : ∀ i, untiltField p w (τf i) ∈ K) :
    ReductionImplications.level p (untiltField p w) K τf 0 = K := by
  rw [ReductionImplications.level, sup_eq_left, adjoin_le_iff]
  rintro _ ⟨i, rfl⟩
  change ReductionImplications.comparison p (untiltField p w) 0 (τf i) ∈ K
  rw [compare_zero]; exact h i

theorem flat_zero {K : IntermediateField k Ω} {n : ℕ} {τf : Fin n → tiltMaximalIdeal p w} (h : ∀ i, untiltField p w (τf i) ∈ K)
    {z : tiltMaximalIdeal p w} (hz : z ∈ IsFlatOverValuationRing p w (tiltFieldValuation p w) (untiltField p w) K τf) :
    ∃ a ∈ K, w a ≤ 1 ∧ w (untiltField p w z - a) ≤ tiltToQuotient p w := by
  obtain ⟨a, ha, h1⟩ := hz.2 0
  rw [level_zero h] at ha
  rw [compare_zero, sq_le_iff] at h1
  refine ⟨a, ha, ?_, h1⟩
  have : a = untiltField p w z - (untiltField p w z - a) := by ring
  rw [this]
  exact (w.map_sub _ _).trans (max_le (by rw [norm_fracSharp]; exact hz.1) (h1.trans sqrtNormP_lt_one.le))

theorem TiltDatum.surjective_at_zero {E : ℝ≥0} {K : IntermediateField k Ω} {n : ℕ} {τf : Fin n → tiltMaximalIdeal p w}
    {LL : IntermediateField (TiltOfAlgebraicClosure.completedAlgebraicClosureTilt p w k) (tiltMaximalIdeal p w)} (D : TiltingDatum p w (tiltFieldValuation p w) (untiltField p w) E K τf LL) {a : Ω}
    (ha : a ∈ K) (h1 : w a ≤ 1) : ∃ z ∈ LL, tiltFieldValuation p w z ≤ 1 ∧ w (untiltField p w z - a) ≤ tiltToQuotient p w := by
  obtain ⟨z, hz, h⟩ := D.onto 0 a ((le_sup_left : K ≤ ReductionImplications.level p (untiltField p w) K τf 0) ha) h1
  rw [compare_zero, sq_le_iff] at h
  exact ⟨z, (D.ring z hz.1).2 hz, hz.1, h⟩

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.AmbientLift
