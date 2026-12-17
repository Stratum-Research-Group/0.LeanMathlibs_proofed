import Desingularization.SemistableReduction.EquivariantFamilies.ChartExtensionData
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.EquivariantActions
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.FormalFlows.TowerExtensions.UnitBallLifting
namespace ChartExtension
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

namespace ChartExtensionData
variable (D : ChartExtensionData k Ω)

def pullbackRing : Subalgebra k Ω := ((productChartRing D.C D.d0).comap D.extendedMap).map (adjoinTuple D.L₁ D.d).val

theorem mem_pullbackRing_iff {x : Ω} : x ∈ D.pullbackRing ↔ ∃ h : x ∈ adjoinTuple D.L₁ D.d, D.extendedMap ⟨x, h⟩ ∈ productChartRing D.C D.d0 := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, hy⟩
  · rintro ⟨h, hy⟩
    exact ⟨⟨x, h⟩, hy, rfl⟩

theorem pullbackRing_le_adjoinTuple : D.pullbackRing ≤ (adjoinTuple D.L₁ D.d).toSubalgebra := fun _ hx => (D.mem_pullbackRing_iff.1 hx).1

def restrictExtendedMap : D.pullbackRing →ₐ[k] Ω := D.extendedMap.comp (Subalgebra.inclusion D.pullbackRing_le_adjoinTuple)

theorem restrictExtendedMap_apply (f : D.pullbackRing) : D.restrictExtendedMap f = D.extendedMap ⟨f, D.pullbackRing_le_adjoinTuple f.2⟩ := rfl

theorem restrictExtendedMap_mem_productChartRing (f : D.pullbackRing) : D.restrictExtendedMap f ∈ productChartRing D.C D.d0 := (D.mem_pullbackRing_iff.1 f.2).2

theorem mem_targetField_of_mem_localRing {y : Ω} (hy : y ∈ D.C.R) : y ∈ D.F := MonomialElements.mem_of_mem_localRing D.C hy

theorem norm_le_one_of_mem_localRing : ∀ y ∈ D.C.R, ‖y‖ ≤ 1 := Desingularization.SemistableReduction.FormalFlows.TowerExtensions.UnitBallLifting.norm_le_one_of_mem_localRing D.C

theorem exists_extendedMap_eq_of_mem_productChartRing {y : Ω} (hy : y ∈ productChartRing D.C D.d0) : ∃ x, D.extendedMap x = y := by
  have hle : D.C.R ⊔ Algebra.adjoin k (Set.range D.d0) ≤ D.extendedMap.fieldRange.toSubalgebra := by
    refine sup_le (fun z hz => ?_) (Algebra.adjoin_le ?_)
    · obtain ⟨x, hx⟩ := D.hFσ z (D.mem_targetField_of_mem_localRing hz)
      exact AlgHom.mem_fieldRange.2
        ⟨IntermediateField.inclusion le_sup_left x, by rw [← hx]; exact D.extendedMap_eq_embedding x _ rfl⟩
    · rintro _ ⟨i, rfl⟩
      exact AlgHom.mem_fieldRange.2 ⟨⟨D.d i, PushedEmbedding.mem_adjoinTuple D.L₁ D.d i⟩, D.extendedMap_eq_targetGaussParameters i _ rfl⟩
  obtain ⟨g, hg, h, hh, hh1, rfl⟩ := hy
  exact AlgHom.mem_fieldRange.1 (div_mem (hle hg) (hle hh))

theorem norm_evalMapped_lt_one_of_norm_evalAt_lt_one (q : MvPolynomial (Fin D.M) D.B₀) (h : ‖evalAt D.B₀ D.d q‖ < 1) :
    ‖evalMapped D.restrictEmbedding D.d0 q‖ < 1 :=
  norm_evalMapped_lt_one (fun i => (D.norm_targetGaussParameters i).le) D.restrictEmbedding q fun α =>
    (D.hσB ⟨_, D.hB₀L _ (q.coeff α).2⟩ (q.coeff α).2).2
      (lt_of_le_of_lt (norm_coeff_le_norm_evalAt D.hB₀L D.hGd q α) h)

theorem norm_evalMapped_le_one (q : MvPolynomial (Fin D.M) D.B₀) : ‖evalMapped D.restrictEmbedding D.d0 q‖ ≤ 1 :=
  Desingularization.SemistableReduction.EquivariantActions.ChartExtension.norm_evalMapped_le_one (fun i => (D.norm_targetGaussParameters i).le) D.restrictEmbedding q fun α =>
    (D.hσB ⟨_, D.hB₀L _ (q.coeff α).2⟩ (q.coeff α).2).1

theorem norm_evalAt_eq_one_of_norm_evalMapped_eq_one (q : MvPolynomial (Fin D.M) D.B₀) (h : ‖evalMapped D.restrictEmbedding D.d0 q‖ = 1) :
    ‖evalAt D.B₀ D.d q‖ = 1 :=
  le_antisymm (norm_evalAt_le_one D.norm_gaussParameters D.hB₀1 q) (not_lt.1 fun hl => by
    have := D.norm_evalMapped_lt_one_of_norm_evalAt_lt_one q hl
    rw [h] at this
    exact lt_irrefl _ this)

theorem ne_zero_of_norm_eq_one {z : Ω} (h : ‖z‖ = 1) : z ≠ 0 := fun h0 => by
  rw [h0, norm_zero] at h
  exact zero_ne_one h

theorem exists_fraction_repr_of_extendedMap_mem (x : adjoinTuple D.L₁ D.d) (hx : D.extendedMap x ∈ productChartRing D.C D.d0) : ∃ p q : MvPolynomial (Fin D.M) D.B₀,
    ‖evalMapped D.restrictEmbedding D.d0 q‖ = 1 ∧ (x : Ω) = evalAt D.B₀ D.d p / evalAt D.B₀ D.d q ∧
      D.extendedMap x = evalMapped D.restrictEmbedding D.d0 p / evalMapped D.restrictEmbedding D.d0 q := by
  obtain ⟨pg, ph, hh, he⟩ := exists_eq_evalAt_div_evalAt hx
  have hc : ∀ (pp : MvPolynomial (Fin D.M) D.C.R) α, ∃ g h : D.B₀, ‖D.restrictEmbedding h‖ = 1 ∧
      ((pp.coeff α : D.C.R) : Ω) = D.restrictEmbedding g / D.restrictEmbedding h := by
    intro pp α
    obtain ⟨g, h, hg, hh, h1, e⟩ := D.hCR _ (pp.coeff α).2
    exact ⟨⟨g, hg⟩, ⟨h, hh⟩, h1, e⟩
  obtain ⟨e1, p, he1, hp⟩ := exists_clear_denominators D.d0 D.restrictEmbedding pg (hc pg)
  obtain ⟨e2, q, he2, hq⟩ := exists_clear_denominators D.d0 D.restrictEmbedding ph (hc ph)
  have hq' : evalMapped D.restrictEmbedding D.d0 (q * MvPolynomial.C e1) = D.restrictEmbedding e2 * evalAt D.C.R D.d0 ph * D.restrictEmbedding e1 := by
    rw [map_mul, hq, evalMapped_C]
  have hp' : evalMapped D.restrictEmbedding D.d0 (p * MvPolynomial.C e2) = D.restrictEmbedding e1 * evalAt D.C.R D.d0 pg * D.restrictEmbedding e2 := by
    rw [map_mul, hp, evalMapped_C]
  have hn : ‖evalMapped D.restrictEmbedding D.d0 (q * MvPolynomial.C e1)‖ = 1 := by
    rw [hq', norm_mul, norm_mul, he1, he2, hh]
    simp
  have hΨ : D.extendedMap x = evalMapped D.restrictEmbedding D.d0 (p * MvPolynomial.C e2) /
      evalMapped D.restrictEmbedding D.d0 (q * MvPolynomial.C e1) := by
    rw [hp', hq', he]
    have := ne_zero_of_norm_eq_one he1
    have := ne_zero_of_norm_eq_one he2
    have := ne_zero_of_norm_eq_one hh
    field_simp
  refine ⟨p * MvPolynomial.C e2, q * MvPolynomial.C e1, hn, ?_, hΨ⟩
  have hA : D.extendedMap (x * D.evalGaussParameters (q * MvPolynomial.C e1)) = D.extendedMap (D.evalGaussParameters (p * MvPolynomial.C e2)) := by
    rw [map_mul, extendedMap_evalGaussParameters, extendedMap_evalGaussParameters, hΨ, div_mul_cancel₀ _ (ne_zero_of_norm_eq_one hn)]
  have hA' := congrArg (fun z : adjoinTuple D.L₁ D.d => (z : Ω)) (D.extendedMap_injective hA)
  simp only [MulMemClass.coe_mul, coe_evalGaussParameters] at hA'
  have h0 : evalAt D.B₀ D.d (q * MvPolynomial.C e1) ≠ 0 := ne_zero_of_norm_eq_one (D.norm_evalAt_eq_one_of_norm_evalMapped_eq_one _ hn)
  rw [eq_div_iff h0]
  exact hA'

end ChartExtensionData
end
end ChartExtension
end Desingularization.SemistableReduction.EquivariantActions
