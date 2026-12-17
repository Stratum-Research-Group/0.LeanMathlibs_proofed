import Desingularization.SemistableReduction.FormalFlows.SpecializationMapClosure
import Desingularization.SemistableReduction.FormalFlows.IntegrallyClosedLift
import Desingularization.SemistableReduction.StableCharts.HenselizationSubalgebras
import Desingularization.SemistableReduction.StableCharts.LevelSetOfConjugates
import Desingularization.SemistableReduction.ChartsOfValuations.TrivialOnBaseHenselization
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.EquivariantActions
open Desingularization.SemistableReduction.EquivariantActions.FieldRangeEnvelope Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.FormalFlows.TowerExtensions Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization.GenericBallPoints Desingularization.SemistableReduction.FormalFlows.TowerExtensions.UnitBallLifting Desingularization.SemistableReduction.EquivariantActions.HenselianRepresentation
  Desingularization.SemistableReduction.EquivariantActions.ChartExtension
namespace IntegrallyClosedEnvelope
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem exists_fraction_repr_of_subset_productChartRing {B₀ : Subalgebra k Ω} {L : IntermediateField k Ω} (R : MonomialChart (normValuation Ω) L)
    (hR : (R.R : Set Ω) = localizationSetAtCenter (normValuation Ω) B₀) {M : ℕ} (d : Fin M → Ω) (U : Finset Ω)
    (hU : (↑U : Set Ω) ⊆ productChartRing R d) :
    ∃ pU qU : Ω → MvPolynomial (Fin M) B₀, ∀ u ∈ U,
      ‖evalAt B₀ d (qU u)‖ = 1 ∧ u = evalAt B₀ d (pU u) / evalAt B₀ d (qU u) := by
  classical
  have hrep : ∀ u ∈ U, ∃ p q : MvPolynomial (Fin M) B₀,
      ‖evalAt B₀ d q‖ = 1 ∧ u = evalAt B₀ d p / evalAt B₀ d q :=
    fun u hu => exists_eq_evalAt_div_of_mem_productChartRing R hR d (hU hu)
  choose! pU qU hpq using hrep
  exact ⟨pU, qU, hpq⟩

theorem exists_preimage_of_mem_adjoin_image {L : IntermediateField k Ω} (Qb : L →ₐ[k] Ω) (s : Set L)
    (x : Algebra.adjoin k ((fun f => Qb f) '' s)) : ∃ y : L, Qb y = x := by
  obtain ⟨y, -, hy⟩ := (mem_adjoin_image_iff Qb _).1 x.2
  exact ⟨y, hy⟩

theorem exists_finset_norm_eq_preserving (hk : ∀ c : k, ‖algebraMap k Ω c‖ ≤ 1) {L : IntermediateField k Ω} (Qb : L →ₐ[k] Ω) (H₀ : Finset L)
    (h1 : ∀ h ∈ H₀, ‖Qb h‖ ≤ 1) (B₀ : Subalgebra k Ω) (hB₀ : ∀ x : B₀, ∃ y : L, Qb y = x) {M : ℕ}
    (U : Finset Ω) (pU qU : Ω → MvPolynomial (Fin M) B₀) :
    ∃ H : Finset L, H₀ ⊆ H ∧ ∀ ϑ : L →ₐ[k] Ω, (∀ h ∈ H, ‖ϑ h‖ = ‖Qb h‖) →
      (∀ y ∈ Algebra.adjoin k (H₀ : Set L), ‖Qb y‖ < 1 → ‖ϑ y‖ < 1) ∧
      ∀ u ∈ U, ∀ α, (∃ h : L, Qb h = (((pU u).coeff α : B₀) : Ω) ∧ ‖ϑ h‖ = ‖Qb h‖) ∧
        (∃ h : L, Qb h = (((qU u).coeff α : B₀) : Ω) ∧ ‖ϑ h‖ = ‖Qb h‖) := by
  classical
  obtain ⟨H, hH0, hTH, hlt⟩ := exists_finset_norm_lt_one_of_norm_eq hk Qb H₀ h1
    (U.biUnion fun u => (pU u).support.image (fun α => Subtype.val ((pU u).coeff α)) ∪
      (qU u).support.image (fun α => Subtype.val ((qU u).coeff α))) (by
      intro t ht
      simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_image] at ht
      obtain ⟨u, -, ⟨α, -, rfl⟩ | ⟨α, -, rfl⟩⟩ := ht
      · exact hB₀ _
      · exact hB₀ _)
  refine ⟨H, hH0, fun ϑ hHn => ⟨hlt ϑ hHn, fun u hu α => ⟨?_, ?_⟩⟩⟩
  · by_cases h0 : (pU u).coeff α = 0
    · exact ⟨0, by rw [h0, map_zero]; rfl, by rw [map_zero, map_zero]⟩
    · obtain ⟨h, hh, he⟩ := hTH _ (Finset.mem_biUnion.2 ⟨u, hu, Finset.mem_union_left _
        (Finset.mem_image.2 ⟨α, MvPolynomial.mem_support_iff.2 h0, rfl⟩)⟩)
      exact ⟨h, he, hHn h hh⟩
  · by_cases h0 : (qU u).coeff α = 0
    · exact ⟨0, by rw [h0, map_zero]; rfl, by rw [map_zero, map_zero]⟩
    · obtain ⟨h, hh, he⟩ := hTH _ (Finset.mem_biUnion.2 ⟨u, hu, Finset.mem_union_right _
        (Finset.mem_image.2 ⟨α, MvPolynomial.mem_support_iff.2 h0, rfl⟩)⟩)
      exact ⟨h, he, hHn h hh⟩

theorem existsIntegrallyClosedEnvelope : ExistsIntegrallyClosedEnvelope (X := X) (Y := Y) := by
  classical
  intro Z j hj D H₀ hctx U hU
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hB, hC, hA, hAk, -, -, hG, hGQ, hR⟩ := hctx
  haveI := hC; haveI := hA; haveI := hAk
  have hk : ∀ c : k, ‖algebraMap k Ω c‖ ≤ 1 := Desingularization.SemistableReduction.EquivariantActions.ChartExtension.norm_algebraMap_le_one hB
  have h1 : ∀ h ∈ H₀, ‖Z.Qb h‖ ≤ 1 := fun h hh => by
    have : Z.Qb h ∈ (Z.R₁.R : Set Ω) := by
      rw [hR]; exact mem_localizationAtCenter_of_mem (Algebra.subset_adjoin ⟨h, hh, rfl⟩)
    exact norm_le_one_of_mem_localRing Z.R₁ _ this
  obtain ⟨pU, qU, hpqU⟩ := exists_fraction_repr_of_subset_productChartRing Z.R₁ hR (Fin.append a Y.c) U hU
  obtain ⟨H, hH0, hH⟩ := exists_finset_norm_eq_preserving hk Z.Qb H₀ h1 _ (exists_preimage_of_mem_adjoin_image Z.Qb _) U pU qU
  refine ⟨H, fun c ϑ C' S hgood hHn => ?_⟩
  obtain ⟨hth, hC', -, -, -, -, -, hS⟩ := hgood
  obtain ⟨hlt, hcf⟩ := hH ϑ hHn
  have hN : ∀ f ∈ ϑ.fieldRange, IsIntegral C'.R f → f ∈ C'.R :=
    (Desingularization.SemistableReduction.Charts.TrivialOnBase.chartsIntegrallyClosed_of_isTrivialOnBase (Desingularization.SemistableReduction.FormalFlows.TowerExtensions.GenericShiftDynamics.normValuation_algebraMap_eq_one hB)) _ C'
  have hSle : C'.R ≤ S := fun f hf => by
    have : f ∈ (S : Set Ω) := by
      rw [hS]; exact Desingularization.SemistableReduction.FormalFlows.LocalHenselizationToricRefinement.mem_localHenselization_of_mem_localizationAtCenter (mem_localizationAtCenter_of_mem hf)
    exact this
  exact exists_integrallyClosed_subalgebra_lift_of_inUnitBall hk Z.Qb ϑ H₀ H _ rfl hH0 hHn hlt Z.R₁ hR C' hC' hN (Fin.append a Y.c) (parameterValues Y (polynomialConstants Z j c)) hGQ
    (isGaussTuple_parameterValues_fieldRange hB Z hj c ϑ hth hG) S hSle U fun u hu =>
      ⟨pU u, qU u, (hpqU u hu).1, (hpqU u hu).2, hcf u hu⟩

end
end IntegrallyClosedEnvelope
end Desingularization.SemistableReduction.EquivariantActions
