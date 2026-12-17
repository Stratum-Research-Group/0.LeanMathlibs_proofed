import Desingularization.LogResolution.FormalFlows.ArrowParameterValues
import Desingularization.LogResolution.FormalFlows.IdentityPrincipleSubalgebra
import Desingularization.LogResolution.StableChartRefinement.HenselizationInProductCharts
import Desingularization.LogResolution.StableChartRefinement.NormValuationBounds
import Desingularization.LogResolution.StableChartRefinement.GaussTupleHeadTail
import Desingularization.LogResolution.ValuationCharts.TrivialValuationExtension
import Desingularization.LogResolution.StableChartRefinement.ChartTowerGround
import Desingularization.LogResolution.StableChartRefinement.ConjugateOfIdentity
import Desingularization.LogResolution.ValuationCharts.TrivialValuationDerivations
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords
open Desingularization.LogResolution.AdditiveWords.FieldRangeComposition Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization.BallPoints Desingularization.LogResolution.PushedBall.ChartDynamics.UnitBallMoves Desingularization.LogResolution.AdditiveWords.IdentityPrinciple
  Desingularization.LogResolution.AdditiveWords.EvaluationAlongAlgHom
namespace AdmissibleLocalSubalgebra
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem exists_aevalOverSubalgebra_div_of_subset {B₀ : Subalgebra k Ω} {L : IntermediateField k Ω} (R : ValuationChart (normValuation Ω) L)
    (hR : (R.R : Set Ω) = centerLocalization (normValuation Ω) B₀) {M : ℕ} (d : Fin M → Ω) (U : Finset Ω)
    (hU : (↑U : Set Ω) ⊆ centerSubalgebraSupAdjoin R d) :
    ∃ pU qU : Ω → MvPolynomial (Fin M) B₀, ∀ u ∈ U,
      ‖aevalOverSubalgebra B₀ d (qU u)‖ = 1 ∧ u = aevalOverSubalgebra B₀ d (pU u) / aevalOverSubalgebra B₀ d (qU u) := by
  classical
  have hrep : ∀ u ∈ U, ∃ p q : MvPolynomial (Fin M) B₀, ‖aevalOverSubalgebra B₀ d q‖ = 1 ∧ u = aevalOverSubalgebra B₀ d p / aevalOverSubalgebra B₀ d q :=
    fun u hu => exists_eq_div_aeval_of_mem_centerSubalgebraAdjoin R hR d (hU hu)
  choose! pU qU hpq using hrep
  exact ⟨pU, qU, hpq⟩

theorem exists_apply_eq_of_mem_adjoin_image {L : IntermediateField k Ω} (Qb : L →ₐ[k] Ω) (s : Set L)
    (x : Algebra.adjoin k ((fun f => Qb f) '' s)) : ∃ y : L, Qb y = x := by
  obtain ⟨y, -, hy⟩ := (mem_adjoin_image_iff Qb _).1 x.2
  exact ⟨y, hy⟩

theorem exists_superset_of_norm_preserving_coeffs [Desingularization.LogResolution.IsPerfectPrimeField k] {L : IntermediateField k Ω} (Qb : L →ₐ[k] Ω) (H₀ : Finset L)
    (h1 : ∀ y ∈ Algebra.adjoin k (groundUnion κg H₀), ‖Qb y‖ ≤ 1) (B₀ : Subalgebra k Ω) (hB₀ : ∀ x : B₀, ∃ y : L, Qb y = x) {M : ℕ}
    (U : Finset Ω) (pU qU : Ω → MvPolynomial (Fin M) B₀) :
    ∃ H : Finset L, H₀ ⊆ H ∧ ∀ ϑ : L →ₐ[k] Ω, (∀ h ∈ H, ‖ϑ h‖ = ‖Qb h‖) → (∀ y ∈ Algebra.adjoin k (groundUnion κg H₀), ‖ϑ y‖ ≤ 1) →
      (∀ y ∈ Algebra.adjoin k (groundUnion κg H₀), ‖Qb y‖ < 1 → ‖ϑ y‖ < 1) ∧
      ∀ u ∈ U, ∀ α, (∃ h : L, Qb h = (((pU u).coeff α : B₀) : Ω) ∧ ‖ϑ h‖ = ‖Qb h‖) ∧
        (∃ h : L, Qb h = (((qU u).coeff α : B₀) : Ω) ∧ ‖ϑ h‖ = ‖Qb h‖) := by
  classical
  obtain ⟨q, _, _, hk⟩ := LocalUniformizationCharts.exists_prime_charP_and_algebraMap_mem_bot k Ω
  obtain ⟨H, hlt⟩ := GroundAdjunction.exists_finset_norm_lt_one_preserved hk Qb H₀ h1
  choose g hg using hB₀
  refine ⟨H₀ ∪ H ∪ U.biUnion fun u => (pU u).support.image (fun α => g ((pU u).coeff α)) ∪
      (qU u).support.image (fun α => g ((qU u).coeff α)), fun h hh => by simp [hh],
    fun ϑ hHn hle => ⟨hlt ϑ (fun h hh => hHn h (by simp [hh])) hle, fun u hu α => ⟨?_, ?_⟩⟩⟩
  · by_cases h0 : (pU u).coeff α = 0
    · exact ⟨0, by rw [h0, map_zero]; rfl, by rw [map_zero, map_zero]⟩
    · exact ⟨_, hg _, hHn _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨u, hu, Finset.mem_union_left _
        (Finset.mem_image.2 ⟨α, MvPolynomial.mem_support_iff.2 h0, rfl⟩)⟩))⟩
  · by_cases h0 : (qU u).coeff α = 0
    · exact ⟨0, by rw [h0, map_zero]; rfl, by rw [map_zero, map_zero]⟩
    · exact ⟨_, hg _, hHn _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨u, hu, Finset.mem_union_right _
        (Finset.mem_image.2 ⟨α, MvPolynomial.mem_support_iff.2 h0, rfl⟩)⟩))⟩

theorem existsAdmissibleLocalSubalgebra : ExistsAdmissibleLocalSubalgebra (X := X) (Y := Y) := by
  classical
  intro Z j hj D H₀ hctx U hU
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hB, hC, hA, hAk, -, -, hG, hGQ, hR⟩ := hctx
  haveI := hC; haveI := hA; haveI := hAk
  have h1 : ∀ y ∈ Algebra.adjoin k (groundUnion κg H₀), ‖Z.Qb y‖ ≤ 1 := fun y hy =>
    norm_le_one_of_mem_centerRing Z.R₁ _ (GroundAdjunction.mem_centerRing_of_mem_adjoin Z.Qb Z.R₁ H₀ hR hy)
  obtain ⟨pU, qU, hpqU⟩ := exists_aevalOverSubalgebra_div_of_subset Z.R₁ hR (Fin.append a Y.c) U hU
  obtain ⟨H, hH0, hH⟩ := exists_superset_of_norm_preserving_coeffs Z.Qb H₀ h1 _ (exists_apply_eq_of_mem_adjoin_image Z.Qb _) U pU qU
  refine ⟨H, fun c ϑ C' S hgood hHn => ?_⟩
  obtain ⟨hth, ⟨hC', -, -, hCG⟩, -, -, -, -, -, hS⟩ := hgood
  have hle : ∀ y ∈ Algebra.adjoin k (groundUnion κg H₀), ‖ϑ y‖ ≤ 1 := fun y hy => norm_le_one_of_mem_centerRing C' _ (GroundAdjunction.mem_centerRing_of_mem_adjoin ϑ C' H₀ hC' hy)
  obtain ⟨hlt, hcf⟩ := hH ϑ hHn hle
  have hSle : C'.R ≤ S := fun f hf => by
    obtain ⟨S', hS', hle', -⟩ := (Desingularization.LogResolution.PushedBall.HahnFieldRefinements.chartHenselizationClosed hB.normValuation_algebraMap_eq_one _ _ C' hCG).1
    have : f ∈ (S : Set Ω) := by rw [hS, ← hS']; exact hle' hf
    exact this
  obtain ⟨A, ψ, a1, a2, a3, a4, a5, a6⟩ := exists_subalgebra_hasIdentityPrinciple_isAdmissible Z.Qb ϑ (groundUnion κg H₀) _ rfl hle hlt Z.R₁ hR C' hC' Y.vff.1.isFFiniteSubfield
    (fun x hx => by
      obtain ⟨c, hc, rfl⟩ : x ∈ movedGround κg Z.Qb := Z.movedGround_extendedPoint.symm ▸ hx
      exact Algebra.subset_adjoin ⟨c, Or.inl hc, rfl⟩) Z.chart_isCenterOfFiniteType Z.isFull_extendedPoint_fieldRange
    (Fin.append a Y.c) (arrowParameterValues Y (constantsAtRatio Z j c)) hGQ (isGaussTuple_arrowParameterValues hB Z hj c ϑ hth hG) S hSle U fun u hu =>
      ⟨pU u, qU u, (hpqU u hu).1, (hpqU u hu).2, hcf u hu⟩
  exact ⟨A, ψ, a1, a2, a3, a4, fun h hh => a5 h (Or.inr hh), a6⟩

end
end AdmissibleLocalSubalgebra
end Desingularization.LogResolution.AdditiveWords
