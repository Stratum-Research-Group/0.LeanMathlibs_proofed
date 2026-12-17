import Desingularization.LogResolution.StableChartRefinement.MovedGround
import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionIdentityPrinciple
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.ProductCharts
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.MonomialProperties
import Desingularization.LogResolution.ValuationCharts.PrimeSubfield
import Desingularization.AlgebraicIndependence.EssFiniteTypeIntermediateField
import Desingularization.LogResolution.ThickLocalUniformization.CompleteAlgClosedAmbient
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.GaussTuples
import Desingularization.LogResolution.ValuationCharts.ChartProperties
import Desingularization.LogResolution.ValuationCharts.CenterSubalgebra
import Desingularization.LogResolution.ValuationCharts.PositiveBasisChange
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.FieldCharts
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.LogDerivativeMatrix
import Desingularization.LogResolution.FFiniteResolution.PBasis.PCombinations
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFieldRangeFinrank
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisPropositions
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.ChartRingPBasis
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.PrimeCoordinateIdeal
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
import Desingularization.LogResolution.FunctionFieldModels.FunctionFieldModels
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasis
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisLiftUniqueness
import Desingularization.LogResolution.FFiniteResolution.PBasis.KaehlerBasisOfPBasis
import Desingularization.LogResolution.ThickLocalUniformization.FGClosedUnderComponents
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.MonomialDenominators
import Desingularization.LogResolution.ThickLocalUniformization.SpectralValuationCompletion
import Desingularization.LocalUniformization.ResolutionAndUniformization
open IntermediateField Cardinal
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {κ : Subfield Ω} {K L L' : IntermediateField k Ω}

theorem exists_isAffineModel_of_isGround (hw : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1) (h : Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.IsGround (normValuation Ω) κ K) :
    ∃ A, IsAffineModel κ (normValuation Ω) K A := by
  classical
  obtain ⟨h1, h2, h3, S, hS⟩ := h
  let M : IntermediateField κ Ω := adjoin κ (S : Set Ω)
  haveI : Algebra.EssFiniteType κ M := essFiniteType_iff.2 ⟨S, rfl⟩
  have hKM : ∀ f ∈ K, f ∈ M := fun f hf => (Subfield.closure_le (t := M.toSubfield)).2 (by
    rintro z (hz | hz)
    · exact M.algebraMap_mem ⟨z, hz⟩
    · exact subset_adjoin _ _ hz) (hS hf)
  obtain ⟨t, ht⟩ := Desingularization.LocalCoordinates.AdjoinRepresentation.intermediateField_fg_of_essFiniteType ((LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions.overGround κ K h1).comap M.val)
  refine exists_isAffineModel_of_adjoin hw h1 (fun c hc => ?_) h3 (t.image fun x : M => (x : Ω)) (fun z hz => ?_) fun f hf => ?_
  · rcases eq_or_ne c 0 with rfl | h0
    · simp
    · exact_mod_cast (h2 c hc h0).le
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
    have : x ∈ adjoin κ (t : Set M) := subset_adjoin _ _ hx
    rw [ht] at this; exact this
  · have hle : adjoin κ (t : Set M) ≤ (LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions.overGround κ (adjoin k ((κ : Set Ω) ∪ ↑(t.image fun x : M => (x : Ω))))
        fun c hc => subset_adjoin _ _ (Or.inl hc)).comap M.val :=
      adjoin_le_iff.2 fun x hx => by
        show (x : Ω) ∈ adjoin k ((κ : Set Ω) ∪ ↑(t.image fun x : M => (x : Ω)))
        exact subset_adjoin k _ (Or.inr (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hx)))
    have h5 : (⟨f, hKM f hf⟩ : M) ∈ adjoin κ (t : Set M) := by rw [ht]; exact hf
    exact hle h5

theorem isSmallFiniteTypeOverGround_of_isGround (hw : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1) (h : Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.IsGround (normValuation Ω) κ K) (hs : IsSmall K) :
    IsSmallFiniteTypeOverGround κ K := ⟨exists_isAffineModel_of_isGround hw h, hs⟩

theorem isGaussTuple_of_isGaussTuple_of_pos {N : ℕ} {a : Fin N → Ω} {r : Fin N → ℝ≥0} (hr : ∀ i, 0 < r i) (hG : IsGaussTuple (normValuation Ω) K.val a r) :
    LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions.IsGaussTuple (normValuation Ω) K a := by
  refine ⟨fun i h => ?_, fun P d => ?_⟩
  · have := hG.1 i; rw [h, map_zero] at this; exact (hr i).ne this
  · have := hG.2 P d
    simp only [hG.1]; exact this

omit [IsUltrametricDist Ω] in
theorem mem_adjoin_subfield_iff_mem (h : ∀ c ∈ κ, c ∈ K) (f : Ω) : f ∈ adjoin κ (K : Set Ω) ↔ f ∈ K :=
  ⟨fun hf => (adjoin_le_iff (S := (K : Set Ω)) (T := LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions.overGround κ K h)).2 (fun _ hx => hx) hf,
    fun hf => subset_adjoin _ _ hf⟩

section
variable [Desingularization.LogResolution.IsPerfectPrimeField k]

theorem norm_algebraMap_eq_one_of_ne_zero : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1 := fun c hc => by
  obtain ⟨p, _, _, hk⟩ := LocalUniformizationCharts.exists_prime_charP_and_algebraMap_mem_bot k Ω
  exact congrArg NNReal.toReal (LocalUniformizationCharts.LocalUniformizationCharts.valuation_algebraMap_eq_one (w := normValuation Ω) p hk c hc)

theorem isFFiniteSubfield_of_isAffineModel {A : Subalgebra k Ω} (h : IsAffineModel κ (normValuation Ω) K A) : IsFFiniteSubfield κ := by
  obtain ⟨p, _, _, -⟩ := LocalUniformizationCharts.exists_prime_charP_and_algebraMap_mem_bot k Ω
  exact IsPresentedFunction.isFFiniteSubfield_of_expChar_frobenius_finite p h.1.2.1

theorem IsSmallFiniteTypeOverGround.isFFiniteSubfield (h : IsSmallFiniteTypeOverGround κ K) : IsFFiniteSubfield κ := isFFiniteSubfield_of_isAffineModel h.1.choose_spec

theorem isFFiniteSubfield_of_isCenterOfFiniteType {C : ValuationChart (normValuation Ω) K} (h : C.IsCenterOfFiniteType κ) : IsFFiniteSubfield κ := isFFiniteSubfield_of_isAffineModel h.choose_spec.1

omit [IsUltrametricDist Ω] [Desingularization.LogResolution.IsPerfectPrimeField k] in
theorem isFFiniteSubfield_groundComapSubfield (h : IsFFiniteSubfield κ) (hK : ∀ c ∈ κ, c ∈ K) : IsFFiniteSubfield (groundComapSubfield κ K) :=
  (IsPresentedFunction.isGround_groundIn_iff (γ := κ) (R := K.toSubfield.toSubring) hK).2 h

theorem isCenterOfFiniteType_of_hasMonomialDenominators {A : Subalgebra k Ω} (hA : IsAffineModel κ (normValuation Ω) K A) {C : ValuationChart (normValuation Ω) K} (h : C.HasMonomialDenominators A) : C.IsCenterOfFiniteType κ := by
  obtain ⟨p, _, _, hk⟩ := LocalUniformizationCharts.exists_prime_charP_and_algebraMap_mem_bot k Ω
  exact Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.isCenterOfFiniteType_of_hasMonomialDenominators p hk κ C A hA h

theorem isCenterOfFiniteType_of_isDominatedBy {C C' : ValuationChart (normValuation Ω) K} (h : C.IsCenterOfFiniteType κ) (hle : C.IsDominatedBy C') : C'.IsCenterOfFiniteType κ := by
  obtain ⟨p, _, _, hk⟩ := LocalUniformizationCharts.exists_prime_charP_and_algebraMap_mem_bot k Ω
  exact (LocalUniformizationCharts.LocalUniformizationCharts.chartGroundedOfDenOverOrLE_of_charP p hk κ K C').2 C h hle

theorem corank_eq_numParamCoords {C : ValuationChart (normValuation Ω) K} (h : C.IsCenterOfFiniteType κ) : corank κ K = C.c := by
  obtain ⟨p, _, _, hk⟩ := LocalUniformizationCharts.exists_prime_charP_and_algebraMap_mem_bot k Ω
  exact (LocalUniformizationCharts.LocalUniformizationCharts.trdeg_eq_numCoords_add_residueTrdeg p hk C h _ (mem_adjoin_subfield_iff_mem fun c hc => C.mem_of_mem_centerRing (mem_centerRing_of_isCenterOfFiniteType h c hc))).2.2.symm

theorem corankPos_iff_numParamCoords_pos {C : ValuationChart (normValuation Ω) K} (h : C.IsCenterOfFiniteType κ) : CorankPos κ K ↔ 0 < C.c := by rw [CorankPos, corank_eq_numParamCoords h]

theorem corank_sup_adjoin_of_isGaussVariable {C : ValuationChart (normValuation Ω) K} (h : C.IsCenterOfFiniteType κ) {a : Ω} (ha : IsGaussVariable (normValuation Ω) K a) :
    corank κ (K ⊔ k⟮a⟯) = corank κ K ∧ ∃ C' : ValuationChart (normValuation Ω) (K ⊔ k⟮a⟯), C'.IsCenterOfFiniteType κ := by
  obtain ⟨p, _, _, hk⟩ := LocalUniformizationCharts.exists_prime_charP_and_algebraMap_mem_bot k Ω
  obtain ⟨C', h1, -, h2, -⟩ := LocalUniformizationCharts.LocalUniformizationCharts.exists_productChart_numParamCoords_eq p hk K C a ha ∅
  exact ⟨by rw [corank_eq_numParamCoords (h2 κ h), corank_eq_numParamCoords h, h1], C', h2 κ h⟩

theorem isFull_iff_isFull_adjoinTuple (h : ∃ A, IsAffineModel κ (normValuation Ω) K A) {N : ℕ} {a : Fin N → Ω} {r : Fin N → ℝ≥0} (hr : ∀ i, 0 < r i)
    (hG : IsGaussTuple (normValuation Ω) K.val a r) : IsFull (normValuation Ω) K ↔ IsFull (normValuation Ω) (adjoinTuple K a) := by
  obtain ⟨p, _, _, hk⟩ := LocalUniformizationCharts.exists_prime_charP_and_algebraMap_mem_bot k Ω
  exact LocalUniformizationCharts.LocalUniformizationCharts.isThick_iff_isThick_adjoin_of_isGaussTuple p hk h (isGaussTuple_of_isGaussTuple_of_pos hr hG)

theorem isFull_adjoinTuple (h : ∃ A, IsAffineModel κ (normValuation Ω) K A) (hF : IsFull (normValuation Ω) K) {N : ℕ} {a : Fin N → Ω}
    (hG : IsGaussTuple (normValuation Ω) K.val a 1) : IsFull (normValuation Ω) (adjoinTuple K a) := (isFull_iff_isFull_adjoinTuple h (fun _ => one_pos) hG).1 hF

end

theorem IsLargeHahnField.exists_norm_eq (h : IsLargeHahnField k Ω) : ∀ ρ : ℝ, 0 ≤ ρ → ∃ b : Ω, ‖b‖ = ρ := fun ρ hρ => by
  rcases hρ.eq_or_lt with rfl | hρ'
  · exact ⟨0, norm_zero⟩
  · obtain ⟨b, hb⟩ := h.gauss ⊥ h.sm0 1 (fun _ => ⟨ρ, hρ⟩) fun _ => hρ'
    exact ⟨b 0, congrArg NNReal.toReal (hb.1 0)⟩

theorem IsLargeHahnField.normValuation_algebraMap_eq_one (h : IsLargeHahnField k Ω) : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1 := fun c hc =>
  NNReal.eq (by simpa using h.triv c hc)

theorem IsLargeHahnField.uncountable_residueField (h : IsLargeHahnField k Ω) : ℵ₀ < #(IsLocalRing.ResidueField (normValuation Ω).valuationSubring) :=
  (le_max_right _ _).trans_lt h.sm0

theorem IsLargeHahnField.isSmall_iff_card_lt_card_residueField (h : IsLargeHahnField k Ω) : IsSmall L ↔ #L < #(IsLocalRing.ResidueField (normValuation Ω).valuationSubring) :=
  ⟨fun h' => (le_max_left _ _).trans_lt h', fun h' => max_lt h' h.uncountable_residueField⟩

end Desingularization.LogResolution.PushedBall
