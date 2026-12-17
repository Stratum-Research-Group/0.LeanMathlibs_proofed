import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.MonomialTermsOfNormalizedBlowups
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GaussNorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

namespace NormalizedBlowupCharts
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem mapsCoeffsInto_of_isLogTranslation (hTP : TaylorMapExistsUnique vk) {π : IdealSheaf vk K} {R : Subalgebra vk.integer K} (hR : IsPoint R) (c : LogCoordinates R (π R))
    (τ : K →ₐ[k] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K) (h0 : ∀ f, constantCoeff (τ f) = f)
    (hT : IsLogTranslation c 1 τ) : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.MapsCoeffsInto (⇑τ) (R : Set K) := by
  obtain ⟨τ', h0', hT', hk⟩ := (hTP K π R hR c).1 1
  have he : τ = τ' := (hTP K π R hR c).2 τ τ' h0 h0' (fun i => by rw [hT.1 i, hT'.1 i])
    (fun i => by rw [hT.2.1 i, hT'.2.1 i]) (fun i => by rw [hT.2.2 i, hT'.2.2 i])
  subst he
  exact hk R.one_mem

theorem isPoint_and_pullback_boundary_of_dominates (hB : SpecLocalizationProperties vk) (hN : NormalizedBlowupProperties vk) {j : ℕ} (F : EquivariantVarietyWithBoundary vk K j) {I I' : IdealSheaf vk K} {R S : Subalgebra vk.integer K}
    (hI : F.IsAdmissibleIdeal F.X I) (hI' : F.IsAdmissibleIdeal F.X I') (hR : R ∈ normalizedBlowup F.X I) (hS : S ∈ normalizedBlowup F.X I')
    (hd : Dominates S R) :
    IsPoint R ∧ IsPoint S ∧ pullback F.X F.π R ⊆ R ∧ pullback F.X F.π S ⊆ S ∧
      (∀ f ∈ pullback F.X F.π R, f ∈ pullback F.X F.π S) ∧ pullback F.X F.π S ⊆ span S (pullback F.X F.π R) := by
  have hX := F.var
  have hW : IsSeparatedVariety (normalizedBlowup F.X I) := (hN.var hX hI.1).1
  have hW' : IsSeparatedVariety (normalizedBlowup F.X I') := (hN.var hX hI'.1).1
  have hRp := ModelProperties.isPoint_of_isSeparatedVariety hW hR
  have hSp := ModelProperties.isPoint_of_isSeparatedVariety hW' hS
  obtain ⟨R0, h0, d0⟩ := exists_dominates_of_mem_normalizedBlowup hR
  have dS0 := dominates_trans hd d0
  have eR := pullback_eq_span_of_dominates hB hX h0 (hB.pt hRp).1 d0 F.π
  have eS := pullback_eq_span_of_dominates hB hX h0 (hB.pt hSp).1 dS0 F.π
  have hsub : F.π R0 ⊆ R0 := ModelProperties.apply_subset (ModelProperties.isOpenSubspace_self_of_isSeparatedVariety hX) F.idl h0
  refine ⟨hRp, hSp, ?_, ?_, ?_, ?_⟩
  · rw [eR]; exact fun f hf => Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.mem_of_mem_span_of_subset (hsub.trans d0.1) f hf
  · rw [eS]; exact fun f hf => Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.mem_of_mem_span_of_subset (hsub.trans dS0.1) f hf
  · rw [eR, eS]; exact span_subset_span_of_le hd.1 _
  · intro f hf
    rw [eS] at hf
    rw [eR, span_span_of_le hd.1]
    exact hf

theorem exists_logCoordinates_isReparametrization_of_dominates (hB : SpecLocalizationProperties vk) (hN : NormalizedBlowupProperties vk) (hN2 : NormalizedBlowupUniversalProperty vk) (hMo : ModelProperties vk) (hMonomialEqUnitMulTerm : MonomialEqUnitMulTerm vk) (hChartPointTaylorReparam : LogBlowupChartPointTaylorReparam vk)
    {j : ℕ} (F : EquivariantVarietyWithBoundary vk K j) {I I' : IdealSheaf vk K} {R S : Subalgebra vk.integer K} (hI : F.IsAdmissibleIdeal F.X I)
    (hI' : F.IsAdmissibleIdeal F.X I') (hR : R ∈ normalizedBlowup F.X I) (hS : S ∈ normalizedBlowup F.X I') (hd : Dominates S R) {T : Set K}
    (hT : T ⊆ monomials (pullback F.X F.π) R) (hPullbackEqSpan : pullback F.X I' R = span R T) (C : LogCoordinates R (pullback F.X F.π R)) :
    ∃ C' : LogCoordinates S (pullback F.X F.π S), ∀ τ τ', IsTaylorMap (k := k) C.e C.y C.W 1 τ →
      IsTaylorMap (k := k) C'.e C'.y C'.W 1 τ' →
      ∃ cc : (Fin C'.r ⊕ Fin C'.c ⊕ Fin C'.d) → MvPowerSeries (Fin C.r ⊕ Fin C.c ⊕ Fin C.d) K,
        IsReparametrization S cc ∧ ∀ f, τ f = subst cc (τ' f) := by
  obtain ⟨hRp, hSp, hπR, -, hπRS, hπS⟩ := isPoint_and_pullback_boundary_of_dominates hB hN F hI hI' hR hS hd
  obtain ⟨T0, hT0, hf, s, hs, -, hsp⟩ :=
    exists_finite_subset_mem_spec_chart hB hN hN2 hMo F hI hI' hR hS hd (fun t ht => (hT ht).1) hPullbackEqSpan
  have hmf : ∀ t ∈ T0, ∃ a, a ∈ C.monoid ∧ a.1 ≠ 0 ∧ IsUnitIn R (t / monomialTerm C.e a) := fun t ht => by
    obtain ⟨a, ha, ha0, hu⟩ := hMonomialEqUnitMulTerm K (pullback F.X F.π) R hRp C t (hT (hT0 ht)); exact ⟨a, ha, ha0, hu⟩
  choose! af haf using hmf
  obtain ⟨q, n, hq, he⟩ := chart_eq_normalization_adjoin_monomialTerm C hf hs af haf
  rw [he] at hsp
  exact hChartPointTaylorReparam K (pullback F.X F.π) R S hRp hSp hπR hπRS hπS C q n hq hsp

theorem coeffSpan_eq_of_isReparametrization (hSA : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffSpanProperties vk) (hPowerSeriesExtensionProperties : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.PowerSeriesExtensionProperties vk) {S : Subalgebra vk.integer K} {σ σ' : Type}
    [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] (τ : K → MvPowerSeries σ' K)
    (τ' : K → MvPowerSeries σ K) (cc : σ → MvPowerSeries σ' K) (hcc : IsReparametrization S cc)
    (hf : ∀ f, τ f = subst cc (τ' f)) (X : Set K) : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.coeffSpan S τ X = Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.coeffSpan S τ' X := by
  obtain ⟨h, hu⟩ := hcc.2
  obtain ⟨c', hc', hinv⟩ := hPowerSeriesExtensionProperties.inv cc h.symm hcc.1 hu
  refine Set.Subset.antisymm (hSA.coeffSpan_subst_subset hcc.1 hf) (hSA.coeffSpan_subst_subset hc' fun f => ?_)
  rw [hf, hinv]

theorem coeffSpan_subset {R : Subalgebra vk.integer K} {σ : Type} (τ : K → MvPowerSeries σ K) (hk : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.MapsCoeffsInto τ (R : Set K))
    {A : Set K} (hA : A ⊆ R) : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.coeffSpan R τ A ⊆ R := by
  intro g hg
  refine Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.mem_of_mem_span_of_subset ?_ g hg
  rintro x ⟨f, hf, d, rfl⟩
  exact hk f (hA hf) d

end NormalizedBlowupCharts

open Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.NormalizedBlowupCharts in
theorem logBlowupPreservesLocalStructure (k : Type u) [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) (hG2 : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.GradedSubalgebraProperties vk)
    (hN : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties vk) (hN2 : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupUniversalProperty vk) (hMo : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ModelProperties vk) (hPt : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ValuationPointProperties vk)
    (hGC : LogChartNearGoodPoint vk) (hCG : PointsOfLogChartGood vk) (hCS : LogChartBaseChange vk) (hLogChartTaylorExistsUnique : LogChartTaylorExistsUnique vk) (hTP : TaylorMapExistsUnique vk)
    (hMonomialEqUnitMulTerm : MonomialEqUnitMulTerm vk) (hTermMemMonomialsAndNonUnitIff : TermMemMonomialsAndNonUnitIff vk) (hTaylorCoeffSpanOfMemRadical : TaylorCoeffSpanOfMemRadical vk) (hSA : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffSpanProperties vk) (hPowerSeriesExtensionProperties : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.PowerSeriesExtensionProperties vk)
    (hGs : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GaussNormProperties vk) (hChartPointTaylorReparam : LogBlowupChartPointTaylorReparam vk) (hTC : TaylorMapsDifferByReparam vk) : Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.LogBlowupPreservesLocalStructure vk := by
  intro K _ _ j F I I' R S hI hI' hR hS hd hgood hmono
  obtain ⟨T, hT, hPullbackEqSpan⟩ := hmono
  obtain ⟨hRp, hSp, -, hπS', -, -⟩ := isPoint_and_pullback_boundary_of_dominates hB hN F hI hI' hR hS hd
  have hkey := exists_logCoordinates_isReparametrization_of_dominates hB hN hN2 hMo hMonomialEqUnitMulTerm hChartPointTaylorReparam F hI hI' hR hS hd hT hPullbackEqSpan
  have tr : ∀ (C : LogCoordinates R (pullback F.X F.π R)) (τ : K →ₐ[k] MvPowerSeries (Fin C.r ⊕ Fin C.c ⊕ Fin C.d) K),
      (∀ f, constantCoeff (τ f) = f) → IsLogTranslation C 1 τ →
      ∃ (C' : LogCoordinates S (pullback F.X F.π S)) (τ' : K →ₐ[k] MvPowerSeries (Fin C'.r ⊕ Fin C'.c ⊕ Fin C'.d) K),
        (∀ f, constantCoeff (τ' f) = f) ∧ IsLogTranslation C' 1 τ' ∧ Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.MapsCoeffsInto (⇑τ') (S : Set K) ∧
        ∀ X, Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.coeffSpan S (⇑τ) X = Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.coeffSpan S (⇑τ') X := by
    intro C τ h0 hT0
    obtain ⟨C', hC'⟩ := hkey C
    obtain ⟨τ', h0', hT', -⟩ := (hTP K (pullback F.X F.π) S hSp C').1 1
    obtain ⟨cc, hcc, hf⟩ := hC' τ τ' ⟨h0, hT0⟩ ⟨h0', hT'⟩
    exact ⟨C', τ', h0', hT', mapsCoeffsInto_of_isLogTranslation hTP hSp C' τ' h0' hT', coeffSpan_eq_of_isReparametrization hSA hPowerSeriesExtensionProperties (⇑τ) (⇑τ') cc hcc hf⟩
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨C⟩ := hgood
    obtain ⟨τ, h0, hT0, -⟩ := (hTP K (pullback F.X F.π) R hRp C).1 1
    obtain ⟨C', -⟩ := tr C τ h0 hT0
    exact ⟨C'⟩
  · intro A B hA hM
    obtain ⟨C, τ, h0, hT0, hBe⟩ := hM
    have hBe' : B = Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.coeffSpan R (⇑τ) A := hBe
    obtain ⟨C', τ', h0', hT', hk', hDD⟩ := tr C τ h0 hT0
    refine ⟨C', τ', h0', hT', ?_⟩
    show span S B = Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.coeffSpan S (⇑τ') (span S A)
    rw [(hSA.coeffSpan_spanIn τ' hk' le_rfl).1, ← hDD, hBe']
    exact span_span_of_le hd.1 _
  · intro w _ hwS A hA t ht
    have hwR : w.HasCenter R := Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.hasCenter_of_dominates hwS hd
    have nS := hGs.isBoundedMulSeminorm_toFun_of_hasCenter hwS
    have nR := hGs.isBoundedMulSeminorm_toFun_of_hasCenter hwR
    have hAS : span S A ⊆ S := fun f hf => Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.mem_of_mem_span_of_subset (hA.trans hd.1) f hf
    constructor
    · rintro ⟨C, τ, h0, hT0, hbd⟩
      obtain ⟨C', τ', h0', hT', hk', hDD⟩ := tr C τ h0 hT0
      have hk := mapsCoeffsInto_of_isLogTranslation hTP hRp C τ h0 hT0
      have hR' := (hGs.gaussNorm_le_iff_coeffSpan_le (⇑τ) nR hk hA ht).1 hbd
      refine ⟨C', τ', h0', hT', (hGs.gaussNorm_le_iff_coeffSpan_le (⇑τ') nS hk' hAS ht).2 ?_⟩
      intro g hg
      rw [(hSA.coeffSpan_spanIn τ' hk' le_rfl).1, ← hDD] at hg
      have hg' : g ∈ span S (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.coeffSpan R (⇑τ) A) := by
        rw [show span S (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.coeffSpan R (⇑τ) A) = Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.coeffSpan S (⇑τ) A from span_span_of_le hd.1 _]; exact hg
      exact (hGs.span_le nS ((coeffSpan_subset (⇑τ) hk hA).trans hd.1) ht hR').1 g hg'
    · rintro ⟨C2, τ2, h02, hT2, hbd⟩
      obtain ⟨C⟩ := hgood
      obtain ⟨τ, h0, hT0, -⟩ := (hTP K (pullback F.X F.π) R hRp C).1 1
      obtain ⟨C', τ', h0', hT', -, hDD⟩ := tr C τ h0 hT0
      have hk := mapsCoeffsInto_of_isLogTranslation hTP hRp C τ h0 hT0
      have hk2 := mapsCoeffsInto_of_isLogTranslation hTP hSp C2 τ2 h02 hT2
      obtain ⟨cc, hcc, hf⟩ := hTC K (pullback F.X F.π) S hSp hπS' C' C2 τ' τ2 ⟨h0', hT'⟩ ⟨h02, hT2⟩
      have h2 := (hGs.gaussNorm_le_iff_coeffSpan_le (⇑τ2) nS hk2 hAS ht).1 hbd
      refine ⟨C, τ, h0, hT0, (hGs.gaussNorm_le_iff_coeffSpan_le (⇑τ) nR hk hA ht).2 ?_⟩
      intro g hg
      apply h2
      have g1 : g ∈ Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.coeffSpan S (⇑τ) A := span_subset_span_of_le hd.1 _ hg
      rw [hDD] at g1
      exact hSA.coeffSpan_mono Submodule.subset_span (hSA.coeffSpan_subst_subset hcc.1 hf g1)

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
