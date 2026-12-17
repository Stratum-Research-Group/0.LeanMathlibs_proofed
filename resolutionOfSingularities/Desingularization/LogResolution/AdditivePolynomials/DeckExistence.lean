import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.AdditivePolynomials.DeckOfIsometricTaylor
import Desingularization.LogResolution.SphericallyCompleteFields.ResidueFieldCardinality
import Desingularization.LogResolution.OrthonormalFrames.PFiniteValuedFrame
open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.AnalyticFrames.DeckExistence Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets

lemma DeckExistence.norm_apply_eq_of_norm_sub_lt {P : Type u} [NormedField P] [IsUltrametricDist P] (ρ : P ≃+* P)
    (h : ∀ x : P, x ≠ 0 → ‖ρ x - x‖ < ‖x‖) (x : P) : ‖ρ x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  have h1 := h x hx
  have : ρ x = x + (ρ x - x) := by ring
  rw [this, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt h1)]
  exact max_eq_left h1.le

theorem existsDeckOfSameBlockGeneric_of_wholeLevelProperties {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hFibersPermutedByIsometries : IsometriesPermuteFibersOfSeparatingBasis k p) (hFZ : Desingularization.NonarchimedeanAnalysis.FiniteSeparableCommonZeros.{u}) (hFB : Desingularization.NonarchimedeanAnalysis.OrthoPBasisPreservedBySeparableAdjoin.{u} p) (hFiberNormHomogeneity : IsometriesTransitiveOnBlocksOfSeparatingBasis k p)
    (hExistsUniqueTaylorMap : FiberSystems.ExistsUniqueTaylorMap.{u} p) (hUE : FiberSystems.IsometryExtends.{u}) (hSmallEmbeddingExtends : Desingularization.AbsorbingWords.SmallEmbeddingExtendsToRingEquiv.{u})
    (hST : TaylorProperties k p .top) (hFullLevel : WholeLevelProperties k p) : ExistsDeckOfSameBlockGeneric k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hv hFr hsj Y hsF heF hkap a' hsb
  have hbig := Y.T.big
  have : CompleteSpace P := Desingularization.AbsorbingWords.HahnSeriesApproximation.completeSpace_of_sphericallyComplete hbig.sph
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : IsAlgClosed P := hbig.ac
  obtain ⟨hT1, hT2, hT3⟩ := hST K P v G η n t s e' j hj hv hFr hsj Y hsF heF hkap
  obtain ⟨hKj, -, -⟩ := hFullLevel K P v G η n t s e' j hj hv hFr hsj Y hsF heF hkap
  have hontoKj : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ Y.Kj, ‖x‖ = r := fun r hr => by
    obtain ⟨x, hx, hx'⟩ := Y.T.P₀_onto r hr
    exact ⟨x, by rw [hKj]; exact Y.T.le₁ hx, hx'⟩
  have hHP' : IsometriesPermuteFibers Y.S hj := hFibersPermutedByIsometries K P v G η hFr.vff hFr.thick hv (Desingularization.LogResolution.AdditivePolynomials.NormResidueFieldCardinal.cardLtResidueField_range Y) n t j hj Y.S hbig
      (Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.isSeparatingBasis hFr)
  obtain ⟨-, hJ, -, -⟩ := hFiberNormHomogeneity K P v G η hFr.vff hFr.thick hv (Desingularization.LogResolution.AdditivePolynomials.NormResidueFieldCardinal.cardLtResidueField_range Y) n t j hj Y.S hbig
      (Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.isSeparatingBasis hFr)
  obtain ⟨H, hHc, ha'H, hOrthonormalPBasis⟩ := exists_closed_intermediateField_isOrthonormalPBasis Y hT1 hT2 hT3 hFB hUE hFZ hHP' hJ hontoKj hsb
  obtain ⟨T, hT, hext⟩ := exists_isTaylorMap_restrict_taylorCompleted Y hExistsUniqueTaylorMap H hOrthonormalPBasis
  have : CompleteSpace H := hHc.completeSpace_coe
  set ι : H →+* P := (H.val : H →+* P) with hιdef
  have hι : ∀ x, ‖ι x‖ = ‖x‖ := fun x => rfl
  have hiter := Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets.coeff_coeff_eq_prod_choose_mul_coeff_add _ hOrthonormalPBasis.1 T hT.const hT.gen
  have hΦ : ∀ h : Y.S.M, ∃ x : H, ι x = η h ∧ map ι (T x) = Y.S.Φ h := fun h =>
    ⟨algebraMap Y.KKj H ⟨η h, hT2 h⟩, rfl, by rw [hext]; exact hT1 h _ rfl⟩
  set a'H : Fin j → H := fun m => ⟨a' m, ha'H m⟩ with ha'Hdef
  have ha : ∀ m, ‖a'H m‖ < 1 := fun m => hsb.1.2.1 m
  have hinf := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.infinite_residueField_of_isLargeValuedField hbig
  have hρ : ∀ a₀ : Fin j → P, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a₀ → ∃ ρ : P ≃+* P, (∀ x, ‖ρ x‖ = ‖x‖) ∧
      ∀ y, ρ (ι y) = Desingularization.NonarchimedeanAnalysis.evalTsum (extendBaseByZero hj a₀) (map ι (T y)) := by
    intro a₀ ha₀
    set σ := taylorPointHom ι hι T hT.le (norm_extendBaseByZero_lt_one hj ha₀)
    obtain ⟨r, hr0, hr1, hr⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le (norm_extendBaseByZero_lt_one hj ha₀)
    let σL : H.toSubfield →+* P := σ
    have hσL : ∀ x : H.toSubfield, x ≠ 0 → ‖σL x - x‖ < ‖(x : P)‖ := fun x hx => by
      have h1 := norm_evalTsum_map_sub_le ι hι T hT.le hT.const hr0 hr1 hr (x : H)
      have hpos : 0 < ‖(x : P)‖ := norm_pos_iff.2 fun h0 => hx (Subtype.ext h0)
      calc ‖σL x - x‖ ≤ r * ‖(x : P)‖ := h1
        _ < ‖(x : P)‖ := by nlinarith
    obtain ⟨ρ, hρnear, hρσ⟩ := hSmallEmbeddingExtends P hbig.sph H.toSubfield σL hσL
    exact ⟨ρ, norm_apply_eq_of_norm_sub_lt ρ hρnear, fun y => hρσ y⟩
  obtain ⟨δ, hδ1, hδ2, hδ3, hδ4⟩ := exists_deck_of_isometric_taylor Y.S hj ι hι T hT.le hT.const hiter hΦ a'H ha hsb
    hbig.onto hρ
  exact ⟨δ, hδ1, hδ2, hδ3, hδ4⟩

end Desingularization.LogResolution.AnalyticFrames
