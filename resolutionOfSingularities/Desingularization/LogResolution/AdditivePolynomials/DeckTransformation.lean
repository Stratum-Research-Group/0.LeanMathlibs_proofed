import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.AdditivePolynomials.ConjugateDeckPair
import Desingularization.LogResolution.AdditivePolynomials.TangentModelMap
import Desingularization.LogResolution.AdditivePolynomials.ResidueFieldCardinality
open MvPowerSeries Set
universe u
namespace Desingularization.LogResolution.AnalyticFrames
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame

theorem PointwiseOrthonormalFrame.completeSpace_of_sphericallyComplete {F : Type*} [PseudoMetricSpace F] (h : Desingularization.AbsorbingWords.SphericallyComplete F) : CompleteSpace F := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  choose M hM using fun n : ℕ => Metric.cauchySeq_iff'.1 hu (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨z, hz⟩ := h (range fun n : ℕ => (u (M n), 1 / ((n : ℝ) + 1))) (range_nonempty _) (by
    rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
    exact ⟨u (max (M n) (M m)), (hM n _ (le_max_left _ _)).le, (hM m _ (le_max_right _ _)).le⟩)
  refine ⟨z, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
  refine ⟨M n, fun m hm => ?_⟩
  have h1 := hM n m hm
  have h2 : dist z (u (M n)) ≤ 1 / ((n : ℝ) + 1) := mem_iInter₂.1 hz _ ⟨n, rfl⟩
  have := dist_triangle_right (u m) z (u (M n))
  linarith

theorem deckTransformProperties_of_existsDeckOfSameBlockGeneric {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hFiberNormHomogeneity : IsometriesTransitiveOnBlocksOfSeparatingBasis k p) (hAF : HasAnalyticFramesOfBaseChange k p) (hEx : ExistsDeckOfSameBlockGeneric k p) (hFZ : Desingularization.NonarchimedeanAnalysis.FiniteSeparableCommonZeros.{u}) : DeckTransformations.DeckTransformPropertiesAtAllLevels k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hv hfr hsj Y hsF heF hkap
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have hsep : IsSeparatingBasis k t := by
    unfold IsSeparatingBasis IsPBasis; rw [ringExpChar.eq K p]; exact hfr.sep
  have hsm : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range η) := IsometryResidueCardinal.cardLtResidueField_range Y
  have hPb : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P := Y.T.big
  haveI : CompleteSpace P := PointwiseOrthonormalFrame.completeSpace_of_sphericallyComplete hPb.sph
  haveI := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.infinite_residueField_of_isLargeValuedField hPb
  have honto := hPb.onto
  obtain ⟨hHom, hJ, -, hG⟩ := hFiberNormHomogeneity K P v G η hfr.vff hfr.thick hv hsm n t j hj Y.S hPb hsep
  have hE : ExistsDeckAtOrigin Y.S hj := hEx K P v G η n t s e' j hj hv hfr hsj Y hsF heF hkap
  let E0 : BigIsometricExtension k P := { Q := P, big := hPb, i := AlgHom.id k P, iso := fun _ => rfl }
  have hA : HasAnalyticFrames Y.S hj := hAF K P v G η n t s e' j hj hv hfr hsj Y hsF heF hkap E0 Y.S ⟨rfl, fun h h' hh => by
    have : h' = h := Subtype.ext hh
    subst this; ext I; simp [coeff_map, E0]⟩
  have hsph := hPb.sph
  refine ⟨fun a a' hs => existsUnique_isDeckTransformation_of_sameBlock honto hHom hG hE hJ hs,
    fun δ hδ a ha => sameBlock_of_isDeckTransformation honto (hasPointwiseOrthonormalFrames_of_hasAnalyticFrames hA) hδ ha,
    fun δ δ' h1 h2 => isDeckTransformation_comp h1 h2,
    fun δ hδ => displacement_lt_one honto hA hE hJ hδ,
    fun ρ hρ => finite_isDeckTransformation_of_displacement_le honto hFZ hA hE hJ hρ, fun ρ => ?_, fun E S' hbc => ?_⟩
  · intro Q _ _ algQ i hQ hi a ha
    have hacQ := hQ.ac
    have hsphQ := hQ.sph
    have hontoQ := hQ.onto
    haveI : CompleteSpace Q := PointwiseOrthonormalFrame.completeSpace_of_sphericallyComplete hsphQ
    haveI := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.infinite_residueField_of_isLargeValuedField hQ
    clear hQ
    obtain ⟨A, η', S'', hB'', hη', -, hM, hΦ⟩ := exists_tangentModelData_map Y.S hPb hacQ hsphQ hontoQ i hi
    clear algQ
    letI := A
    have hsQ : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range η') := by
      have h := IsometryResidueCardinal.cardLtResidueField_image_of_isometry i hi hsm
      have he : Set.range η' = i '' Set.range η := by
        ext y; simp only [Set.mem_range, Set.mem_image, hη']
        exact ⟨fun ⟨g, hg⟩ => ⟨η g, ⟨g, rfl⟩, hg⟩, fun ⟨_, ⟨g, rfl⟩, hg⟩ => ⟨g, hg⟩⟩
      rw [he]; exact h
    obtain ⟨hHom'', -, -, hG''⟩ := hFiberNormHomogeneity K Q v G η' hfr.vff hfr.thick (fun g => by rw [hη', hi, hv]) hsQ n t j hj S''
      hB'' hsep
    exact exists_ringEquiv_isConjugatePair_decks hi hM hΦ honto hsph hontoQ hA hE hPb.ac hFZ hJ hHom'' hG'' ρ ha
  · haveI : CompleteSpace E.Q := PointwiseOrthonormalFrame.completeSpace_of_sphericallyComplete E.big.sph
    haveI := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.infinite_residueField_of_isLargeValuedField E.big
    have hi : ∀ x, ‖(E.i : P →+* E.Q) x‖ = ‖x‖ := E.iso
    obtain ⟨hHom', -, -, hG'⟩ := hFiberNormHomogeneity K E.Q v G (E.i.comp η) hfr.vff hfr.thick
      (fun g => by rw [AlgHom.comp_apply, E.iso, hv]) (IsometryResidueCardinal.cardLtResidueField_range_comp_of_isometry η E.i E.iso hsm) n t j hj S' E.big hsep
    exact isDeckTransformation_map_iff_and_sameBlock_iff hi hbc.1 hbc.2 honto hsph E.big.onto hA hE hPb.ac hFZ hJ hHom' hG'

end Desingularization.LogResolution.AnalyticFrames
