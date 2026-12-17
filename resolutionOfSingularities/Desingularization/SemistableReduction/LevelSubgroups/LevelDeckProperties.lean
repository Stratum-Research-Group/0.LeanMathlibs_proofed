import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelSubgroups.ConjugationOfBoundedDecks
import Desingularization.SemistableReduction.LevelSubgroups.PowerSeriesModelBaseChange
open MvPowerSeries Set
universe u
namespace Desingularization.SemistableReduction.AnalyticFrames
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames Desingularization.SemistableReduction.AnalyticFrames.PointwiseOrthonormalFrame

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
  have h3 := dist_triangle_right (u m) z (u (M n))
  linarith

theorem deckTransformProperties_of_existsDeckOfSameBlockGeneric {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hFiberNormHomogeneity : FiberNormHomogeneity k p) (hAF : HasAnalyticFramesAfterBaseChange k p) (hEx : ExistsDeckTransformationOfSameFiberNorm k p) (hFZ : Desingularization.NonarchimedeanAnalysis.FiniteSeparableCommonZeros.{u}) : AffinoidFrames.DeckTransformPropertiesAtAllLevels k p := by
  intro K P _ _ _ _ _ v η n t s j hj hv hfr hsj Y
  have hPb : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P := Y.T.big
  haveI : CompleteSpace P := PointwiseOrthonormalFrame.completeSpace_of_sphericallyComplete hPb.sph
  haveI := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.infinite_residueField_of_isLargeValuedField hPb
  have honto := hPb.onto
  obtain ⟨hHom, hJ, -, hG⟩ := hFiberNormHomogeneity K P v η hfr.vff hfr.thick hv n t j hj Y.S hPb hfr.sep
  have hE : DeckExistsAtOrigin Y.S hj := hEx K P v η n t s j hj hv hfr hsj Y
  let E0 : BigIsometricExtension k P := { Q := P, big := hPb, i := AlgHom.id k P, iso := fun _ => rfl }
  have hA : HasAnalyticFrames Y.S hj := hAF K P v η n t s j hj hv hfr hsj Y E0 Y.S ⟨rfl, fun h h' hh => by
    have : h' = h := Subtype.ext hh
    subst this; ext I; simp [coeff_map, E0]⟩
  have hsph := hPb.sph
  refine ⟨fun a a' hs => exists_unique_isDeckTransformation_of_sameFiberNorm honto hHom hG hE hJ hs,
    fun δ hδ a ha => sameFiberNorm_of_isDeckTransformation honto (hasPointwiseOrthonormalFrames_of_hasAnalyticFrames hA) hδ ha,
    fun δ δ' h1 h2 => isDeckTransformation_comp h1 h2,
    fun δ hδ => displacementNorm_lt_one honto hA hE hJ hδ,
    fun ρ hρ => finite_isDeckTransformation_displacementNorm_le honto hFZ hA hE hJ hρ, fun ρ => ?_, fun E S' hbc => ?_⟩
  · intro Q _ _ algQ i hQ hi a ha
    have hacQ := hQ.ac
    have hsphQ := hQ.sph
    have hontoQ := hQ.onto
    haveI : CompleteSpace Q := PointwiseOrthonormalFrame.completeSpace_of_sphericallyComplete hsphQ
    haveI := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.infinite_residueField_of_isLargeValuedField hQ
    clear hQ
    obtain ⟨A, η', S'', hB'', hη', -, hM, hΦ⟩ := exists_baseChange_powerSeriesModel Y.S hPb hacQ hsphQ hontoQ i hi
    clear algQ
    letI := A
    obtain ⟨hHom'', -, -, hG''⟩ := hFiberNormHomogeneity K Q v η' hfr.vff hfr.thick (fun g => by rw [hη', hi, hv]) n t j hj S''
      hB'' hfr.sep
    exact exists_ringEquiv_conj_bounded_decks hi hM hΦ honto hsph hontoQ hA hE hPb.ac hFZ hJ hHom'' hG'' ρ ha
  · haveI : CompleteSpace E.Q := PointwiseOrthonormalFrame.completeSpace_of_sphericallyComplete E.big.sph
    haveI := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.infinite_residueField_of_isLargeValuedField E.big
    have hi : ∀ x, ‖(E.i : P →+* E.Q) x‖ = ‖x‖ := E.iso
    obtain ⟨hHom', -, -, hG'⟩ := hFiberNormHomogeneity K E.Q v (E.i.comp η) hfr.vff hfr.thick
      (fun g => by rw [AlgHom.comp_apply, E.iso, hv]) n t j hj S' E.big hfr.sep
    exact isDeckTransformation_baseChange_and_sameFiberNorm_iff hi hbc.1 hbc.2 honto hsph E.big.onto hA hE hPb.ac hFZ hJ hHom' hG'

end Desingularization.SemistableReduction.AnalyticFrames
