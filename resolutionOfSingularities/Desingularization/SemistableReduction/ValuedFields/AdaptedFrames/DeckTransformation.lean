import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.RingHomExtensionality
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.Twist
open MvPowerSeries Set
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence

theorem DeckTransformationExistence.complete {F : Type*} [PseudoMetricSpace F] (h : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete F) : CompleteSpace F := by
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

theorem exists_deckTransformation {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hBlockHom : blockHom k p) (hAF : ExistsAnalyticFrame k p) (hEx : ExistsDeckTransformation k p) (hFZ : FiniteZeros.{u}) : AffineSemistableModels.DeckTransformationsExist k p := by
  intro K P _ _ _ _ _ v η n t s j hj hv hfr hsj Y
  have hPb : LargeAction k P := Y.T.big
  haveI : CompleteSpace P := DeckTransformationExistence.complete hPb.sph
  haveI := SeriesComposition.infinite_residueField_of_large hPb
  have honto := hPb.onto
  obtain ⟨hHom, hJ, -, hG⟩ := hBlockHom K P v η hfr.vff hfr.thick hv n t j hj Y.S hPb hfr.sep
  have hE : Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence.ExistsDeckTransformation Y.S hj := hEx K P v η n t s j hj hv hfr hsj Y
  let E0 : FieldExtensionData k P := { Q := P, big := hPb, i := AlgHom.id k P, iso := fun _ => rfl }
  have hA : analyticFrame Y.S hj := hAF K P v η n t s j hj hv hfr hsj Y E0 Y.S ⟨rfl, fun h h' hh => by
    have : h' = h := Subtype.ext hh
    subst this; ext I; simp [coeff_map, E0]⟩
  have hsph := hPb.sph
  refine ⟨fun a a' hs => existsUnique_deck honto hHom hG hE hJ hs,
    fun δ hδ a ha => isInSameBlock_of_isDeckTransformation honto (hasFrame_of hA) hδ ha,
    fun δ δ' h1 h2 => deck_mul h1 h2,
    fun δ hδ => displacement_lt honto hA hE hJ hδ,
    fun ρ hρ => finite_decks honto hFZ hA hE hJ hρ, fun ρ => ?_, fun E S' hbc => ?_⟩
  · intro Q _ _ algQ i hQ hi a ha
    have hacQ := hQ.ac
    have hsphQ := hQ.sph
    have hontoQ := hQ.onto
    haveI : CompleteSpace Q := DeckTransformationExistence.complete hsphQ
    haveI := SeriesComposition.infinite_residueField_of_large hQ
    clear hQ
    obtain ⟨A, η', S'', hB'', hη', -, hM, hΦ⟩ := twist Y.S hPb hacQ hsphQ hontoQ i hi
    clear algQ
    letI := A
    obtain ⟨hHom'', -, -, hG''⟩ := hBlockHom K Q v η' hfr.vff hfr.thick (fun g => by rw [hη', hi, hv]) n t j hj S''
      hB'' hfr.sep
    exact ringHom_ext hi hM hΦ honto hsph hontoQ hA hE hPb.ac hFZ hJ hHom'' hG'' ρ ha
  · haveI : CompleteSpace E.Q := DeckTransformationExistence.complete E.big.sph
    haveI := SeriesComposition.infinite_residueField_of_large E.big
    have hi : ∀ x, ‖(E.i : P →+* E.Q) x‖ = ‖x‖ := E.iso
    obtain ⟨hHom', -, -, hG'⟩ := hBlockHom K E.Q v (E.i.comp η) hfr.vff hfr.thick
      (fun g => by rw [AlgHom.comp_apply, E.iso, hv]) n t j hj S' E.big hfr.sep
    exact baseChange_arbitrary hi hbc.1 hbc.2 honto hsph E.big.onto hA hE hPb.ac hFZ hJ hHom' hG'

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame
