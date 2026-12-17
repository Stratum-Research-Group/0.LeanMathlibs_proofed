import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.DeckMapFromTaylor
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckMapConstruction

lemma DeckMapConstruction.isIso_of_close {P : Type u} [NormedField P] [IsUltrametricDist P] (ρ : P ≃+* P)
    (h : ∀ x : P, x ≠ 0 → ‖ρ x - x‖ < ‖x‖) (x : P) : ‖ρ x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  have h1 := h x hx
  have hsplit : ρ x = x + (ρ x - x) := by ring
  rw [hsplit, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt h1)]
  exact max_eq_left h1.le

theorem exists_deckTransformation_of_isIso {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hPointHom : pointHom k p) (hFZ : FiniteZeros.{u}) (hFB : firstBreak.{u} p) (hBlockHom : blockHom k p)
    (hTaylorExpansion : HullDynamics.taylorExpansion.{u} p) (hUE : HullDynamics.universalExtension.{u}) (hDenseOrbitProperty : Desingularization.SemistableReduction.RegularModels.GeometricFields.DenseOrbitProperty.{u})
    (hST : chartDatumTaylorExpansion k p .top) (hMaximalExtension : MaximalExtensionProperties k p) : ExistsDeckTransformation k p := by
  intro K P _ _ _ _ _ v η n t s j hj hv hFr hsj Y a' hsb
  have hbig := Y.T.big
  have : CompleteSpace P := Desingularization.SemistableReduction.RegularModels.GeometricFields.SphericallyComplete.completeSpace_of_sphericallyComplete hbig.sph
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : IsAlgClosed P := hbig.ac
  obtain ⟨hT1, hT2, hT3⟩ := hST K P v η n t s j hj hv hFr hsj Y
  obtain ⟨hKj, -, -⟩ := hMaximalExtension K P v η n t s j hj hv hFr hsj Y
  have hontoKj : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ Y.Kj, ‖x‖ = r := fun r hr => by
    obtain ⟨x, hx, hx'⟩ := Y.T.P₀_onto r hr
    exact ⟨x, by rw [hKj]; exact Y.T.le₁ hx, hx'⟩
  have hHP' : polynomialHom Y.S hj := hPointHom K P v η hFr.vff hFr.thick hv n t j hj Y.S hbig hFr.sep
  obtain ⟨-, hJ, -, -⟩ := hBlockHom K P v η hFr.vff hFr.thick hv n t j hj Y.S hbig hFr.sep
  obtain ⟨H, hHc, ha'H, hFirstBreak⟩ := exists_series Y hT1 hT2 hT3 hFB hUE hFZ hHP' hJ hontoKj hsb
  obtain ⟨T, hT, hext⟩ := taylor_series Y hTaylorExpansion H hFirstBreak
  have : CompleteSpace H := hHc.completeSpace_coe
  set ι : H →+* P := (H.val : H →+* P) with hιdef
  have hι : ∀ x, ‖ι x‖ = ‖x‖ := fun x => rfl
  have hiter := taylor_iterate _ hFirstBreak.1 T hT.const hT.gen
  have hΦ : ∀ h : Y.S.M, ∃ x : H, ι x = η h ∧ map ι (T x) = Y.S.Φ h := fun h =>
    ⟨algebraMap Y.KKj H ⟨η h, hT2 h⟩, rfl, by rw [hext]; exact hT1 h _ rfl⟩
  set a'H : Fin j → H := fun m => ⟨a' m, ha'H m⟩ with ha'Hdef
  have ha : ∀ m, ‖a'H m‖ < 1 := fun m => hsb.1.2.1 m
  have hinf := SeriesComposition.infinite_residueField_of_large hbig
  have hρ : ∀ a₀ : Fin j → P, IsInDomain a₀ → ∃ ρ : P ≃+* P, (∀ x, ‖ρ x‖ = ‖x‖) ∧
      ∀ y, ρ (ι y) = evalAt (polynomialExtension hj a₀) (map ι (T y)) := by
    intro a₀ ha₀
    set σ := conjugateHom ι hι T hT.le (norm_extension_lt hj ha₀)
    obtain ⟨r, hr0, hr1, hr⟩ := exists_radius (norm_extension_lt hj ha₀)
    let σL : H.toSubfield →+* P := σ
    have hσL : ∀ x : H.toSubfield, x ≠ 0 → ‖σL x - x‖ < ‖(x : P)‖ := fun x hx => by
      have h1 := norm_automorphism_sub_le ι hι T hT.le hT.const hr0 hr1 hr (x : H)
      have hpos : 0 < ‖(x : P)‖ := norm_pos_iff.2 fun h0 => hx (Subtype.ext h0)
      calc ‖σL x - x‖ ≤ r * ‖(x : P)‖ := h1
        _ < ‖(x : P)‖ := by nlinarith
    obtain ⟨ρ, hρnear, hρσ⟩ := hDenseOrbitProperty P hbig.sph H.toSubfield σL hσL
    exact ⟨ρ, isIso_of_close ρ hρnear, fun y => hρσ y⟩
  obtain ⟨δ, hδ1, hδ2, hδ3, hδ4⟩ := exists_deckMap_of_taylor Y.S hj ι hι T hT.le hT.const hiter hΦ a'H ha hsb
    hbig.onto hρ
  exact ⟨δ, hδ1, hδ2, hδ3, hδ4⟩

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame
