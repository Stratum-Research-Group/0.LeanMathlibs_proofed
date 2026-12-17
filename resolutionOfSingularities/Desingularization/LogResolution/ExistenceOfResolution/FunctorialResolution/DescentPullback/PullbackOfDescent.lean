import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.PullbackConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.PullbackSquares
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.QuasiCompactness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentPullback.DataPullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FaithfullyFlatDescent.BlowupDescent
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FaithfullyFlatDescent.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FaithfullyFlatDescent.FlatPullbackBlowups
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FaithfullyFlatDescent.NormalizedBlowupDescent
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.PullbackConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.IdealComap
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.NormalizedBlowupUnique
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupSmoothBaseChange
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.FlatBaseChangeOfTowerIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumWithBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumWithBlowupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentPullback.PullbackOfDescent
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentPullback.descent_pullback_of_descentData_pullback (hDP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.DescentDataCommutesWithPullback.{u} p) (hFD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FaithfullyFlatDescent.FiniteDescends.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.BlowupConditionsOfSurjective.{u} p := by
  intro Tr hTr κ δ E E' f X X' hE hE' hf hs hX hX' hOr
  obtain ⟨h, hY, hNu, hFs, hLL, hIS⟩ :=
    hDP Tr hTr κ δ E E' f X.D X'.D hE hE' hf hs hX.1 hX'.1
  obtain ⟨hq1, hq2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.descent_maps_quasiCompact Tr hTr κ δ E X.D hE hX.1
  have hsm : Smooth f := hf.1
  have hhs : Smooth h := MorphismProperty.of_isPullback (P := @Smooth) hNu.flip hsm
  have hhu : Surjective h := MorphismProperty.of_isPullback (P := @Surjective) hNu.flip hs
  have hhf : Flat h := inferInstance
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.isNoetherian_lifted_fiber_subscheme X.D.Er
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.isNoetherian_lifted_fiber_subscheme X'.D.Er
  obtain ⟨hNuN, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.normalized_blowup_noetherian _ _ X.D.ν _ hX.1.2.2.2.2.2.1
  obtain ⟨hNuN', -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.normalized_blowup_noetherian _ _ X'.D.ν _ hX'.1.2.2.2.2.2.1
  have hhq : QuasiCompact h := by
    have : CompactSpace X'.D.Nu := inferInstance
    have : QuasiSeparated (terminal.from X.D.Nu) :=
      (quasiSeparatedSpace_iff_quasiSeparated _).1 inferInstance
    have : QuasiCompact (h ≫ terminal.from X.D.Nu) := by
      rw [terminalIsTerminal.hom_ext (h ≫ terminal.from X.D.Nu) (terminal.from _)]
      exact (compactSpace_iff_quasiCompact _).1 inferInstance
    exact QuasiCompact.of_comp h (terminal.from X.D.Nu)
  have hYs : Smooth hY := MorphismProperty.of_isPullback (P := @Smooth) hFs.flip hhs
  have hYu : Surjective hY := MorphismProperty.of_isPullback (P := @Surjective) hFs.flip hhu
  have hYq : QuasiCompact hY := MorphismProperty.of_isPullback (P := @QuasiCompact) hFs.flip hhq
  have hJp : X'.D.pushforwardProductIdeal δ = (X.D.pushforwardProductIdeal δ).comap h := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum.pushforwardProductIdeal
    rw [hLL, ← _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.ker_comap_of_flat_pullback hFs _
  have hJs : X'.D.pushforwardWeightedIdeal δ = (X.D.pushforwardWeightedIdeal δ).comap h := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum.pushforwardWeightedIdeal
    rw [hJp, hIS, ← Scheme.IdealSheafData.comap_comp, ← hFs.w, Scheme.IdealSheafData.comap_comp,
      ← _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow, ← _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.ker_comap_of_flat_pullback hFs _
  have hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong X.D.φ (X.D.pushforwardProductIdeal δ) ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong X'.D.φ (X'.D.pushforwardProductIdeal δ) := by
    rw [hJp]
    exact ⟨fun hb => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FaithfullyFlatDescent.isBlowupAlong_of_isPullback_flat hFs hb,
      fun hb => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FaithfullyFlatDescent.blowup_descends _ _ _ _ X.D.φ X'.D.φ hY h _ hFs hhf hhu hhq hb⟩
  have hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong X.D.φ (X.D.pushforwardProductIdeal δ) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong X'.D.φ (X'.D.pushforwardProductIdeal δ) := by
    rcases hOr with h1 | h1
    · exact ⟨h1.1, hA.1 h1.1⟩
    · exact ⟨hA.2 h1.1, h1.1⟩
  have : LocallyOfFiniteType X.D.φ :=
    _root_.Desingularization.Blowup.locallyOfFiniteType_of_isBlowupAlongIdealSheaf (show _root_.Desingularization.Blowup.IsBlowupAlongIdealSheaf X.D.φ (X.D.pushforwardProductIdeal δ) from hb.1)
  have : LocallyOfFiniteType X'.D.φ :=
    _root_.Desingularization.Blowup.locallyOfFiniteType_of_isBlowupAlongIdealSheaf (show _root_.Desingularization.Blowup.IsBlowupAlongIdealSheaf X'.D.φ (X'.D.pushforwardProductIdeal δ) from hb.2)
  have : IsLocallyNoetherian X.D.U.Ifff.subscheme := LocallyOfFiniteType.isLocallyNoetherian X.D.φ
  have : IsLocallyNoetherian X'.D.U.Ifff.subscheme := LocallyOfFiniteType.isLocallyNoetherian X'.D.φ
  have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.normalized_blowup_smooth_base_change _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.blowup_flat_base_change _ _ _ X.σ X.D.weightIdealProduct hY hX.2
  rw [← hIS] at h1
  obtain ⟨e, he⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizationUniqueness.normalized_blowup_unique _ _ _ _ X'.σ _ h1 hX'.2
  have hS := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.isPullback_of_iso_pullback X.σ hY X'.σ e he
  have hT := hS.paste_vert hFs
  have hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup (X.σ ≫ X.D.φ) (X.D.pushforwardWeightedIdeal δ) ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup (X'.σ ≫ X'.D.φ) (X'.D.pushforwardWeightedIdeal δ) := by
    rw [hJs]
    exact ⟨fun hN => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FaithfullyFlatDescent.isNormalizedBlowup_of_isPullback_smooth hT (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FaithfullyFlatDescent.isNormalScheme_of_isNormalizedBlowup hX'.2) hN,
      fun hN => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FaithfullyFlatDescent.normalized_blowup_descends_of_finite_descends hFD _ _ _ _ _ _ _ h _ hT hhs hhu hhq (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FaithfullyFlatDescent.isNormalScheme_of_isNormalizedBlowup hX.2) hN⟩
  refine ⟨⟨hb.1, ?_⟩, ⟨hb.2, ?_⟩⟩
  · rcases hOr with h2 | h2
    · exact h2.2
    · exact hB.2 h2.2
  · rcases hOr with h2 | h2
    · exact hB.1 h2.2
    · exact h2.2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentPullback.descent_pullback (hF : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.FiberIdealsCommuteWithPullback.{u} p) (hFD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FaithfullyFlatDescent.FiniteDescends.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.BlowupConditionsOfSurjective.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentPullback.descent_pullback_of_descentData_pullback (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentPullback.descentData_pullback hF) hFD

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentPullback.PullbackOfDescent
