import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.PullbackConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.FlatBaseChangeOfTowerIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.BlowupUniqueness
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.blowup_unique_up_to_iso {X B B' : Scheme.{u}} {π : B ⟶ X} {π' : B' ⟶ X} {I : X.IdealSheafData}
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π I) (h' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π' I) : ∃ e : B' ≅ B, e.hom ≫ π = π' := by
  obtain ⟨a, ha, -⟩ := h.2 B' π' h'.1
  obtain ⟨b, hb, -⟩ := h'.2 B π h.1
  refine ⟨⟨a, b, ?_, ?_⟩, ha⟩
  · obtain ⟨c, -, hc⟩ := h'.2 B' π' h'.1
    exact (hc _ (show (a ≫ b) ≫ π' = π' by rw [Category.assoc, hb, ha])).trans
      (hc _ (show 𝟙 B' ≫ π' = π' by simp)).symm
  · obtain ⟨c, -, hc⟩ := h.2 B π h.1
    exact (hc _ (show (b ≫ a) ≫ π = π by rw [Category.assoc, ha, hb])).trans
      (hc _ (show 𝟙 B ≫ π = π by simp)).symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.fiber_subscheme_pullback_square {p : ℕ} [Fact p.Prime] {E E' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p} (f : E'.EE ⟶ E.EE) (hI : E'.I = E.I.comap f) :
    ∃ fF : E'.I.subscheme ⟶ E.I.subscheme, IsPullback fF E'.I.subschemeι E.I.subschemeι f := by
  have H : E.I ≤ E'.I.map f := by rw [hI]; exact Scheme.IdealSheafData.le_map_comap _ _
  refine ⟨Scheme.IdealSheafData.subschemeMap E'.I E.I f H, ?_⟩
  have key := isPullback_of_isClosedImmersion E'.I.subschemeι E.I.subschemeι
    (Scheme.IdealSheafData.subschemeMap E'.I E.I f H) f (by simp)
    (by rw [Scheme.IdealSheafData.ker_subschemeι, Scheme.IdealSheafData.ker_subschemeι, hI])
  exact key.flip

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.isNoetherian_total_space {p : ℕ} [Fact p.Prime] (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) : IsNoetherian E.EE := by
  have : IsNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) :=
    IsLocalization.isNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intPrimeToSubmonoid.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)
      (isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm)
  have := E.lft
  have := E.qc
  have : IsLocallyNoetherian E.EE := LocallyOfFiniteType.isLocallyNoetherian E.s
  have : CompactSpace E.EE := QuasiCompact.compactSpace_of_compactSpace E.s
  exact {}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.isNoetherian_fiber_subscheme {p : ℕ} [Fact p.Prime] (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) : IsNoetherian E.I.subscheme := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.isNoetherian_total_space E
  have : IsLocallyNoetherian E.I.subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian E.I.subschemeι
  have : CompactSpace E.I.subscheme :=
    QuasiCompact.compactSpace_of_compactSpace E.I.subschemeι
  exact {}

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.BlowupUniqueness
