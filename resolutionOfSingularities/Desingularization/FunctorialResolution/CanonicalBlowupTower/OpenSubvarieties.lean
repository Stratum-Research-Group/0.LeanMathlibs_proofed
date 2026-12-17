import Desingularization.FunctorialResolution.AffineOpenRestriction.OpenVarieties
import Desingularization.FunctorialResolution.FunctorialBlowupTower.SmoothMorphismsAndTowerMaps
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.SingleBlowup.BlowupResolutions Desingularization.Functorial

universe u

namespace Desingularization.FunctorialResolution.CanonicalBlowupTower

open Desingularization.FunctorialResolution

variable {k : Type u} [Field k] {j : ℕ}

noncomputable def openVarInclusion (Y : Desingularization.Functorial.Variety k) (U : Y.scheme.Opens) [IsAffine U] : SmoothMorphism (AffineOpenRestriction.openVariety Y U) Y where
  f := U.ι
  smooth := (inferInstance : Smooth U.ι)
  overK := rfl

private lemma mem_nonRegularLocus_iff_of_isOpenImmersion {X Y : Scheme.{u}} (g : X ⟶ Y) [IsOpenImmersion g] (z : X) :
    z ∈ nonRegularLocus X ↔ g z ∈ nonRegularLocus Y := by
  have e := (asIso (g.stalkMap z)).commRingCatIsoToRingEquiv
  simp only [nonRegularLocus, Set.mem_ofPred_eq, not_iff_not]
  constructor
  · intro h
    exact @IsRegularLocalRing.of_ringEquiv _ _ h _ _ e.symm
  · intro h
    exact @IsRegularLocalRing.of_ringEquiv _ _ h _ _ e

theorem mem_sing_openVar_iff (R : FunctorialBlowupTower k j) (Y : Desingularization.Functorial.Variety k) (U : Y.scheme.Opens) [IsAffine U] (x : (AffineOpenRestriction.openVariety Y U).scheme) :
    x ∈ R.singularImage (AffineOpenRestriction.openVariety Y U) ↔ U.ι x ∈ R.singularImage Y := by
  classical
  obtain ⟨hpb, -⟩ := R.map_isPullback_unique (openVarInclusion Y U) j
  have hf : (openVarInclusion Y U).f = U.ι := rfl
  have : IsOpenImmersion (R.map (openVarInclusion Y U) j) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion) hpb.flip (by rw [hf]; exact (inferInstance : IsOpenImmersion U.ι))
  have hw : ∀ z, (R.T Y).toBase j (R.map (openVarInclusion Y U) j z) =
      U.ι ((R.T (AffineOpenRestriction.openVariety Y U)).toBase j z) := by
    intro z
    rw [← Scheme.Hom.comp_apply, hpb.w, Scheme.Hom.comp_apply]
    rfl
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, (mem_nonRegularLocus_iff_of_isOpenImmersion _ z).1 hz, hw z⟩
  · rintro ⟨w, hw', hwx⟩
    obtain ⟨z', hz1, hz2⟩ := Scheme.Pullback.exists_preimage_pullback (f := (R.T Y).toBase j)
      (g := (openVarInclusion Y U).f) w x hwx
    refine ⟨hpb.isoPullback.inv z', ?_, ?_⟩
    · rw [mem_nonRegularLocus_iff_of_isOpenImmersion (R.map (openVarInclusion Y U) j), ← Scheme.Hom.comp_apply,
        IsPullback.isoPullback_inv_fst, hz1]
      exact hw'
    · rw [← Scheme.Hom.comp_apply, IsPullback.isoPullback_inv_snd, hz2]

theorem isGen_openVar (R : FunctorialBlowupTower k j) (Y : Desingularization.Functorial.Variety k) (U : Y.scheme.Opens) [IsAffine U] (y : Y.scheme) (hyU : y ∈ U)
    (hy : R.IsGenericSingularPoint Y y) : R.IsGenericSingularPoint (AffineOpenRestriction.openVariety Y U) ⟨y, hyU⟩ := by
  refine ⟨(mem_sing_openVar_iff R Y U _).2 hy.1, ?_⟩
  intro x hx hxy
  have h1 : U.ι x ∈ R.singularImage Y := (mem_sing_openVar_iff R Y U x).1 hx
  have h2 : U.ι x ⤳ U.ι ⟨y, hyU⟩ := hxy.map U.ι.continuous
  have h3 : U.ι x = U.ι ⟨y, hyU⟩ := hy.2 _ h1 h2
  exact U.ι.isOpenEmbedding.injective h3

end Desingularization.FunctorialResolution.CanonicalBlowupTower
