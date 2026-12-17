import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.ConductorBlowupProperties
import Desingularization.HironakaResolution.Blowup.BlowupOpenCover
import Desingularization.HironakaResolution.Blowup.BlowupCoproduct
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.LocalResolutionReduction
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.BlowupGenericFiber
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.ResolutionOfSingularities
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.Basic
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.SigmaBlowupIsBlowup

theorem isPullback_sigmaι_sigmaMap {ι : Type u} [Finite ι] (X W : ι → Scheme.{u}) (ρ : ∀ i, W i ⟶ X i)
    (i : ι) : IsPullback (Sigma.ι W i) (ρ i) (Limits.Sigma.map ρ) (Sigma.ι X i) := by
  have H := FinitaryExtensive.isVanKampen_finiteCoproducts (coproductIsCoproduct X)
  refine (H (Cofan.mk (∐ W) (Sigma.ι W)) (Discrete.natTrans fun j => ρ j.as) (Limits.Sigma.map ρ)
    ?_ (.of_discrete _)).mp ⟨coproductIsCoproduct W⟩ ⟨i⟩
  ext ⟨j⟩
  simp

theorem range_sigmaι {ι : Type u} (X : ι → Scheme.{u}) (i : ι) :
    Set.range (Sigma.ι X i) = sigmaMk X '' Set.range (Sigma.mk i) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨⟨i, y⟩, ⟨y, rfl⟩, sigmaMk_mk _ _ _⟩
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨y, (sigmaMk_mk _ _ _).symm⟩

instance instIsClosedImmersionSigmaι {ι : Type u} (X : ι → Scheme.{u}) (i : ι) :
    IsClosedImmersion (Sigma.ι X i) :=
  .of_isPreimmersion _ (by
    rw [range_sigmaι]
    exact (sigmaMk X).isClosed_image.mpr isClosed_range_sigmaMk)

theorem exists_mem_range_sigmaι {ι : Type u} (X : ι → Scheme.{u}) (x : ↥(∐ X)) :
    ∃ i, x ∈ Set.range ⇑(Sigma.ι X i).base := by
  obtain ⟨⟨i, y⟩, rfl⟩ := (sigmaMk X).surjective x
  exact ⟨i, y, (sigmaMk_mk _ _ _).symm⟩

theorem comap_sigmaι_ker_comp_sigmaι_eq_top_of_ne {ι : Type u} (X : ι → Scheme.{u}) {Z : Scheme.{u}} {j : ι}
    (g : Z ⟶ X j) [QuasiCompact (g ≫ Sigma.ι X j)] (i : ι) (hij : i ≠ j) :
    (g ≫ Sigma.ι X j).ker.comap (Sigma.ι X i) = ⊤ := by
  refine Desingularization.Blowup.comap_eq_top_of_notMem_support _ _ fun y hy => ?_
  have hy' : (Sigma.ι X i).base y ∈ ((g ≫ Sigma.ι X j).ker.support : Set ↥(∐ X)) := hy
  rw [Scheme.Hom.support_ker] at hy'
  have hcl : IsClosed (Set.range ⇑(Sigma.ι X j).base) :=
    (Sigma.ι X j).isClosedEmbedding.isClosed_range
  have hsub : closure (Set.range ⇑(g ≫ Sigma.ι X j).base) ⊆ Set.range ⇑(Sigma.ι X j).base := by
    refine closure_minimal ?_ hcl
    rintro _ ⟨z, rfl⟩
    exact ⟨g.base z, by simp⟩
  obtain ⟨w, hw⟩ := hsub hy'
  have := (disjoint_opensRange_sigmaι X i j hij).le_bot (x := (Sigma.ι X i).base y)
    ⟨⟨y, rfl⟩, ⟨w, hw⟩⟩
  exact this

theorem comap_sigmaι_prod_ker_subschemeι {ι : Type u} [Fintype ι] (X : ι → Scheme.{u})
    (MM : ∀ i, (X i).IdealSheafData) (i : ι) :
    (∏ j, ((MM j).subschemeι ≫ Sigma.ι X j).ker).comap (Sigma.ι X i) = MM i := by
  rw [Scheme.IdealSheafData.comap_finset_prod, Finset.prod_eq_single i]
  · rw [Desingularization.Blowup.comap_ker_comp_of_isOpenImmersion, Scheme.IdealSheafData.ker_subschemeι]
  · intro j _ hji
    exact comap_sigmaι_ker_comp_sigmaι_eq_top_of_ne X _ i (Ne.symm hji)
  · intro h
    exact absurd (Finset.mem_univ i) h

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.SigmaBlowupIsBlowup

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.SigmaBlowupIsBlowup in
theorem sigmaBlowupIsBlowup : SigmaBlowupIsBlowup.{u} := by
  intro ι _ X W ρ MM hρ
  classical
  have := Fintype.ofFinite ι
  refine ⟨∏ j, ((MM j).subschemeι ≫ Sigma.ι X j).ker, comap_sigmaι_prod_ker_subschemeι X MM, ?_⟩
  refine Desingularization.Blowup.IsBlowupAlongIdealSheaf.of_comap_of_isOpenImmersion_cover (Limits.Sigma.map ρ) _ X (Sigma.ι X)
    (exists_mem_range_sigmaι X) fun i => ?_
  rw [comap_sigmaι_prod_ker_subschemeι X MM i]
  have hpb := isPullback_sigmaι_sigmaMap X W ρ i
  have hfac : hpb.isoPullback.symm.hom ≫ ρ i =
      pullback.snd (Limits.Sigma.map ρ) (Sigma.ι X i) := by
    rw [Iso.symm_hom, Iso.inv_comp_eq]
    exact hpb.isoPullback_hom_snd.symm
  have hbl := (hρ i).iso_hom_comp hpb.isoPullback.symm
  rwa [hfac] at hbl

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings
