import Desingularization.SemistableReduction.SncBlowups.RestrictionNearLocus
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.SncLogCoordOfProperIdeal
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.SingularLocusIdeals.ExistsStableIdealSncNearClosure
universe u

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.restrictionGoodNearLocus {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k)
    (hSncLogCoordProperties : SncLogCoordProperties k) (hCB : ConsequencesOfCut k) (hTS : StratumSncForTrace k) (hRB : NormalizedClosureProperties k) : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.RestrictionGoodNearLocus k := by
  intro A ξ r c E φ σ K' _ _ F' c' ρ hS hres
  have hX : Desingularization.LogRegularModels.IsNormalVariety A.space := A.F.var
  have hρ : IsResidueMap ξ ρ := hres.res
  have hRB' := hRB A.space ξ ρ hX hS.mem hρ
  have hresI : ∀ J R' R, IsLocalSubalgebra R' → LiesOverPoint A.space ρ R' R → restrictIdeal A.space ρ J R' = Desingularization.LogRegularModels.spanIn R' (residueImageSet ρ (J R)) :=
    hRB'.2.2.2.2.1
  have hlocX : ∀ R' ∈ F'.X, IsLocalSubalgebra R' ∧ ∃ R, LiesOverPoint A.space ρ R' R := by
    intro R' hR'
    rw [hres.X_eq] at hR'
    obtain ⟨R, hb, hsp⟩ := hR'
    exact ⟨(hB.spec_iff.1 hsp).1, R, hb⟩
  have hprinc : ∀ (J : Desingularization.LogRegularModels.IdealSheaf k A.K) R' R, IsLocalSubalgebra R' → LiesOverPoint A.space ρ R' R → Desingularization.LogRegularModels.IsCoherentIdeal A.space J → ∀ g, J R = Desingularization.LogRegularModels.spanIn R {g} →
      ∃ hg : g ∈ ξ, restrictIdeal A.space ρ J R' = Desingularization.LogRegularModels.spanIn R' {ρ ⟨g, hg⟩} := by
    intro J R' R hloc hb hJ g hg
    have hgR : g ∈ R := subset_of_isCoherentIdeal hV hI hX hJ hb.1 (by rw [hg]; exact Submodule.subset_span rfl)
    refine ⟨hb.2.1 hgR, ?_⟩
    rw [hresI J R' R hloc hb, hg, spanIn_imageSet_spanIn hb.2.1 hb.2.2.1 (Set.singleton_subset_iff.2 hgR),
      imageSet_singleton (hb.2.1 hgR)]
  refine ⟨fun R' hR' => ?_, fun R hR hRξ h1 => ?_⟩
  · obtain ⟨hloc, R, hb⟩ := hlocX R' hR'
    obtain ⟨gσ, hgσ⟩ := hS.sig.2 R hb.1
    obtain ⟨hgξ, hσ'⟩ := hprinc σ R' R hloc hb hS.sig.1.1.1 gσ hgσ
    refine ⟨⟨_, hσ'⟩, fun h1 => ?_⟩
    have h1R : (1 : A.K) ∉ σ R := by
      intro h
      apply h1
      rw [hresI σ R' R hloc hb]
      exact Submodule.subset_span ⟨1, h, map_one ρ⟩
    obtain ⟨hc, C, φ0, hsnc, hφg, -, -, -, hnorm, ⟨C', hC'⟩, -⟩ :=
      _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableIdealSncNearClosure.exists_snc_logCoord_of_one_not_mem hB hV hI hSncLogCoordProperties hCB hTS hS hρ hb.1 hb.2.1 h1R
    have hR'eq : R' = residueImage ρ R :=
      ((hRB'.2.2.1 R hb.1 hb.2.1).2.2.2.1 hnorm R').1 ⟨by rw [← hres.X_eq]; exact hR', hb⟩
    have hφ0R : (φ0 : A.K) ∈ R :=
      subset_of_isCoherentIdeal hV hI hX hS.phi.1.1.1 hb.1 (by rw [hφg]; exact Submodule.subset_span rfl)
    obtain ⟨hg0, hπ'⟩ := hprinc φ R' R hloc hb hS.phi.1.1.1 φ0 hφg
    rw [← hres.π_eq R' hR'] at hπ'
    subst hR'eq
    refine ⟨⟨ExistsStableIdealSncNearClosure.LogCoordinates.ofRadicalEq C' ?_⟩, hc⟩
    rw [hπ', radical_spanIn (Set.singleton_subset_iff.2 (map_mem_imageAlgebra φ0 hφ0R))]
  · obtain ⟨hc, C, φ0, hsnc, hφg, heM, hxE, hcl, hnorm, ⟨C', hC'⟩, hlift⟩ :=
      _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableIdealSncNearClosure.exists_snc_logCoord_of_one_not_mem hB hV hI hSncLogCoordProperties hCB hTS hS hρ hR hRξ h1
    have hRR := hRB'.2.2.1 R hR hRξ
    have hloc' : IsLocalSubalgebra (residueImage ρ R) := hRR.1
    have hiff := hRR.2.2.2.1 hnorm
    have hbel : LiesOverPoint A.space ρ (residueImage ρ R) R := ⟨hR, hRξ, le_rfl, subset_rfl⟩
    have hmemX : residueImage ρ R ∈ F'.X := by rw [hres.X_eq]; exact ((hiff _).2 rfl).1
    have hφ0R : (φ0 : A.K) ∈ R :=
      subset_of_isCoherentIdeal hV hI hX hS.phi.1.1.1 hR (by rw [hφg]; exact Submodule.subset_span rfl)
    have hπ' : F'.π (residueImage ρ R) = Desingularization.LogRegularModels.spanIn (residueImage ρ R) {ρ φ0} := by
      obtain ⟨hg0, h⟩ := hprinc φ (residueImage ρ R) R hloc' hbel hS.phi.1.1.1 φ0 hφg
      rw [hres.π_eq _ hmemX, h]
    have hS0 : (Desingularization.LogRegularModels.nonUnits ξ ∩ Set.range fun i => (C.e i : A.K)) ⊆ Desingularization.LogRegularModels.monomials A.F.π R := by
      rintro y ⟨-, i, rfl⟩
      exact heM i
    refine ⟨hmemX, isMonomialIdeal_of_eq_spanIn hcl hS0, ?_, ?_, ?_⟩
    · choose x hxM hxE' using hxE
      refine isMonomialIdeal_of_eq_spanIn (S := Set.range x) ?_ (by rintro _ ⟨i, rfl⟩; exact hxM i)
      show Desingularization.LogRegularModels.spanIn R (⋃ i, E i R) = Desingularization.LogRegularModels.spanIn R (Set.range x)
      simp only [hxE', Desingularization.LogRegularModels.spanIn, Submodule.span_iUnion, Submodule.span_eq, ← Set.iUnion_singleton_eq_range]
    · intro hle
      rw [hres.π_eq _ hmemX, hresI σ _ R hloc' hbel, hresI φ _ R hloc' hbel]
      exact Submodule.span_mono (fun z ⟨f, hf, hfz⟩ => ⟨f, hle hf, hfz⟩)
    · intro J' hJ' hJm
      refine isMonomialIdeal_preimage_of_isResidueMap hρ hRξ hiff (spanIn_eq_self_of_isCoherentIdeal hV hI F'.var hJ' hmemX) hJm ?_ hcl hS0
      intro m' hm'
      exact hlift m' ⟨hm'.1, hm'.2.1, fun z hz => hm'.2.2 (by rw [hπ']; exact Submodule.subset_span hz)⟩

end Desingularization.SemistableReduction.SingularLocusIdeals
