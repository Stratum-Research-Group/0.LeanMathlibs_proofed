import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.LogCoordinatesOfSnc
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.ResolutionNearStratumClosure
universe u

theorem goodSignature_of_transverseCutProperties {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k)
    (hRegularParameterProperties : RegularParameterProperties k) (hCB : TransverseCutProperties k) (hTS : SncOfTraceOnStratum k) (hRB : ClosureNormalizationProperties k) : RestrictionLogRegularNearNbhd k := by
  intro A ξ r c E φ σ K' _ _ F' c' ρ hS hres
  have hX : IsNormalSeparatedVariety A.space := A.F.var
  have hρ : IsResidueMap ξ ρ := hres.res
  have hRB' := hRB A.space ξ ρ hX hS.mem hρ
  have hresI : ∀ J R' R, IsLocalSubalgebra R' → LiesOverInClosure A.space ρ R' R → restrictIdeal A.space ρ J R' = spanIn R' (residueImageSet ρ (J R)) :=
    hRB'.2.2.2.2.1
  have hlocX : ∀ R' ∈ F'.X, IsLocalSubalgebra R' ∧ ∃ R, LiesOverInClosure A.space ρ R' R := by
    intro R' hR'
    rw [hres.X_eq] at hR'
    obtain ⟨R, hb, hsp⟩ := hR'
    exact ⟨(hB.spec_iff.1 hsp).1, R, hb⟩
  have hprinc : ∀ (J : IdealSheaf k A.K) R' R, IsLocalSubalgebra R' → LiesOverInClosure A.space ρ R' R → IsCoherentIdeal A.space J → ∀ g, J R = spanIn R {g} →
      ∃ hg : g ∈ ξ, restrictIdeal A.space ρ J R' = spanIn R' {ρ ⟨g, hg⟩} := by
    intro J R' R hloc hb hJ g hg
    have hgR : g ∈ R := subset_of_isCoherentIdeal hV hI hX hJ hb.1 (by rw [hg]; exact Submodule.subset_span rfl)
    refine ⟨hb.2.1 hgR, ?_⟩
    rw [hresI J R' R hloc hb, hg, spanIn_residueImageSet_spanIn hb.2.1 hb.2.2.1 (Set.singleton_subset_iff.2 hgR),
      residueImageSet_singleton (hb.2.1 hgR)]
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
      eq_zero_and_exists_logCoordinates_isSimpleNormalCrossings hB hV hI hRegularParameterProperties hCB hTS hS hρ hb.1 hb.2.1 h1R
    have hR'eq : R' = residueImage ρ R :=
      ((hRB'.2.2.1 R hb.1 hb.2.1).2.2.2.1 hnorm R').1 ⟨by rw [← hres.X_eq]; exact hR', hb⟩
    have hφ0R : (φ0 : A.K) ∈ R :=
      subset_of_isCoherentIdeal hV hI hX hS.phi.1.1.1 hb.1 (by rw [hφg]; exact Submodule.subset_span rfl)
    obtain ⟨hg0, hπ'⟩ := hprinc φ R' R hloc hb hS.phi.1.1.1 φ0 hφg
    rw [← hres.π_eq R' hR'] at hπ'
    subst hR'eq
    refine ⟨⟨ResolutionNearStratumClosure.RadicalEquality.ofRadicalEq C' ?_⟩, hc⟩
    rw [hπ', radicalIn_spanIn (Set.singleton_subset_iff.2 (map_mem_residueImage φ0 hφ0R))]
  · obtain ⟨hc, C, φ0, hsnc, hφg, heM, hxE, hcl, hnorm, ⟨C', hC'⟩, hlift⟩ :=
      eq_zero_and_exists_logCoordinates_isSimpleNormalCrossings hB hV hI hRegularParameterProperties hCB hTS hS hρ hR hRξ h1
    have hRR := hRB'.2.2.1 R hR hRξ
    have hloc' : IsLocalSubalgebra (residueImage ρ R) := hRR.1
    have hiff := hRR.2.2.2.1 hnorm
    have hbel : LiesOverInClosure A.space ρ (residueImage ρ R) R := ⟨hR, hRξ, le_rfl, subset_rfl⟩
    have hmemX : residueImage ρ R ∈ F'.X := by rw [hres.X_eq]; exact ((hiff _).2 rfl).1
    have hφ0R : (φ0 : A.K) ∈ R :=
      subset_of_isCoherentIdeal hV hI hX hS.phi.1.1.1 hR (by rw [hφg]; exact Submodule.subset_span rfl)
    have hπ' : F'.π (residueImage ρ R) = spanIn (residueImage ρ R) {ρ φ0} := by
      obtain ⟨hg0, h⟩ := hprinc φ (residueImage ρ R) R hloc' hbel hS.phi.1.1.1 φ0 hφg
      rw [hres.π_eq _ hmemX, h]
    have hS0 : (nonUnitsIn ξ ∩ Set.range fun i => (C.e i : A.K)) ⊆ monomials A.F.π R := by
      rintro y ⟨-, i, rfl⟩
      exact heM i
    refine ⟨hmemX, isMonomialIdeal_of_eq_spanIn hcl hS0, ?_, ?_, ?_⟩
    · choose x hxM hxE' using hxE
      refine isMonomialIdeal_of_eq_spanIn (S := Set.range x) ?_ (by rintro _ ⟨i, rfl⟩; exact hxM i)
      show spanIn R (⋃ i, E i R) = spanIn R (Set.range x)
      simp only [hxE', spanIn, Submodule.span_iUnion, Submodule.span_eq, ← Set.iUnion_singleton_eq_range]
    · intro hle
      rw [hres.π_eq _ hmemX, hresI σ _ R hloc' hbel, hresI φ _ R hloc' hbel]
      exact Submodule.span_mono (fun z ⟨f, hf, hfz⟩ => ⟨f, hle hf, hfz⟩)
    · intro J' hJ' hJm
      refine isMonomialIdeal_preimage_of_residueMap hρ hRξ hiff (spanIn_eq_self_of_isCoherentIdeal hV hI F'.var hJ' hmemX) hJm ?_ hcl hS0
      intro m' hm'
      exact hlift m' ⟨hm'.1, hm'.2.1, fun z hz => hm'.2.2 (by rw [hπ']; exact Submodule.subset_span hz)⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
