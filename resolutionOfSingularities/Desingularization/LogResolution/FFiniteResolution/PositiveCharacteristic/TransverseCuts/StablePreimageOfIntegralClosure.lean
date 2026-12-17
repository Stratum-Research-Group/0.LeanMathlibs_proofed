import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.StableRestrictedIdeals
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u

namespace StableIdealsRestrict
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem isStable_preimageIdeal_integralClosureIdeal (hR : ClosureNormalizationProperties k) (hT : StrictlyStableIdealProperties k) (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hIc : IntegralClosureProperties k)
    (hTor : TorusPresentationProperties k) (hK : PreservationProperties k) (A : LocalizedFrame k) {K' : Type u} [Field K'] [Algebra k K'] (F' : TorusVarietyWithBoundary k K' A.j)
    (c' : PresentationChain F' F'.X) (ξ : Subalgebra k A.K) (ρ : ξ →ₐ[k] K') (φ : IdealSheaf k A.K) (hres : IsRestrictionToClosure A.F F' A.c c' ρ φ)
    (hφ : A.IsStable φ) (J' : IdealSheaf k K') (hJ' : c'.IsStableIdeal F'.X J') :
    A.IsStable (preimageIdeal A.space ρ (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal J')) ∧ IsStrictlyStable A.c (preimageIdeal A.space ρ (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal J')) ∧
      ∀ R ∈ A.space, closureIdeal ξ R ⊆ preimageIdeal A.space ρ (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal J') R ∧ φ R ⊆ radicalIn R (preimageIdeal A.space ρ (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal J') R) := by
  have hXv : IsNormalSeparatedVariety A.space := A.F.var
  obtain ⟨-, -, -, -, hRf, hRq⟩ := hR A.space ξ ρ hXv hres.mem hres.res
  have hform : ∀ J R' R, R' ∈ F'.X → LiesOverInClosure A.space ρ R' R → restrictIdeal A.space ρ J R' = spanIn R' (residueImageSet ρ (J R)) :=
    fun J R' R hR' hb => hRf J R' R (isLocalSubalgebra_of_mem hB hV F'.var hR') hb
  have hJ'idl : IsCoherentIdeal F'.X J' := hJ'.1.1
  have hPidl : IsCoherentIdeal A.space (preimageIdeal A.space ρ (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal J')) :=
    (hRq (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal J') (by rw [← hres.X_eq]; exact hIc.idl hJ'idl)).1
  obtain ⟨M, hM⟩ : ∃ M, ∀ R' ∈ F'.X, powIdeal F'.π M R' ⊆ J' R' := by
    have hcos : IsCosupportedIn F'.X J' F'.π := fun R' hR' => by
      have := hJ'.1.2.2 R' hR'
      rwa [hI.pull_self F'.var F'.idl hR'] at this
    obtain ⟨M₀, h⟩ := hI.pow_le F'.var hJ'idl F'.idl hcos
    exact ⟨M₀, h M₀ le_rfl⟩
  have hJicl : ∀ R' : Subalgebra k K', J' R' ⊆ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R' (J' R') :=
    fun R' x hx => hIc.span.2.2.1 (Submodule.subset_span hx)
  have hφP : ∀ R ∈ A.space, ∀ f ∈ φ R, f ^ M ∈ preimageIdeal A.space ρ (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal J') R := by
    intro R hRX f hf
    have hfR : f ∈ R := (subset_and_spanIn_eq_of_isCoherentIdeal hV hI hXv hφ.1.1 hRX).1 hf
    refine ⟨R.pow_mem hfR M, fun h R' hR' hBel => ?_⟩
    have hR'F : R' ∈ F'.X := hres.X_eq ▸ hR'
    have hfξ : f ∈ ξ := hBel.2.1 hfR
    have he : (⟨f ^ M, h⟩ : ξ) = ⟨f, hfξ⟩ ^ M := Subtype.ext (by simp)
    rw [he, map_pow]
    refine hJicl R' (hM R' hR'F (Submodule.pow_mem_pow _ (Submodule.subset_span ?_) M))
    rw [hres.π_eq R' hR'F, hform φ R' R hR'F hBel]
    exact Submodule.subset_span ⟨⟨f, hfξ⟩, hf, rfl⟩
  have hφrad : ∀ R ∈ A.space, φ R ⊆ radicalIn R (preimageIdeal A.space ρ (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal J') R) := fun R hRX f hf =>
    ⟨(subset_and_spanIn_eq_of_isCoherentIdeal hV hI hXv hφ.1.1 hRX).1 hf, M, Submodule.subset_span (hφP R hRX f hf)⟩
  have hclP : ∀ R ∈ A.space, closureIdeal ξ R ⊆ preimageIdeal A.space ρ (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal J') R := by
    rintro R hRX f ⟨hfR, hfn⟩
    refine ⟨hfR, fun h R' hR' hBel => ?_⟩
    have hz : ρ ⟨f, h⟩ = 0 := (hres.res.2 ⟨f, h⟩).2 (hfn hBel.2.1).2
    rw [hz]
    exact zero_mem_integralClosureIdeal _ _
  have hCos : IsCosupportedIn A.space (preimageIdeal A.space ρ (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal J')) A.F.π := by
    intro R hRX g hg
    have hg' : g ∈ pullback A.space A.F.π R := by rw [hI.pull_self hXv A.F.idl hRX]; exact hg
    obtain ⟨hgR, n, hn⟩ := hφ.1.2.2 R hRX hg'
    rw [(subset_and_spanIn_eq_of_isCoherentIdeal hV hI hXv hφ.1.1 hRX).2] at hn
    refine ⟨hgR, n * M, Submodule.subset_span ?_⟩
    rw [pow_mul]
    exact hφP R hRX _ hn
  have hSSt : IsStrictlyStable A.c (preimageIdeal A.space ρ (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal J')) := by
    intro R hRX p hp f hf e
    obtain ⟨hfR, hfP⟩ := hf
    have hkR : Preserves p.τ (R : Set A.K) := by
      rcases hp with rfl | ⟨m, hm, hpm⟩
      · exact hTor.keeps_sp A.c.isTor A.F.inv R hRX
      · exact preserves_of_mem_presentationsAt hB hV hK hXv m hRX hpm
    refine ⟨hkR f hfR e, fun h R' hR' hBel => ?_⟩
    have hR'F : R' ∈ F'.X := hres.X_eq ▸ hR'
    have hfξ : f ∈ ξ := hBel.2.1 hfR
    have hkicl : ∀ p' : LocalPresentation k K', Preserves p'.τ (R' : Set K') → (∀ g ∈ J' R', HasCoeffsIn (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R' (J' R')) (p'.τ g)) →
        Preserves p'.τ (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R' (J' R')) := by
      intro p' hk hg
      obtain ⟨O', hO', hR'O', -⟩ := hV.pt F'.var hR'F
      obtain ⟨-, hnorm, -, hnoeth, -⟩ := hB.pt ⟨O', hO', hR'O'⟩
      exact hK.kicl p'.τ hnoeth hnorm hk (subset_and_spanIn_eq_of_isCoherentIdeal hV hI F'.var hJ'idl hR'F).1 hg
    obtain ⟨p', hind, hkeep⟩ : ∃ p' : LocalPresentation k K', InducesPresentation ξ ρ p p' ∧ Preserves p'.τ (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R' (J' R')) := by
      rcases hp with rfl | ⟨m, hm, hpm⟩
      · refine ⟨c'.tor, hres.tor, hkicl _ (hTor.keeps_sp c'.isTor F'.inv R' hR'F) fun g hg d => hJicl R' ?_⟩
        exact (hTor.invIdl_iff c'.isTor F'.inv hJ'idl).1 hJ'.1.2.1 R' hR'F g hg d
      · obtain ⟨m', hm', hrel⟩ := forall₂_exists_of_mem_left hres.lifts hm
        obtain ⟨p', hp', hind⟩ := (hrel R' hR'F R hBel).2 p hpm
        exact ⟨p', hind, hkicl _ (preserves_of_mem_presentationsAt hB hV hK F'.var m' hR'F hp') (hJ'.2 m' hm' R' hR'F p' hp')⟩
    obtain ⟨d, hcξ, hd⟩ := exists_coeff_induced_eq_residue hind ⟨f, hfξ⟩ e
    have h1 : ρ ⟨coeff e (p.τ f), h⟩ = coeff d (p'.τ (ρ ⟨f, hfξ⟩)) := hd.symm
    rw [h1]
    exact hkeep _ (hfP hfξ R' hR' hBel) d
  obtain ⟨hT1, -⟩ := hT A
  exact ⟨hT1 _ hPidl hCos hSSt, hSSt, fun R hRX => ⟨hclP R hRX, hφrad R hRX⟩⟩

end StableIdealsRestrict
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
