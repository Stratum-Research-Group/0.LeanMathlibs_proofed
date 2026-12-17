import Desingularization.SemistableReduction.SncBlowups.StrataMinimalPrimes
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.SncOffLocus
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

section
variable {k : Type u} [Field k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.BoundaryStrataProperties.exists_eq_localizationAt_mem_minimalPrimes (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hS : SncLogCoordProperties k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {φ : Desingularization.LogRegularModels.IdealSheaf k A.K}
    (hφ : Desingularization.LogRegularModels.IsCoherentIdeal A.space φ) (hsncφ : ∀ R ∈ A.space, (1 : A.K) ∈ φ R → Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.F.π R) {ξ : Subalgebra k A.K} {r : ℕ}
    (hξ : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsGenericPointOfStratum A φ ξ r) {O : Subalgebra k A.K} (hξO : ξ ∈ Desingularization.LogRegularModels.spec O) :
    ∃ S : Finset (Subalgebra k A.K), (∀ ζ ∈ S, _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsGenericPointOfStratum A φ ζ 1) ∧ ∃ p ∈ (rankOneStrataIdeal O S).minimalPrimes, ξ = Desingularization.LogRegularModels.localizationAt O p := by
  classical
  obtain ⟨hξX, h1, C, hsnc, hc, hr⟩ := hξ
  obtain ⟨Z, hZ, hcl, -, hZ1⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.BoundaryStrataProperties.exists_isGenericPointOfStratum_one_faces hB hV hI hS A hφ hsncφ hξX h1 C hsnc
  have hE := _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.BoundaryStrataProperties.isEssentiallyFiniteType_of_mem_space hV A hξX
  have hOξ : O ≤ ξ := (hB.spec_iff.1 hξO).2.1
  have hξZ : ∀ i, ξ ≤ Z i := fun i => (hB.spec_iff.1 (hZ i)).2.1
  have heZ : ∀ i, (C.e i : A.K) ∈ Desingularization.LogRegularModels.nonUnits (Z i) := fun i => by
    have : (C.e i : A.K) ∈ closureIdeal (Z i) ξ := by rw [hcl i]; exact mem_spanIn_of_mem rfl
    exact ((mem_closureIdeal_iff (hξZ i)).1 this).2
  obtain ⟨p, hp, hpmem, hξeq, -⟩ := hB.atPrime hOξ hξO
  refine ⟨Finset.univ.image Z, fun ζ hζ => ?_, p, ⟨⟨hp, ?_⟩, ?_⟩, hξeq⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hζ
    exact hZ1 i
  · refine Ideal.span_le.2 ?_
    rintro a ⟨ζ, hζS, hn⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hζS
    exact (hpmem a).2 (mem_nonUnits_of_le (hξZ i) (hOξ a.2) hn).2
  · rintro q ⟨hq, hIq⟩ hqp a ha
    have ha' : (a : A.K) ∈ Desingularization.LogRegularModels.nonUnits ξ := ⟨hOξ a.2, (hpmem a).1 ha⟩
    rw [nonUnits_eq_spanIn_of_numFreeParams_eq_zero hS C hE hsnc hc] at ha'
    have hsub : Submodule.span ξ (Set.range fun i => (C.e i : A.K)) ≤
        Submodule.span ξ (Subtype.val '' {a : O | ∃ ζ ∈ Finset.univ.image Z, (a : A.K) ∈ Desingularization.LogRegularModels.nonUnits ζ}) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      exact mem_spanIn_of_mem_nonUnits_of_le hB hξO (hξZ i)
        (fun x hx hn => mem_spanIn_of_mem
          (show x ∈ Subtype.val '' {a : O | ∃ ζ ∈ Finset.univ.image Z, (a : A.K) ∈ Desingularization.LogRegularModels.nonUnits ζ} from
            ⟨⟨x, hx⟩, ⟨Z i, Finset.mem_image_of_mem Z (Finset.mem_univ i), hn⟩, rfl⟩))
        (monomialBase_mem hS C hE hsnc i) (heZ i)
    obtain ⟨b, hbO, hbu, hb⟩ := (hB.span_loc (hB.spec_iff.1 hξO).2).1 (hsub ha')
    have hmem : ((⟨b, hbO⟩ : O) * a) ∈ rankOneStrataIdeal O (Finset.univ.image Z) := mem_ideal_span_of_mem_spanIn hb
    rcases hq.mem_or_mem (hIq hmem) with h | h
    · exact absurd ((hpmem _).1 (hqp h)) (not_not.2 hbu)
    · exact h

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.BoundaryStrataProperties.finite_setOf_isGenericPointOfStratum (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hS : SncLogCoordProperties k) (hK : KrullProperty k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k)
    {φ : Desingularization.LogRegularModels.IdealSheaf k A.K} (hφ : Desingularization.LogRegularModels.IsCoherentIdeal A.space φ) (hsncφ : ∀ R ∈ A.space, (1 : A.K) ∈ φ R → Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.F.π R) :
    {ξ | ∃ r, _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsGenericPointOfStratum A φ ξ r}.Finite := by
  classical
  set T := (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.BoundaryStrataProperties.finite_setOf_isGenericPointOfStratum_one hB hV hI hS hK A φ).toFinset
  obtain ⟨⟨s, hs, -, hsc, hXs⟩, -⟩ := A.F.var
  refine Set.Finite.subset (Set.Finite.biUnion hs fun O hO => Set.Finite.biUnion T.powerset.finite_toSet
    fun S _ => by
      have := (hB.chart (hsc O hO)).1
      exact (Ideal.finite_minimalPrimes_of_isNoetherianRing O (rankOneStrataIdeal O S)).image (fun p => Desingularization.LogRegularModels.localizationAt O p)) ?_
  rintro ξ ⟨r, hξ⟩
  have hξX' : ξ ∈ A.F.X := hξ.1
  rw [hXs] at hξX'
  obtain ⟨O, hO, hξO⟩ := Set.mem_iUnion₂.1 hξX'
  obtain ⟨S, hS1, p, hp, hξeq⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.BoundaryStrataProperties.exists_eq_localizationAt_mem_minimalPrimes hB hV hI hS A hφ hsncφ hξ hξO
  refine Set.mem_biUnion hO (Set.mem_biUnion ?_ ⟨p, hp, hξeq.symm⟩)
  exact Finset.mem_coe.2 (Finset.mem_powerset.2 fun ζ hζ => (Set.Finite.mem_toFinset _).2 (hS1 ζ hζ))
end
end Desingularization.SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties
