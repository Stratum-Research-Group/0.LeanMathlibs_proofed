import Desingularization.SemistableReduction.LevelModels.StableIdeals.Strata.SncBoundaryOffZeroLocus
import Desingularization.SemistableReduction.LevelModels.StableIdeals.SncBoundaryStrata
open scoped BigOperators
namespace Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.StratumGenericPoint
open Desingularization.SemistableReduction Desingularization
open Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.SingularLocusIdeals.BoundaryStrataProperties
open Desingularization.SemistableReduction.BallPresentations hiding PresentationChain PresentationChain.CodimLE PresentationChain.IsGaussPoint PresentationChain.IsStable PresentationChain.IsPresentationWordAt ChainLiftsToBlowup CodimLEBlowupAndUnitIdeal PresentationFamily PresentationFamily.presentationsAt
open Desingularization.SemistableReduction.BlowupFamilies.PresentationChain
open Desingularization.SemistableReduction.BirationalAlgebra
open Desingularization.SemistableReduction.Cubes hiding LocalizedFrame LocalizedFrame.ExistsIdealSeeingOnRegion LocalizedFrame.BoundsMutually LocalizedFrame.ExistsIdealSeeingOfLowerCodim LocalizedFrame.Point LocalizedFrame.ExistsIdealSeeingOfSmaller LocalizedFrame.IsStable LocalizedFrame.space LocalizedFrame.levelSet LocalizedFrame.CodimLE LocalizedFrame.effectiveDim LocalizedFrame.idealNorm LocalizedFrame.unitIdeal LocalizedFrame.rank LocalizedFrame.uniformizerIdeal IsFrameLocalization LocalizationProperties
open Desingularization.SemistableReduction.BlowupFamilies.LocalizedFrame
open Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses hiding BlowupCompositionStable ExistsIdealSeeingOnRegion Hypotheses
open Desingularization.SemistableReduction.BlowupFamilies.SemistableCenters.PrincipalizingMonomialBlowup
open Desingularization.SemistableReduction.SingularLocusIdeals hiding InvariantOpenClosureStable
open Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mem_ideal_span_of_mem_spanIn {O : Subalgebra k K} {T : Set O} {y : O} (h : (y : K) ∈ Desingularization.LogRegularModels.spanIn O (Subtype.val '' T)) :
    y ∈ Ideal.span T := by
  have key : ∀ x ∈ Submodule.span O (Subtype.val '' T), ∃ hx : x ∈ O, (⟨x, hx⟩ : O) ∈ Ideal.span T := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => obtain ⟨t, ht, rfl⟩ := hx; exact ⟨t.2, Ideal.subset_span ht⟩
    | zero => exact ⟨O.zero_mem, (Ideal.span T).zero_mem⟩
    | add x x' _ _ h1 h2 =>
      obtain ⟨hx, h1⟩ := h1; obtain ⟨hx', h2⟩ := h2
      exact ⟨O.add_mem hx hx', Ideal.add_mem _ h1 h2⟩
    | smul a x _ h1 =>
      obtain ⟨hx, h1⟩ := h1
      exact ⟨O.mul_mem a.2 hx, Ideal.mul_mem_left _ a h1⟩
  obtain ⟨_, h'⟩ := key _ h; exact h'

def rankOneStrataClosureIdeal (O : Subalgebra k K) (S : Finset (Subalgebra k K)) : Ideal O :=
  Ideal.span {a : O | ∃ ζ ∈ S, (a : K) ∈ Desingularization.LogRegularModels.nonUnits ζ}

section
variable {k : Type u} [Field k]

theorem exists_eq_localizationAt_minimalPrime_of_rankOne (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hS : SncLogCoordProperties k) (A : UniformizerFrame k) {φ : Desingularization.LogRegularModels.IdealSheaf k A.K}
    (hφ : Desingularization.LogRegularModels.IsCoherentIdeal A.space φ) (hsncφ : ∀ R ∈ A.space, (1 : A.K) ∈ φ R → Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.F.π R) {ξ : Subalgebra k A.K} {r : ℕ}
    (hξ : IsStratumGenericPoint A φ ξ r) {O : Subalgebra k A.K} (hξO : ξ ∈ Desingularization.LogRegularModels.spec O) :
    ∃ S : Finset (Subalgebra k A.K), (∀ ζ ∈ S, IsStratumGenericPoint A φ ζ 1) ∧ ∃ p ∈ (rankOneStrataClosureIdeal O S).minimalPrimes, ξ = Desingularization.LogRegularModels.localizationAt O p := by
  classical
  obtain ⟨hξX, h1, C, hsnc, hc, hr⟩ := hξ
  obtain ⟨Z, hZ, hcl, -, hZ1⟩ := exists_rankOne_strata_closureIdeal_eq_monomialBase hB hV hI hS A hφ hsncφ hξX h1 C hsnc
  have hE := isEssentiallyFiniteType_of_mem_space hV A hξX
  have hOξ : O ≤ ξ := (hB.spec_iff.1 hξO).2.1
  have hξZ : ∀ i, ξ ≤ Z i := fun i => (hB.spec_iff.1 (hZ i)).2.1
  have heZ : ∀ i, (C.e i : A.K) ∈ Desingularization.LogRegularModels.nonUnits (Z i) := fun i => by
    have : (C.e i : A.K) ∈ closureIdeal (Z i) ξ := by rw [hcl i]; exact mem_spanIn_of_mem rfl
    exact ((mem_closureIdeal_iff (hξZ i)).1 this).2
  obtain ⟨p, hp, hpmem, hξeq, -⟩ := hB.atPrime hOξ hξO
  refine ⟨Finset.univ.image Z, fun ζ hζ => ?_, p, ⟨⟨hp, ?_⟩, ?_⟩, hξeq⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hζ; exact hZ1 i
  · refine Ideal.span_le.2 ?_
    rintro a ⟨ζ, hζS, hn⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hζS
    exact (hpmem a).2 (mem_nonUnits_of_le (hξZ i) (hOξ a.2) hn).2
  · rintro q ⟨hq, hIq⟩ hqp a ha
    have ha' : (a : A.K) ∈ Desingularization.LogRegularModels.nonUnits ξ := ⟨hOξ a.2, (hpmem a).1 ha⟩
    rw [nonUnits_eq_spanIn_monomialBase hS C hE hsnc hc] at ha'
    have hsub : Submodule.span ξ (Set.range fun i => (C.e i : A.K)) ≤
        Submodule.span ξ (Subtype.val '' {a : O | ∃ ζ ∈ Finset.univ.image Z, (a : A.K) ∈ Desingularization.LogRegularModels.nonUnits ζ}) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      exact mem_spanIn_of_mem_nonUnits_of_le hB hξO (hξZ i) (fun x hx hn => mem_spanIn_of_mem (show x ∈ Subtype.val '' {a : O | ∃ ζ ∈ Finset.univ.image Z, (a : A.K) ∈ Desingularization.LogRegularModels.nonUnits ζ} from
        ⟨⟨x, hx⟩, ⟨Z i, Finset.mem_image_of_mem Z (Finset.mem_univ i), hn⟩, rfl⟩)) (monomialBase_mem hS C hE hsnc i) (heZ i)
    obtain ⟨b, hbO, hbu, hb⟩ := (hB.span_loc (hB.spec_iff.1 hξO).2).1 (hsub ha')
    have hmem : ((⟨b, hbO⟩ : O) * a) ∈ rankOneStrataClosureIdeal O (Finset.univ.image Z) := mem_ideal_span_of_mem_spanIn hb
    rcases hq.mem_or_mem (hIq hmem) with h | h
    · exact absurd ((hpmem _).1 (hqp h)) (not_not.2 hbu)
    · exact h

theorem finite_setOf_isStratumGenericPoint (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hS : SncLogCoordProperties k) (hK : KrullProperty k) (A : UniformizerFrame k)
    {φ : Desingularization.LogRegularModels.IdealSheaf k A.K} (hφ : Desingularization.LogRegularModels.IsCoherentIdeal A.space φ) (hsncφ : ∀ R ∈ A.space, (1 : A.K) ∈ φ R → Desingularization.LogRegularModels.IsRegularWithNormalCrossings A.F.π R) :
    {ξ | ∃ r, IsStratumGenericPoint A φ ξ r}.Finite := by
  classical
  set T := (setOf_isStratumGenericPoint_one_finite hB hV hI hS hK A φ).toFinset
  obtain ⟨⟨s, hs, -, hsc, hXs⟩, -⟩ := A.F.var
  refine Set.Finite.subset (Set.Finite.biUnion hs fun O hO => Set.Finite.biUnion T.powerset.finite_toSet
    fun S _ => by
      have := (hB.chart (hsc O hO)).1
      exact (Ideal.finite_minimalPrimes_of_isNoetherianRing O (rankOneStrataClosureIdeal O S)).image (fun p => Desingularization.LogRegularModels.localizationAt O p)) ?_
  rintro ξ ⟨r, hξ⟩
  have hξX' : ξ ∈ A.F.X := hξ.1
  rw [hXs] at hξX'
  obtain ⟨O, hO, hξO⟩ := Set.mem_iUnion₂.1 hξX'
  obtain ⟨S, hS1, p, hp, hξeq⟩ := exists_eq_localizationAt_minimalPrime_of_rankOne hB hV hI hS A hφ hsncφ hξ hξO
  refine Set.mem_biUnion hO (Set.mem_biUnion ?_ ⟨p, hp, hξeq.symm⟩)
  exact Finset.mem_coe.2 (Finset.mem_powerset.2 fun ζ hζ => (Set.Finite.mem_toFinset _).2 (hS1 ζ hζ))
end
end Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.StratumGenericPoint
