import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.IntegralClosureIdealNorm
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.OpenAndClosedMoves
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientLogRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
universe u

namespace BoundaryIdealPrincipal
section
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K]

theorem isCosupportedIn_of_isMonomialIdealAt (hi : IdealSheafProperties k) {U : PointSpace k K} {π m : IdealSheaf k K} (hU : IsOpenSubspace U U) (hm : IsCoherentIdeal U m)
    (hM : ∀ R ∈ U, IsMonomialIdealAt π m R) : IsCosupportedIn U m π := by
  intro R hR f hf
  obtain ⟨-, -, T, -, ⟨f0, hf0T, hf0⟩, hT⟩ := hi.at_pt hU hm hR
  have hex : ∃ g, g ∈ m R ∩ boundaryMonoid π R := by
    by_contra hno
    push Not at hno
    have hemp : m R ∩ boundaryMonoid π R = ∅ := Set.eq_empty_iff_forall_notMem.2 hno
    have h0 : f0 ∈ m R := by rw [hT]; exact Submodule.subset_span hf0T
    rw [hM R hR, hemp] at h0
    simp [spanIn] at h0
    exact hf0 h0
  obtain ⟨g, hgm, hgM⟩ := hex
  obtain ⟨hfR, n, hn⟩ := hgM.2.2 hf
  refine ⟨hfR, n, ?_⟩
  have h1 : spanIn R {g} ⊆ spanIn R (m R) := Submodule.span_mono (Set.singleton_subset_iff.2 hgm)
  exact h1 hn

theorem exists_boundaryIdeal_eq_spanIn_singleton_of_isBase {F₀ : EquivariantBoundaryVariety k K 0} {N? : Option ℕ} (h : IsBase F₀ N?) :
    ∀ R ∈ F₀.X, ∃ g, F₀.π R = spanIn R {g} := by
  cases N? with
  | some N => exact fun R hR => (h.2 R hR).2
  | none => exact fun R hR => h R hR

theorem exists_pullback_boundaryIdeal_eq_spanIn_singleton (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) {K' : Type u} [Field K'] [Algebra k K']
    [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] (F₀ : EquivariantBoundaryVariety k K 0) {l : ℕ} (X' : FrameOverBase F₀ l K')
    (hprin : ∀ R ∈ F₀.X, ∃ g, F₀.π R = spanIn R {g}) {S : Subalgebra k K'} (hlocS : IsLocalSubalgebra S) :
    ∃ g, pullback X'.F.X X'.F.π S = spanIn S {g} := by
  by_cases h0 : ∃ R₀ ∈ X'.F.X, Dominates S R₀
  · obtain ⟨R₀, hR₀, hd⟩ := h0
    rw [hI.pull_at X'.F.var hR₀ hlocS hd, X'.piEq R₀ hR₀]
    obtain ⟨A₀, -, hRA₀, -⟩ := hV.pt X'.F.var hR₀
    have hl₀ : IsLocalSubalgebra (comapBase (K := K) R₀) := CubeExtension.isLocalSubalgebra_comapBase (hB.spec_iff.mp hRA₀).1
    obtain ⟨g, hg⟩ := TorusQuotientPullbackPrincipal.exists_pullToExtension_eq_spanIn_singleton hV F₀.var hprin hl₀
    exact ⟨g, by rw [hg, RatioLevelIdeal.spanIn_spanIn_of_le hd.1]⟩
  · refine ⟨0, ?_⟩
    have : {f | ∃ R₀ ∈ X'.F.X, Dominates S R₀ ∧ f ∈ X'.F.π R₀} = ∅ := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨R₀, hR₀, hd, -⟩; exact h0 ⟨R₀, hR₀, hd⟩
    unfold pullback; rw [this]; exact TorusQuotientPullbackPrincipal.spanIn_empty _
end
end BoundaryIdealPrincipal

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
