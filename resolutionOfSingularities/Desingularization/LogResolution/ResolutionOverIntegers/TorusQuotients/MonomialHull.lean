import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CommonCentersOfLogBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelAxioms
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.InvariantMonomialIdeal
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isCosupportedIn_of_isInvariantMonomialIdeal {j : ℕ} {F : EquivariantBoundaryVariety k K j} {V : PointSpace k K} {m : IdealSheaf k K} (hm : IsInvariantMonomialIdeal F V m)
    (hV : ∀ R ∈ V, ∃ A, IsNormalAffineChart A ∧ R ∈ spec A ∧ spec A ⊆ V) : IsCosupportedIn V m (pullback F.X F.π) := by
  intro R hR
  obtain ⟨A, hA, hRA, hAV⟩ := hV R hR
  obtain ⟨S, -, -, ⟨f, hfS, hf0⟩, hJ⟩ := hm.1 A hA hAV
  have hf : f ∈ m R := by rw [hJ R hRA]; exact Submodule.subset_span hfS
  have hmono := hm.2.2 R hR
  have hne : (m R ∩ boundaryMonoid (pullback F.X F.π) R).Nonempty := by
    by_contra hc
    rw [Set.not_nonempty_iff_eq_empty] at hc
    rw [hmono, hc] at hf
    simp [spanIn] at hf
    exact hf0 hf
  obtain ⟨g, hgm, hgM⟩ := hne
  intro x hx
  obtain ⟨hxR, n, hn⟩ := hgM.2.2 hx
  refine ⟨hxR, n, ?_⟩
  have hsub : spanIn R {g} ⊆ spanIn R (m R) := Submodule.span_mono (by simpa using hgm)
  exact hsub hn

theorem exists_isNormalAffineChart_of_isOpenSubspace {V W : PointSpace k K} (h : IsOpenSubspace V W) : ∀ R ∈ V, ∃ A, IsNormalAffineChart A ∧ R ∈ spec A ∧ spec A ⊆ V :=
  fun R hR => h.2 R hR

end

variable (k : Type u) [CommRing k]

theorem isAdmissibleIdeal_and_isInvariantMonomialIdeal_monomialHull (hM3 : MonomialHullIsCoherentMonomial k) (hPQ : PullbackIsAdmissibleIdeal k) {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {j : ℕ}
    {F : EquivariantBoundaryVariety k K j} {I : IdealSheaf k K} {V : PointSpace k K} (hl : IsRegularInvariantOpenOfModel F I V) {J : IdealSheaf k K} (hJ : F.IsAdmissibleIdeal F.X J) :
    F.IsAdmissibleIdeal V (monomialHullPullback F J) ∧ IsInvariantMonomialIdeal F V (monomialHullPullback F J) := by
  have hW : F.IsBlowupModel (normalizedBlowup F.X I) := ⟨I, hl.1, rfl⟩
  obtain ⟨hJi, hJinv, hJc⟩ := hPQ K j F (normalizedBlowup F.X I) V J hW hl.2.1 hJ
  obtain ⟨-, h1, h2, h3, h4⟩ := hM3 K j F (normalizedBlowup F.X I) V (pullback F.X J) hW hl.2.1
    (fun R hR => (hl.2.2.2.2 R hR).1) hJi hJc
  have hinv := h4 hl.2.2.2.1 hJinv
  exact ⟨⟨h1, hinv, h2⟩, ⟨h1, hinv, fun R hR => (h3 R hR).1⟩⟩

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.InvariantMonomialIdeal
