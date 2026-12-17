import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.SpanInLocalization
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorDivisors
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation
universe u
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]

def idealOfSet (A : Subalgebra Λ K) (S : Set K) : Ideal A := Ideal.span {a : A | (a : K) ∈ S}

def homogeneousElements {j : ℕ} (G : TorusGrading Λ K j) {A : Subalgebra Λ K} (P : Ideal A) : Set K := {x | x ∈ idealSet P ∧ IsHomogeneous G x}

def IsHomogeneousIdeal {j : ℕ} (G : TorusGrading Λ K j) {A : Subalgebra Λ K} (P : Ideal A) : Prop :=
  ∀ a ∈ P, (a : K) ∈ spanIn A (homogeneousElements G P)

theorem mem_idealOfSet {A : Subalgebra Λ K} {S : Set K} (hS : S ⊆ A) {s : K} (hs : s ∈ S) :
    (⟨s, hS hs⟩ : A) ∈ idealOfSet A S := Ideal.subset_span hs

theorem subset_idealSet_of_idealOfSet_le {A : Subalgebra Λ K} {S : Set K} (hS : S ⊆ A) {P : Ideal A} (hP : idealOfSet A S ≤ P) : S ⊆ idealSet P :=
  fun s hs => ⟨⟨s, hS hs⟩, hP (mem_idealOfSet hS hs), rfl⟩

theorem idealOfSet_le {A : Subalgebra Λ K} {S : Set K} {P : Ideal A} (h : ∀ a : A, (a : K) ∈ S → a ∈ P) :
    idealOfSet A S ≤ P := Ideal.span_le.2 fun a ha => h a ha

theorem isHomogeneousIdeal_of_mem_minimalPrimes {j : ℕ} (G : TorusGrading Λ K j) {A : Subalgebra Λ K} (hA : G.IsHomogeneous A) {S : Set K}
    (hSh : ∀ s ∈ S, IsHomogeneous G s) {P : Ideal A} (hP : P ∈ (idealOfSet A S).minimalPrimes) : IsHomogeneousIdeal G P := by
  classical
  let _ := subalgebraGradedAlgebra G A hA
  have hI : (idealOfSet A S).IsHomogeneous (subalgebraPiece G A) := by
    apply Ideal.homogeneous_span
    intro x hx
    obtain ⟨l, hl⟩ := hSh _ hx
    exact ⟨l, hl⟩
  have hPh : P.IsHomogeneous (subalgebraPiece G A) := isHomogeneous_of_mem_minimalPrimes (subalgebraPiece G A) hI hP
  intro a ha
  have hsum := DirectSum.sum_support_decompose (subalgebraPiece G A) a
  rw [← hsum]
  push_cast
  refine Submodule.sum_mem _ fun l _ => mem_spanIn_of_mem ⟨⟨_, hPh l ha, rfl⟩, ⟨l, ?_⟩⟩
  exact (DirectSum.decompose (subalgebraPiece G A) a l).2

theorem homogeneousElements_subset {j : ℕ} (G : TorusGrading Λ K j) {A : Subalgebra Λ K} (P : Ideal A) : homogeneousElements G P ⊆ (A : Set K) :=
  fun _ hx => idealSet_subset P hx.1

theorem exists_homogeneous_mem_not_mem {j : ℕ} {G : TorusGrading Λ K j} {A : Subalgebra Λ K} {P p : Ideal A} (hP : IsHomogeneousIdeal G P)
    (h : ¬ P ≤ p) : ∃ a : A, a ∈ P ∧ a ∉ p ∧ IsHomogeneous G (a : K) := by
  by_contra hc
  apply h
  intro a ha
  have h1 : (a : K) ∈ spanIn A (idealSet p) := by
    refine spanIn_subset_spanIn ?_ (hP a ha)
    rintro _ ⟨⟨b, hb, rfl⟩, hbh⟩
    exact mem_spanIn_of_mem ⟨b, Classical.byContradiction fun hbp => hc ⟨b, hb, hbp, hbh⟩, rfl⟩
  obtain ⟨c, hc', hce⟩ := (mem_spanIn_idealSet_iff p).1 h1
  rwa [Subtype.ext hce] at hc'

theorem exists_finite_homogeneous_generators {j : ℕ} {G : TorusGrading Λ K j} {A : Subalgebra Λ K} (hAn : IsNoetherianRing A) {P : Ideal A}
    (hP : IsHomogeneousIdeal G P) : ∃ T ⊆ homogeneousElements G P, T.Finite ∧ idealSet P ⊆ spanIn A T := by
  obtain ⟨T, hT, hTf, hTe⟩ := AwayLocalization.exists_finite_subset_spanIn_eq hAn (homogeneousElements_subset G P)
  refine ⟨T, hT, hTf, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  rw [hTe]; exact hP a ha

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorsorDivisors
