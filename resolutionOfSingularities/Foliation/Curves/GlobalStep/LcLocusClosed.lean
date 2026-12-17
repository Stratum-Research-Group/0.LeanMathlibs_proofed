import Foliation.Curves.GlobalStep.GoodChartExists
import Foliation.Curves.GlobalStep.NilpotentLocusClosed
import Foliation.Curves.GlobalStep.ResolutionAssemblyStatements

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.CompleteModels

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def derivationToSubalgebra (θ : Derivation k K K) (A : Subalgebra k K) (h : ∀ a ∈ A, θ a ∈ A) : Derivation k A A where
  toFun a := ⟨θ a, h a a.2⟩
  map_add' a b := Subtype.ext (by simp)
  map_smul' c a := Subtype.ext (by simp)
  map_one_eq_zero' := Subtype.ext (by simp)
  leibniz' a b := Subtype.ext (by simp [Derivation.leibniz])

theorem derivationToSubalgebra_apply (θ : Derivation k K K) (A : Subalgebra k K) (h : ∀ a ∈ A, θ a ∈ A) (a : A) :
    ((derivationToSubalgebra θ A h a : A) : K) = θ a := rfl

theorem inLogCanonicalLocus_top_of_ne_zero (D : Derivation k K K) (hD : D ≠ 0) : InLogCanonicalLocus k D (⊤ : Subalgebra k K) := by
  refine ⟨1, ⟨fun a _ => Algebra.mem_top, fun l' _ => ⟨l', Algebra.mem_top, (mul_one l').symm⟩⟩, Or.inl ?_⟩
  obtain ⟨s, hs⟩ : ∃ s, D s ≠ 0 := by
    by_contra h
    push_neg at h
    exact hD (Derivation.ext fun s => by simpa using h s)
  refine ⟨s, Algebra.mem_top, ?_⟩
  simp only [IsNonunitIn, one_mul, Algebra.coe_top, Set.mem_univ, not_true_eq_false, or_false]
  exact hs

end

open GlobalStep in
theorem singularLocusClosedByIdeal : SingularLocusClosedByIdeal.{u} := by
  intro k K _ _ _ _ D hD sX AX hXc hs
  haveI := perfectBaseField_of_charZero' k
  have hB := ChartProperties.subalgebraSpectrumProperties k
  have hV := ChartProperties.normalVarietyProperties k
  have hId := ChartProperties.idealSheafAxioms k
  have hX : IsNormalVariety (spaceOfAffineCharts AX) := isVariety_spaceOfAffineCharts hXc hs
  have hreg : ∀ R ∈ spaceOfAffineCharts AX, IsRegularLocalRing R := fun R hR => hs R hR

  have key : ∀ R ∈ spaceOfAffineCharts AX, ∃ A : Subalgebra k K, IsAffineChart A ∧ R ∈ spec A ∧ spec A ⊆ spaceOfAffineCharts AX ∧
      (∃ l : K, ∀ R' ∈ spec A, IsLocalGeneratorAt k D R' l) ∧
      ∃ I : Ideal A, ∀ P : Ideal A, P.IsPrime → (InLogCanonicalLocus k D (localizationAt A P) ↔ ¬ I ≤ P) := by
    intro R hR
    obtain ⟨A, hA, hRA, hAX, l0, hl0, hθA, hgen, n, x, bx, hbx⟩ := exists_chart_generator_and_kaehler_basis D hD hX hreg hR
    refine ⟨A, hA, hRA, hAX, ⟨l0, hgen⟩, ?_⟩
    obtain ⟨I, hI1, -⟩ := exists_ideal_zeroLocus_eq_nilpotentLocus k K A hA.1 hA.2.1 n x bx hbx (l0 • D) (derivationToSubalgebra (l0 • D) A hθA)
      (fun a => rfl)
    refine ⟨I, fun P hP => ?_⟩
    have hmem : localizationAt A P ∈ spec A := ⟨P, hP, rfl⟩
    have hloc : IsLocalRing (localizationAt A P) := hB.loc_iff.1 (hB.spec_iff.1 hmem).1
    rw [inLogCanonicalLocus_iff_isLogCanonicalAt_generator D _ hloc hl0 (hgen _ hmem)]
    exact hI1 P hP (localizationAt A P) (localizationSet_eq_localizationAt hP).symm

  let U : Model k K := {R | R ∈ spaceOfAffineCharts AX ∧ InLogCanonicalLocus k D R}
  have hU : IsOpenSubspace U (spaceOfAffineCharts AX) := by
    refine ⟨fun R h => h.1, fun R hRU => ?_⟩
    obtain ⟨A, hA, hRA, hAX, -, I, hI⟩ := key R hRU.1
    obtain ⟨P, hP, rfl⟩ := hRA
    obtain ⟨i, hiI, hiP⟩ := Set.not_subset.1 ((hI P hP).1 hRU.2)
    have hiU : IsUnitIn (localizationAt A P) (i : K) := by
      by_contra h
      exact hiP ((Localizations.mem_iff_not_isUnitIn_localizationAt hP i).2 h)
    obtain ⟨hAi, hspec⟩ := hB.away_chart hA i.2 hiU.2.1
    refine ⟨away A i, hAi, by rw [hspec]; exact ⟨⟨P, hP, rfl⟩, hiU⟩, ?_⟩
    intro R' hR'
    rw [hspec] at hR'
    obtain ⟨⟨Q, hQ, rfl⟩, hiQ⟩ := hR'
    refine ⟨hAX ⟨Q, hQ, rfl⟩, (hI Q hQ).2 fun hIQ => ?_⟩
    exact (Localizations.mem_iff_not_isUnitIn_localizationAt hQ i).1 (hIQ hiI) hiQ
  have hUne : U.Nonempty := ⟨⊤, hV.top hX, inLogCanonicalLocus_top_of_ne_zero D hD⟩
  have hc := hId.compl hX hU hUne
  simp only at hc
  obtain ⟨hIdl, hone, -⟩ := hc
  have hpi : nonGoodLocusIdeal D (spaceOfAffineCharts AX) =
      fun R => {f | f ∈ R ∧ ∀ R' ∈ spaceOfAffineCharts AX, R ≤ R' → R' ∉ U → f ∈ nonUnits R'} := by
    funext R
    ext f
    simp only [nonGoodLocusIdeal, U, Set.mem_setOf_eq, not_and]
    constructor
    · rintro ⟨hf, h⟩
      exact ⟨hf, fun R' hR' hle hn => h R' hR' hle (hn hR')⟩
    · rintro ⟨hf, h⟩
      exact ⟨hf, fun R' hR' hle hn => h R' hR' hle (fun _ => hn)⟩
  refine ⟨hX, hpi ▸ hIdl, fun R hR => ?_, fun R hR => ?_⟩
  · rw [hpi, hone R hR]
    simp only [U, Set.mem_setOf_eq]
    exact ⟨fun h h' => h h'.2, fun h h' => h ⟨hR, h'⟩⟩
  · obtain ⟨A, hA, hRA, hAX, hl, -⟩ := key R hR
    exact ⟨A, hA, hRA, hAX, hl⟩

end Foliation.Curves.GlobalStep
