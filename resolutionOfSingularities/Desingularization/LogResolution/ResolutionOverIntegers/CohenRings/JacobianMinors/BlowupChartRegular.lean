import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.BlowupChartNormal
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.RegularOfFiniteProjectiveDimension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization IsLocalRing MvPolynomial
universe u

section
variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ} {N : ℕ}

theorem insert_X_variableChartGenerators_eq (j : Fin N) :
    insert (X j) (ChartRegularity.variableChartGenerators p t N '' Set.Iio (m + 1)) =
      insert (X j) (C '' (ChartRegularity.primeAndParameters p t '' ((Finset.univ : Finset (Fin (m + 1))) : Set (Fin (m + 1))))) := by
  rw [ChartRegularity.variableChartGenerators_image_Iio le_rfl, ChartRegularity.indicesBelow_eq_univ]

theorem insert_parameterChartGenerators_eq (j : Fin N) (i : Fin (m + 1)) :
    insert (C (ChartRegularity.primeAndParameters p t i)) (ChartRegularity.parameterChartGenerators p t j i '' Set.Iio (m + 1)) =
      insert (X j) (C '' (ChartRegularity.primeAndParameters p t '' ((Finset.univ : Finset (Fin (m + 1))) : Set (Fin (m + 1))))) := by
  have hI : Set.Iio (m + 1) = insert m (Set.Iio m) := by
    ext l
    simp only [Set.mem_Iio, Set.mem_insert_iff]
    omega
  have h1 : ChartRegularity.parameterChartGenerators p t j i m = X j := by simp [ChartRegularity.parameterChartGenerators]
  rw [hI, Set.image_insert_eq, h1, Set.insert_comm, ChartRegularity.insert_parameterChartGenerators_image_Iio j i le_rfl, ChartRegularity.insertSuccAboveIndicesBelow_eq_univ]

theorem primeAndParameters_ne_zero (hB : FrobeniusLiftBase Λ p κ red s t φ) (i : Fin (m + 1)) : ChartRegularity.primeAndParameters p t i ≠ 0 := by
  intro h
  have := ChartRegularity.mem_span_primeAndParameters_of_mul_mem hB ∅ (Finset.notMem_empty i) 1 (by rw [h, zero_mul]; exact zero_mem _)
  simp only [Finset.coe_empty, Set.image_empty, Ideal.span_empty, Ideal.mem_bot] at this
  exact one_ne_zero this
end

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem blowupChartIsRegularWithParameter : BlowupChartIsRegularWithParameter Λ p κ red s t φ := by
  intro hB KY _ _ _ N A E j hA x hx
  have hRL := ChartRegularity.isRegularLocalRing_of_frobeniusLiftBase hB
  have : IsDomain Λ := Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isDomain Λ
  have : IsNoetherianRing Λ := hB.noeth
  have hΛ : IsRegularRing Λ := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.FactorialityOfRegularLocalRings.AuslanderBuchsbaumFactoriality.isRegularRing_of_isRegularLocalRing Λ
  have hEC : ∀ a : Λ, ((E (C a) : A) : KY) = algebraMap Λ KY a := fun a => by
    rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]; rfl
  have himg : (fun a => (E a : KY)) '' insert (X j)
      (C '' (ChartRegularity.primeAndParameters p t '' ((Finset.univ : Finset (Fin (m + 1))) : Set (Fin (m + 1))))) =
      chartIdealGenerators p t (E (X j) : KY) := by
    rw [Set.image_insert_eq, Set.image_image, ChartRegularity.primeAndParameters_image_univ]
    ext z
    simp only [Set.mem_insert_iff, Set.mem_image, Set.mem_range, chartIdealGenerators, Set.mem_union,
      Set.mem_singleton_iff, hEC]
    constructor
    · rintro (rfl | ⟨a, (rfl | ⟨l, rfl⟩), rfl⟩)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inl (Or.inl (map_natCast _ _))
      · exact Or.inr ⟨l, rfl⟩
    · rintro ((rfl | rfl) | ⟨l, rfl⟩)
      · exact Or.inr ⟨_, Or.inl rfl, map_natCast _ _⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨_, Or.inr ⟨l, rfl⟩, rfl⟩
  have key : ∀ (x' : MvPolynomial (Fin N) Λ) (g : ℕ → MvPolynomial (Fin N) Λ),
      BlowupRegularSequence.IsRegularSequence A (E.toRingEquiv x') (fun n => E.toRingEquiv (g n)) (m + 1) →
      IsRegularRing (A ⧸ BlowupRegularSequence.prefixIdeal A (E.toRingEquiv x') (fun n => E.toRingEquiv (g n)) (m + 1)) →
      insert x' (g '' Set.Iio (m + 1)) =
        insert (X j) (C '' (ChartRegularity.primeAndParameters p t '' ((Finset.univ : Finset (Fin (m + 1))) : Set (Fin (m + 1))))) →
      (E x' : KY) = x →
      Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (blowupChart A (chartIdealGenerators p t (E (X j) : KY)) x) ∧
        ∀ R ∈ spec (blowupChart A (chartIdealGenerators p t (E (X j) : KY)) x), Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.IsRegularWithParameter R x := by
    intro x' g hrs hq hset hx'
    subst hx'
    rw [← himg, ← hset, Set.image_insert_eq, Set.image_image]
    exact isNormalAffineChart_blowupChart_of_isRegularSequence hΛ A E hA x' g (m + 1) hrs hq
  simp only [chartIdealGenerators, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range] at hx
  rcases hx with (rfl | rfl) | ⟨l, rfl⟩
  · refine key (C (ChartRegularity.primeAndParameters p t 0)) (ChartRegularity.parameterChartGenerators p t j 0) ?_ ?_ (insert_parameterChartGenerators_eq j 0) ?_
    · refine ChartRegularity.isRegularSequence_of_ringEquiv A E.toRingEquiv _ _ _ ?_ (ChartRegularity.mem_span_parameterChartGenerators_of_mul_mem hB j 0)
      show ((E (C (ChartRegularity.primeAndParameters p t 0)) : A) : KY) ≠ 0
      rw [hEC]
      exact fun h => primeAndParameters_ne_zero hB 0 ((FaithfulSMul.algebraMap_injective Λ KY) (by rw [h, map_zero]))
    · exact ChartRegularity.isRegularRing_quotient_prefixIdeal_of_ringEquiv A E.toRingEquiv _ _ _ (ChartRegularity.isRegularRing_quotient_span_parameterChartGenerators hB j 0)
    · rw [hEC]; simp [ChartRegularity.primeAndParameters]
  · refine key (X j) (ChartRegularity.variableChartGenerators p t N) ?_ ?_ (insert_X_variableChartGenerators_eq j) rfl
    · refine ChartRegularity.isRegularSequence_of_ringEquiv A E.toRingEquiv _ _ _ ?_ (ChartRegularity.mem_span_variableChartGenerators_of_mul_mem hB j)
      show ((E (X j) : A) : KY) ≠ 0
      intro h
      have h2 : E (X j) = 0 := Subtype.ext h
      rw [map_eq_zero_iff _ E.injective] at h2
      exact X_ne_zero j h2
    · exact ChartRegularity.isRegularRing_quotient_prefixIdeal_of_ringEquiv A E.toRingEquiv _ _ _ (ChartRegularity.isRegularRing_quotient_span_variableChartGenerators hB j)
  · refine key (C (ChartRegularity.primeAndParameters p t l.succ)) (ChartRegularity.parameterChartGenerators p t j l.succ) ?_ ?_ (insert_parameterChartGenerators_eq j l.succ) ?_
    · refine ChartRegularity.isRegularSequence_of_ringEquiv A E.toRingEquiv _ _ _ ?_ (ChartRegularity.mem_span_parameterChartGenerators_of_mul_mem hB j l.succ)
      show ((E (C (ChartRegularity.primeAndParameters p t l.succ)) : A) : KY) ≠ 0
      rw [hEC]
      exact fun h => primeAndParameters_ne_zero hB _ ((FaithfulSMul.algebraMap_injective Λ KY) (by rw [h, map_zero]))
    · exact ChartRegularity.isRegularRing_quotient_prefixIdeal_of_ringEquiv A E.toRingEquiv _ _ _ (ChartRegularity.isRegularRing_quotient_span_parameterChartGenerators hB j l.succ)
    · rw [hEC]; simp [ChartRegularity.primeAndParameters]
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift
