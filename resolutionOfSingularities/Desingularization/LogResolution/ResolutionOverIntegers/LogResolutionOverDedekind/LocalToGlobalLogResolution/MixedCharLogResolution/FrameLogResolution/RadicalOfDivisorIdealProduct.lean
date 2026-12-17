import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.FinsetProdRadical
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LogPrincipalizationDefs
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RationalPowerIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.LogRegularDivisors
open scoped BigOperators Pointwise
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncOpenLocalization

universe u
variable {k K : Type u} [CommRing k] [IsNoetherianRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem exists_radicalIn_idealMul_divisorIdeal_eq_spanIn {A R : Subalgebra k K} (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) (hRA : R ∈ spec A) {Ds : Set (Subalgebra k K)}
    (hDf : Ds.Finite) (hDv : ∀ O ∈ Ds, IsValuationSubalgebra O) {π : IdealSheaf k K} {S₁ : Set K} (hS₁ : S₁.Finite) (hg : IsGeneratedOn A π S₁) :
    ∃ U : Set K, U.Finite ∧ U ⊆ A ∧ ∃ s ∈ A, IsUnitIn R s ∧ ∀ R' ∈ spec (away A s),
      (∀ O ∈ Ds, R' ≤ O → R ≤ O) ∧
        radicalIn R' (idealMul π (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal Ds) R') = radicalIn R' (spanIn R' U) := by
  classical
  have hB := chartAxioms_of_isNoetherianRing k
  have hcg : ∀ O : Subalgebra k K, ∃ T : Set K, (O ∈ Ds → R ≤ O → (T.Finite ∧ T ⊆ A ∧ T ⊆ nonUnitsIn O ∧ ∀ R' ∈ spec A,
      (R' ≤ O → ∀ f ∈ R', f ∈ nonUnitsIn O → f ∈ spanIn R' T) ∧ (¬ R' ≤ O → (1 : K) ∈ spanIn R' T))) := by
    intro O
    by_cases h : O ∈ Ds ∧ R ≤ O
    · obtain ⟨T, hT⟩ := exists_finite_center_generators hA hRA (hDv O h.1) h.2
      exact ⟨T, fun _ _ => hT⟩
    · exact ⟨∅, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose T hT using hcg
  set F := hDf.toFinset.filter (fun O => R ≤ O) with hF
  have hFm : ∀ O, O ∈ F ↔ O ∈ Ds ∧ R ≤ O := by intro O; simp [F]
  have hTO := fun O (hO : O ∈ F) => hT O ((hFm O).1 hO).1 ((hFm O).1 hO).2
  set M := ∏ O ∈ F, T O
  refine ⟨S₁ * M, hS₁.mul (finite_finset_prod F T fun O hO => (hTO O hO).1), ?_, ?_⟩
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    exact A.mul_mem (hg.1 hx) (finset_prod_subset F T A (fun O hO => (hTO O hO).2.1) hy)
  obtain ⟨s, hsA, hsu, hs⟩ := LogRegularLocus.exists_away_forall_of_finset hB hA (R := R) hDf.toFinset
    (fun O R' => R' ≤ O → R ≤ O) (by
      intro O _
      by_cases h : R ≤ O
      · exact ⟨1, A.one_mem, LogRegularLocus.isUnitIn_one R, fun _ _ _ => h⟩
      · obtain ⟨c, hcA, hcu, hc⟩ := exists_away_forall_not_le_of_not_le hA hRA h
        exact ⟨c, hcA, hcu, fun R' hR' hle => absurd hle (hc R' hR')⟩)
  refine ⟨s, hsA, hsu, fun R' hR' => ?_⟩
  have hN : ∀ O ∈ Ds, R' ≤ O → R ≤ O := fun O hO => hs R' hR' O (hDf.mem_toFinset.2 hO)
  have hR'A : R' ∈ spec A := by rw [(hB.away_chart hA hsA hsu.2.1).2] at hR'; exact hR'.1
  have hAR' : A ≤ R' := (hB.spec_iff.1 hR'A).2.1
  refine ⟨hN, ?_⟩
  have hπ : π R' = spanIn R' S₁ := hg.2 R' hR'A
  set G : Set K := {f | ∃ a ∈ π R', ∃ b ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal Ds R', f = a * b} with hGdef
  have hUG : S₁ * M ⊆ G := by
    rintro _ ⟨x, hx, y, hy, rfl⟩
    refine ⟨x, by rw [hπ]; exact Submodule.subset_span hx, y, ⟨?_, fun O hO hle => ?_⟩, rfl⟩
    · exact finset_prod_subset F T R' (fun O hO z hz => hAR' ((hTO O hO).2.1 hz)) hy
    · exact finset_prod_mem_nonUnitsIn F T (fun O => O) R' (fun O hO => hDv O ((hFm O).1 hO).1)
        (fun O hO z hz => hAR' ((hTO O hO).2.1 hz)) (fun O hO => (hTO O hO).2.2.1) y hy O
        ((hFm O).2 ⟨hO, hN O hO hle⟩) hle
  have hGU : G ⊆ radicalIn R' (spanIn R' (S₁ * M)) := by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    have haR : a ∈ R' := by
      rw [hπ] at ha; exact spanIn_subset (fun x hx => hAR' (hg.1 hx)) ha
    have hbs : ∀ O ∈ F, b ∈ spanIn R' (T O) := by
      intro O hO
      by_cases hle : R' ≤ O
      · exact ((hTO O hO).2.2.2 R' hR'A).1 hle b hb.1 (hb.2 O ((hFm O).1 hO).1 hle)
      · have h1 := mul_mem_spanIn_of_mem hb.1 (((hTO O hO).2.2.2 R' hR'A).2 hle)
        rwa [mul_one] at h1
    have hab : a * b ^ F.card ∈ spanIn R' (S₁ * M) :=
      mul_mem_spanIn_mul (by rw [← hπ]; exact ha) (pow_card_mem_spanIn_finset_prod F T R' hbs)
    refine ⟨R'.mul_mem haR hb.1, F.card + 1, ?_⟩
    rw [LogRegularLocus.spanIn_spanIn]
    have e : (a * b) ^ (F.card + 1) = (a ^ F.card * b) * (a * b ^ F.card) := by ring
    rw [e]; exact mul_mem_spanIn_of_mem (R'.mul_mem (R'.pow_mem haR _) hb.1) hab
  ext f; constructor
  · rintro ⟨hf, n, hn⟩
    apply mem_radicalIn_of_pow_mem hf (n := n)
    unfold idealMul at hn
    rw [LogRegularLocus.spanIn_spanIn] at hn
    exact spanIn_subset_radicalIn hGU hn
  · rintro ⟨hf, n, hn⟩
    refine ⟨hf, n, ?_⟩
    rw [LogRegularLocus.spanIn_spanIn] at hn
    unfold idealMul
    rw [LogRegularLocus.spanIn_spanIn]
    exact Submodule.span_mono hUG hn

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncOpenLocalization
