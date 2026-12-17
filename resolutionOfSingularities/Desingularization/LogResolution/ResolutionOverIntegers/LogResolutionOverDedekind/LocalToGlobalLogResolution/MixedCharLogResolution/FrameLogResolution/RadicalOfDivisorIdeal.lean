import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.CenteredChartShrinking
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncCoordinateDrop

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SplitChartBlowup

section
variable {k K : Type u} [CommRing k] [IsNoetherianRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem radicalIn_divisorIdeal_eq_prod {X : PointSpace k K} (hX : IsNormalVariety X) {π : IdealSheaf k K} {m : ℕ} {D : Fin m → Set (Subalgebra k K)}
    (S : Finset (Fin m)) (hDO : ∀ i, ∀ O ∈ D i, O ∈ X ∧ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDVRSubalgebra O ∧ (1 : K) ∈ π O) (hπsub : ∀ R', π R' ⊆ R')
    {A R : Subalgebra k K} (hRA : R ∈ spec A) (hpt : IsChartPoint R) {πR : Set K} (C : LogCoordinates R πR) (hS : IsPositiveOrthant C)
    (hover : ∀ R₁ ∈ spec A, ∃ R₀ ∈ X, Dominates R₁ R₀) (heA : ∀ i, (C.e i : K) ∈ A)
    (hcs : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.IsCentredShrunk R A C.Q C.e) {α β : Fin C.r → ℤ} (hbd : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsBoundaryCompatibleChart π D A C.e α β) (hβ : ∀ i, 0 ≤ β i)
    {ι : Type*} [Fintype ι] (g : ι → Fin C.r)
    (hg : ∀ i, (∃ j, g j = i) ↔ ∃ k, k ∉ S ∧ ∃ O ∈ D k, R ≤ O ∧ (C.e i : K) ∈ nonUnitsIn O) :
    ∀ R' ∈ spec A, radicalIn R' (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.divisorIdeal (⋃ k ∈ (Finset.univ \ S : Finset (Fin m)), D k) R') =
      radicalIn R' {∏ j, ((C.e (g j) : Kˣ) : K)} := by
  classical
  have hB := chartAxioms_of_isNoetherianRing k
  have hle : ∀ R₂ ∈ spec A, A ≤ R₂ := fun R₂ h => le_of_mem_spec h
  have hQ : ∀ a, a ∈ C.Q ↔ ∀ i, 0 ≤ a i := hS
  have hmemD : ∀ O, O ∈ (⋃ k ∈ (Finset.univ \ S : Finset (Fin m)), D k) ↔ ∃ k, k ∉ S ∧ O ∈ D k := by
    intro O; simp [Set.mem_iUnion]
  have hcomp : ∀ k, ∀ O ∈ D k, ∀ R' ∈ spec A, R' ≤ O → O ∈ spec A := by
    intro k O hO R' hR' hRO
    obtain ⟨hOX, ⟨hval, -, -⟩, -⟩ := hDO k O hO
    exact mem_spec_of_isValuationSubalgebra_of_le hX hover hOX hval ((hle R' hR').trans hRO)
  intro R' hR'
  have hPR : ∀ R₂ ∈ spec A, ∏ j, ((C.e (g j) : Kˣ) : K) ∈ R₂ :=
    fun R₂ h => Subalgebra.prod_mem _ (fun j _ => hle R₂ h (heA _))
  apply le_antisymm
  · rintro f ⟨hf, n, hn⟩
    refine Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.MonoidAdjoinDifferences.mem_radicalIn_of_pow_mem (n := n) hf (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.MonoidAdjoinDifferences.spanIn_subset_radicalIn_singleton (fun x hx => ?_) hn)
    have hx' : x ∈ R' ∧ ∀ O ∈ (⋃ k ∈ (Finset.univ \ S : Finset (Fin m)), D k), R' ≤ O → x ∈ nonUnitsIn O := hx
    refine Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.MonoidAdjoinDifferences.mem_radicalIn_singleton_of_forall_mem_spec hx'.1 (hPR R' hR') (fun R₂ hR₂ hPN => ?_)
    have hR₂A : R₂ ∈ spec A := hB.trans hR' hR₂
    obtain ⟨j, -, hj⟩ := exists_mem_nonUnitsIn_of_prod_mem Finset.univ _ (fun j _ => hle R₂ hR₂A (heA _)) hPN
    obtain ⟨k, hkS, O, hO, hRO, hiO⟩ := (hg (g j)).1 ⟨j, rfl⟩
    obtain ⟨η, hηA, hR₂η, hRη, hjη⟩ := exists_mem_spec_ge_of_mem_nonUnitsIn hQ hcs heA hle hR₂A hj
    obtain ⟨-, ⟨hval, hnoe, -⟩, -⟩ := hDO k O hO
    haveI := hnoe
    have hOA : O ∈ spec A := hcomp k O hO R hRA hRO
    have hηO : η ≤ O := le_of_chartUnits_mem_nonUnitsIn hRA hpt C hS (g j) hOA hRO hval hiO hηA hRη hjη
    have hR'R₂ : R' ≤ R₂ := le_of_mem_spec hR₂
    have hxO : x ∈ nonUnitsIn O := hx'.2 O ((hmemD O).2 ⟨k, hkS, hO⟩) ((hR'R₂.trans hR₂η).trans hηO)
    refine ⟨hR'R₂ hx'.1, fun hu => hxO.2 ⟨hxO.1, hu.2.1, (hR₂η.trans hηO) hu.2.2⟩⟩
  · apply radicalIn_singleton_subset
    refine ⟨hPR R' hR', 1, ?_⟩
    rw [pow_one]
    refine Submodule.subset_span ⟨hPR R' hR', fun O hO hR'O => ?_⟩
    obtain ⟨k, hkS, hOk⟩ := (hmemD O).1 hO
    obtain ⟨-, ⟨hval, hnoe, -⟩, h1⟩ := hDO k O hOk
    haveI := hnoe
    have hOA : O ∈ spec A := hcomp k O hOk R' hR' hR'O
    have hloc : IsLocalSubalgebra O := (hB.val hval).1
    have heO : ∀ i, (C.e i : K) ∈ O := fun i => hle O hOA (heA i)
    obtain ⟨i, hi⟩ := exists_chartUnits_mem_nonUnitsIn hbd hβ hOA (Set.mem_iUnion.2 ⟨k, hOk⟩) hloc heO (hπsub O)
    have hRO : R ≤ O := le_of_isCentredShrunk hQ hcs heA hOA hval hi
    obtain ⟨j, rfl⟩ := (hg i).2 ⟨k, hkS, O, hOk, hRO, hi⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), mul_comm]
    exact mul_mem_nonUnitsIn (Subalgebra.prod_mem _ (fun l _ => heO _)) hi

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SplitChartBlowup
