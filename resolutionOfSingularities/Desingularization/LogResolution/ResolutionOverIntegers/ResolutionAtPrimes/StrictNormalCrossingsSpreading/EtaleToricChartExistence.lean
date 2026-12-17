import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.CenteredChart
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.CenteredChartExistence
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary
universe u

theorem exists_away_radicalIn_boundaryIdealWithDivisors_eq {k : Type u} [CommRing k] [IsNoetherianRing k] (hI : DivisorIdealFinitelyGenerated k)
    {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {π : IdealSheaf k K} {m : ℕ}
    {D : Fin m → Set (Subalgebra k K)} {A R : Subalgebra k K} (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) (hR : R ∈ spec A)
    {S₀ : Set K} (hS₀ : S₀.Finite) (hgen : IsGeneratedOn A π S₀) (hDf : ∀ i, (D i).Finite)
    (hDv : ∀ i, ∀ O ∈ D i, IsDVRSubalgebra O) {g : K} (hg : g ∈ R) (hrad : radicalIn R (boundaryIdealWithDivisors π D R) = radicalIn R {g}) :
    ∃ u ∈ A, IsUnitIn R u ∧ ∀ R' ∈ spec (away A u), radicalIn R' (boundaryIdealWithDivisors π D R') = radicalIn R' {g} := by
  obtain ⟨T, hTf, hTA, hT⟩ := hI K D A hA hDf hDv
  have hS₁f : {f | ∃ a ∈ S₀, ∃ b ∈ T, f = a * b}.Finite :=
    (hS₀.image2 (fun a b => a * b) hTf).subset (by rintro f ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩)
  have hS₁A : {f | ∃ a ∈ S₀, ∃ b ∈ T, f = a * b} ⊆ A := by
    rintro f ⟨a, ha, b, hb, rfl⟩; exact A.mul_mem (hgen.1 ha) (hTA hb)
  have hbd : ∀ R' ∈ spec A, boundaryIdealWithDivisors π D R' = spanIn R' {f | ∃ a ∈ S₀, ∃ b ∈ T, f = a * b} := fun R' hR' => by
    show spanIn R' {f | ∃ a ∈ π R', ∃ b ∈ allDivisorsIdeal D R', f = a * b} = _
    rw [hgen.2 R' hR', hT R' hR', spanIn_mul_spanIn]
  have hrad' : radicalIn R (spanIn R {f | ∃ a ∈ S₀, ∃ b ∈ T, f = a * b}) = radicalIn R {g} := by
    rw [← hbd R hR]; exact hrad
  obtain ⟨u, hu, huR, hgu, hgpow, -, hsgen⟩ := exists_isUnitIn_away_of_radicalIn_eq hR hS₁f hS₁A hg False hrad' (fun h => h.elim)
  refine ⟨u, hu, huR, fun R' hR' => ?_⟩
  have hR'A : R' ∈ spec A ∧ IsUnitIn R' u := by
    rw [((chartAxioms_of_isNoetherianRing k).away_chart hA hu huR.2.1).2] at hR'; exact hR'
  have hle : away A u ≤ R' := ((chartAxioms_of_isNoetherianRing k).spec_iff.1 hR').2.1
  have hSR' : {f | ∃ a ∈ S₀, ∃ b ∈ T, f = a * b} ⊆ R' := fun x hx =>
    ((chartAxioms_of_isNoetherianRing k).spec_iff.1 hR'A.1).2.1 (hS₁A hx)
  rw [hbd R' hR'A.1]
  exact radicalIn_spanIn_eq_of_pow_mem hSR' (hle hgu) (fun s hs => exists_pow_mem_spanIn_mono _ _ hle (hsgen s hs).1) (exists_pow_mem_spanIn_mono _ _ hle hgpow)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.CenteredChartExistence
