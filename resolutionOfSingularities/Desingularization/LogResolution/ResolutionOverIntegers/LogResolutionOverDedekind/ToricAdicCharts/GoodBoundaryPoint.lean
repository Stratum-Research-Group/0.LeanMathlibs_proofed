import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.SplittingMapOfFreeModuloUnits
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts
open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialUnit Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.MonomialMaximalIdeal Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity

universe u

namespace LogCoordinates

theorem monomial_of_dvd_pow_and_monomialSpan_iff {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
    {red : Λ →+* κ} {ee m₀ : ℕ} {sb : Fin ee → Λ} {t : Fin m₀ → Λ} {ph : Λ →+* Λ} (hB : FrobeniusLiftBase Λ p κ red sb t ph)
    {K : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
    (A : Subalgebra Λ K) {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) (α β : Fin r → ℤ)
    (T : ToricAdicChart p A Q e α β) (P : Ideal A) (hP : P.IsPrime) (hb : unitMonomial e α ∈ nonUnitsIn (localizationAt A P)) :
    (∀ m ∈ localizationAt A P, m ≠ 0 → (∃ n : ℕ, unitMonomial e (n • β) / m ∈ localizationAt A P) →
      ∃ q ∈ Q, ∃ u, IsUnitIn (localizationAt A P) u ∧ m = u * unitMonomial e q) ∧
    (∀ E, IsMonoidIdeal Q E → ∀ q ∈ Q,
      (unitMonomial e q ∈ monomialSpanOfSet (localizationAt A P) e E ↔ ∃ b ∈ Q, IsUnitIn (localizationAt A P) (unitMonomial e b) ∧ q + b ∈ E)) := by
  have hR' : localizationAt A P ∈ spec A := ⟨P, hP, rfl⟩
  have hQR : ∀ q ∈ Q, unitMonomial e q ∈ localizationAt A P := fun q hq => Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt A P (T.emem q hq)
  obtain ⟨z, hz, ⟨hpz, hαz⟩, φ, hloc, hflat, hcomp⟩ := existsFlatLocalBoundaryMap Λ p κ red ee m₀ sb t ph hB K A Q e α β T _ hR' hb
  have hBoundaryPrime : IsBoundaryPrime T.T z := ⟨hpz, hαz⟩
  letI := algebraMonoidAlgebra T.T.toToricFPair
  have H := boundaryPrimeFlatToricHypotheses p Q T.S T.T z hBoundaryPrime
  letI : Algebra A (localizationAt A P) := (Subalgebra.inclusion (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt A P)).toRingHom.toAlgebra
  haveI : IsLocalization.AtPrime (localizationAt A P) P := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isLocalization_atPrime_localizationAt hP (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt A P)
  haveI : IsLocalRing (localizationAt A P) := IsLocalization.AtPrime.isLocalRing (localizationAt A P) P
  have hchi : ∀ q : Q, φ ⟨unitMonomial e q, hQR q q.2⟩ = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial ULiftInt.{u} Q (LocalizationQuotient z T.T.boundaryEquation) q := by
    intro q
    rw [hcomp ⟨unitMonomial e q, T.emem q q.2⟩ (hQR q q.2) _ (T.echi q), MonomialIdealExpansion.monomial_localizationQuotient, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial,
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.FaceRetraction.algebraMonoidAlgebra_single T.T.toToricFPair q]
  exact ⟨MonomialIdealExpansion.exists_eq_unit_mul_unitMonomial_at_boundary H _ e φ hflat hQR hchi T.βint.1, MonomialIdealExpansion.unitMonomial_mem_monomialSpanOfSet_iff_at_boundary H _ e φ hflat hQR hchi⟩

end LogCoordinates

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.LogCoordinates in
theorem chartBoundaryPointIsGood (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] : ChartBoundaryPointIsGood Λ := by
  intro p _ κ _ _ red ee m₀ sb t ph hB K _ _ _ π m D A r Q e α β _hpu T hBd R' hR' hb
  obtain ⟨P, hP, rfl⟩ := hR'
  have hQR : ∀ q ∈ Q, unitMonomial e q ∈ localizationAt A P := fun q hq => Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt A P (T.emem q hq)
  have hF := isFace_unitFaceSet (localizationAt A P) hQR
  obtain ⟨r', φ, s, hs, hker, hr'⟩ := exists_splitSurjective_ker_eq_face_sub T.toric hF
  obtain ⟨C, -, hCm⟩ := exists_logCoordinates_boundaryIdealWithDivisors hB π D A Q e α β T hBd P hP hb φ s hs hker hr'
  have hBP := hBd (localizationAt A P) ⟨P, hP, rfl⟩
  obtain ⟨hc, h5⟩ := monomial_of_dvd_pow_and_monomialSpan_iff hB A Q e α β T P hP hb
  refine ⟨⟨⟨C⟩, ⟨_, hBP.1⟩⟩, ⟨C, hCm⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨C'', hC''⟩
    have hπR : π (localizationAt A P) ⊆ localizationAt A P := by
      rw [hBP.1]
      exact spanIn_subset (Set.singleton_subset_iff.2 (hQR α T.αmem))
    exact exists_isFreeModuloUnits_of_logCoordinates (boundaryIdealWithDivisors_subset hπR) hBP.2 T.βint hQR hc C'' hC''
  · rintro ⟨n, t', ht⟩
    obtain ⟨φ', s', hs', hker', hn, horth⟩ := exists_splitting_map_nonneg_of_isFreeModuloUnits T.toric hF (fun f hf => hf.2)
      (fun q hq hu => ⟨hq, hu⟩) (exists_add_mem_of_isUnitIn_unitMonomial T.toric.2.2 h5) φ s hs hker hr' t' ht
    obtain ⟨C', hC'o, -⟩ := exists_logCoordinates_boundaryIdealWithDivisors hB π D A Q e α β T hBd P hP hb φ' s' hs' hker' hn
    exact ⟨C', hC'o horth⟩

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts
