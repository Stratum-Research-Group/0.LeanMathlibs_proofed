import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.CubeSubalgebraToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.NormalizedBlowupToricForm
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.NormalizedBlowupLocalToricForm
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LocalToricForm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.LocalToricForm Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.UnitDenominatorFractions Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood
  Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts (SubalgebraToricChart ExistsToricChartOfPrincipal ToricChartBaseChange ToricChartMonomialProperties)
universe u

section
variable {Λ K : Type u} [CommRing Λ] [IsLocalRing Λ] [Field K] [Algebra Λ K]

theorem isLocalToricForm_of_subalgebraToricChart (hM : ToricChartMonomialProperties Λ) [FaithfulSMul Λ K] {A' A₁ B₀ : Subalgebra Λ K} {p r : ℕ} [Fact p.Prime]
    {κ : Type u} [Field κ] [CharP κ p] {red : Λ →+* κ} {eb mm : ℕ} {sb : Fin eb → Λ} {tt : Fin mm → Λ} {φb : Λ →+* Λ}
    {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α : Fin r → ℤ} (hD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red sb tt φb)
    (hpu : ¬ IsUnit (p : Λ)) (T : SubalgebraToricChart p A' Q e α)
    (hA' : A' = Algebra.adjoin Λ ((A₁ : Set K) ∪ {f | ∃ q ∈ Q, f = unitMonomial e q}))
    (hA₁B : A₁ ≤ B₀) {π' : IdealSheaf Λ K} {R' : Subalgebra Λ K} (hR' : R' ∈ spec A')
    (hπ' : π' R' = spanIn R' {unitMonomial e α}) : IsLocalToricForm B₀ (Set.range fun i => (e i : K)) π' R' := by
  obtain ⟨P, hP, rfl⟩ := hR'
  have hA'R : A' ≤ localizationAt A' P := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hA'C : A' ≤ adjoinLaurentMonomials B₀ (Set.range fun i => (e i : K)) (localizationAt A' P) := by
    intro x hx
    rw [hA'] at hx
    refine (Algebra.adjoin_le (Set.union_subset ?_ ?_)) hx
    · intro a ha
      exact Algebra.subset_adjoin (Or.inl (hA₁B ha))
    · rintro _ ⟨q, hq, rfl⟩
      refine Algebra.subset_adjoin (Or.inr ⟨unitMonomial_mem_laurentMonomials e q, hA'R ?_⟩)
      rw [hA']; exact Algebra.subset_adjoin (Or.inr ⟨q, hq, rfl⟩)
  refine ⟨fun f hf => ?_, fun m hm => ?_⟩
  · obtain ⟨a, b, hb, rfl⟩ := (LaurentAdjoin.mem_localizationAt_iff hP).1 hf
    exact ⟨a, hA'C a.2, b, hA'C b.2, LaurentAdjoin.isUnitIn_localizationAt_of_not_mem hb, rfl⟩
  · obtain ⟨hmR, hm0, hmrad⟩ := hm
    have hmem : unitMonomial e α ∈ π' (localizationAt A' P) := by
      rw [hπ']; exact Submodule.subset_span rfl
    obtain ⟨-, n, hn⟩ := hmrad hmem
    obtain ⟨c, hce⟩ := Submodule.mem_span_singleton.1 hn
    have hdiv : unitMonomial e (n • α) / m ∈ localizationAt A' P := by
      rw [Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.UnitDenominatorFractions.unitMonomial_nsmul, ← hce]
      rw [Submonoid.smul_def, smul_eq_mul, mul_div_assoc, div_self hm0, mul_one]; exact c.2
    obtain ⟨q, -, u, hu, rfl⟩ := (hM p κ red _ _ sb tt φb hD K A' Q e α hpu T (localizationAt A' P) ⟨P, hP, rfl⟩).2.2.1
      m hmR hm0 ⟨n, hdiv⟩
    exact ⟨u, unitMonomial e q, hu, unitMonomial_mem_laurentMonomials e q, rfl⟩

theorem eq_residueChar_of_prime_of_not_isUnit {p₀ : ℕ} [Fact p₀.Prime] {κ : Type u} [Field κ] [CharP κ p₀] {red : Λ →+* κ} {ee mt : ℕ}
    {sb : Fin ee → Λ} {t : Fin mt → Λ} {ph : Λ →+* Λ} (hW : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p₀ κ red sb t ph) {p : ℕ} (hp : p.Prime)
    (hpu : ¬ IsUnit (p : Λ)) : p = p₀ := by
  have h1 : (p : Λ) ∈ RingHom.ker red := by
    rw [hW.red_ker]; exact (IsLocalRing.mem_maximalIdeal _).2 hpu
  have h2 : (p : κ) = 0 := by simpa using (RingHom.mem_ker.1 h1)
  exact ((Nat.prime_dvd_prime_iff_eq (Fact.out : p₀.Prime) hp).1 ((CharP.cast_eq_zero_iff κ p₀ p).1 h2)).symm

theorem one_mem_spanIn_of_isUnitIn {R : Subalgebra Λ K} {g : K} (hu : IsUnitIn R g) : (1 : K) ∈ spanIn R {g} := by
  refine Submodule.mem_span_singleton.2 ⟨⟨g⁻¹, hu.2.2⟩, ?_⟩
  show g⁻¹ * g = 1
  exact inv_mul_cancel₀ hu.2.1

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LocalToricForm
