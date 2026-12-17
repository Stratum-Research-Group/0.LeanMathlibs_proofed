import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.MonomialOrderSpan
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.RegularToricPrimeAtUnitLocus
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.UnitMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MinimalExponents
open scoped BigOperators
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.BoundaryEquationPrimality Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.ToricChartComponents

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.UnitLocusPoints

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem unitMonomial_nsmul {r : ℕ} (e : Fin r → Kˣ) (n : ℕ) (a : Fin r → ℤ) : unitMonomial e (n • a) = unitMonomial e a ^ n := by
  induction n with
  | zero => unfold unitMonomial; simp
  | succ n ih => rw [succ_nsmul, unitMonomial_add, ih, pow_succ]

theorem unitMonomial_sum {r n : ℕ} (e : Fin r → Kˣ) (f : Fin n → Fin r → ℤ) (s : Finset (Fin n)) :
    unitMonomial e (∑ i ∈ s, f i) = ∏ i ∈ s, unitMonomial e (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => unfold unitMonomial; simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, unitMonomial_add, ih]

theorem isUnitIn_div {R : Subalgebra k K} {a b : K} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a / b) :=
  ⟨by rw [div_eq_mul_inv]; exact R.mul_mem ha.1 hb.2.2, div_ne_zero ha.2.1 hb.2.1,
    by rw [inv_div, div_eq_mul_inv]; exact R.mul_mem hb.1 ha.2.2⟩

theorem isFreeModuloUnits_of_isPrimeSpanIn {u : Subalgebra k K} {r n : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ}
    {t : Fin n → Fin r → ℤ} {φ : Fin n → ((Fin r → ℤ) →+ ℤ)} (hEu : ∀ q ∈ Q, unitMonomial e q ∈ u) (ht : ∀ i, t i ∈ Q)
    (hφu : ∀ i, ∀ q ∈ Q, IsUnitIn u (unitMonomial e q) → φ i q = 0) (hδ : ∀ i j, φ i (t j) = if i = j then 1 else 0)
    (hdec : ∀ a ∈ Q, ∃ (c : Fin n → ℕ) (f₁ f₂ : Fin r → ℤ), f₁ ∈ Q ∧ f₂ ∈ Q ∧ IsUnitIn u (unitMonomial e f₁) ∧
        IsUnitIn u (unitMonomial e f₂) ∧ a + f₂ = f₁ + ∑ i, c i • t i)
    (hpr : ∀ i, IsPrimeSpanIn u (unitMonomial e (t i))) (hna : ∀ i i', i ≠ i' → unitMonomial e (t i) ∉ spanIn u {unitMonomial e (t i')}) :
    IsFreeModuloUnits u Q e t := by
  have hEn : ∀ i, unitMonomial e (t i) ∈ nonUnitsIn u := fun i => ⟨hEu _ (ht i), fun hU' => by
    have := hφu i (t i) (ht i) hU'; rw [hδ i i, if_pos rfl] at this; exact one_ne_zero this⟩
  refine ⟨ht, hEn, fun a ha => ?_, fun c c' b b' hb hb' heq => ?_⟩
  · obtain ⟨c, f₁, f₂, -, -, hu₁, hu₂, hsum⟩ := hdec a ha
    refine ⟨f₁ - f₂, ?_, c, ?_⟩
    · rw [sub_eq_add_neg, unitMonomial_add, unitMonomial_neg, ← div_eq_mul_inv]; exact isUnitIn_div hu₁ hu₂
    · rw [sub_add_eq_add_sub, ← hsum]; abel
  · have key : ∀ (b : Fin r → ℤ) (c : Fin n → ℕ),
        unitMonomial e (b + ∑ i, c i • t i) = unitMonomial e b * ∏ i, unitMonomial e (t i) ^ c i := by
      intro b c; rw [unitMonomial_add, unitMonomial_sum]; simp_rw [unitMonomial_nsmul]
    have h := congrArg (unitMonomial e) heq
    rw [key, key] at h
    exact eq_of_unit_mul_prod_pow_eq _ (fun j => hEu _ (ht j)) (fun j => Units.ne_zero _) hpr hEn hna hb hb' c c' h

end

theorem unitLocusPointsRegular_of_quotientByUnitFaceFree (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (hQ : QuotientByUnitFaceFree Λ) (hP : PrimeMonomialsAtUnitLocus Λ) : UnitLocusPointsRegular Λ := by
  intro p _ κ _ _ red ee m₀ sb t ph hB K _ _ _ π m D V A r Q e α β hp hV hAV T hBd hU R hR hαR hCS u hu hRu hαu
  have : IsNoetherianRing Λ := hB.noeth
  obtain ⟨n, s, φ, hs, hφ, hφu, hδ, hdec⟩ :=
    hQ p κ red ee m₀ sb t ph hB K π D V A Q e α β hp hV hAV T hBd hU R hR hαR hCS u hu hRu hαu
  obtain ⟨hpr, hna⟩ := hP p κ red ee m₀ sb t ph hB K π D V A Q e α β hp hV hAV T hBd hU R hR hαR hCS u hu hRu hαu
    n s φ hs hφ hφu hδ hdec
  have hEu : ∀ q ∈ Q, unitMonomial e q ∈ u := fun q hq => le_of_mem_spec hu (T.emem q hq)
  have hft : IsFreeModuloUnits u Q e s := isFreeModuloUnits_of_isPrimeSpanIn hEu hs hφu hδ hdec (fun i => hpr i) hna
  refine ⟨n, s, hft, ?_, ?_⟩
  · exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.isRegularLocalRingOfSnc_of_isNoetherianRing Λ K (boundaryIdealWithDivisors π D) u (isChartPoint_and_exists_eq_div_of_isNormalVariety hV (hAV hu)).1 (hU u hu hαu).1
  · rw [(hBd u hu).2]; exact radicalIn_unitMonomial_eq_of_isFreeModuloUnits hEu T.βint hft

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.UnitLocusPoints
