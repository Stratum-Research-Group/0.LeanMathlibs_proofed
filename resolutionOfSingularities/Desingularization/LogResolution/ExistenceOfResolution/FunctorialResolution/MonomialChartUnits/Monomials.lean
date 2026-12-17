import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.ToroidalPairs
import Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialStructureTransfer
import Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.RegularQuotientOfEtale
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.QuotientIsDomain
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
import Desingularization.LogResolution.ResolutionOverIntegers.IntegerLocalization.IntLocalizationAtPrime
import Desingularization.LogResolution.ResolutionOverIntegers.IntegerLocalization.IntLocalizationAtPrimeSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IntLocalizationAtPrime
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IntLocalizationAtPrimeSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.Monomials
open scoped BigOperators

universe u

section

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.monomial_add {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e (a + b) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e a * _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e b := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial; simp [zpow_add, Finset.prod_mul_distrib]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.monomial_ne_zero {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e a ≠ 0 := Units.ne_zero _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.monomial_nsmul {r : ℕ} (e : Fin r → Kˣ) (n : ℕ) (a : Fin r → ℤ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e (n • a) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e a ^ n := by
  induction n with
  | zero => simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial]
  | succ n ih => rw [succ_nsmul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.monomial_add, ih, pow_succ]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.unit_in_mul {R : Subalgebra k K} {x y : K} (hx : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R x) (hy : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R y) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (x * y) :=
  ⟨R.mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact R.mul_mem hx.2.2 hy.2.2⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.unit_in_inv {R : Subalgebra k K} {x : K} (hx : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R x) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R x⁻¹ :=
  ⟨hx.2.2, inv_ne_zero hx.2.1, by rw [inv_inv]; exact hx.1⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.subalgebra_le_localization (A : Subalgebra k K) (P : Ideal A) : A ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.mem_span_singleton_iff {R : Subalgebra k K} {a x : K} :
    x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {a} ↔ ∃ c ∈ R, x = c * a := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩; exact ⟨c, c.2, Subalgebra.smul_def c a⟩
  · rintro ⟨c, hc, rfl⟩; exact ⟨⟨c, hc⟩, Subalgebra.smul_def _ a⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.span_span_singleton_iff {R : Subalgebra k K} {a x : K} : x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {a}) ↔ x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {a} := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn; rw [Submodule.span_eq]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.self_mem_radical_span_singleton {R : Subalgebra k K} {a : K} (ha : a ∈ R) : a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn R (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {a}) :=
  ⟨ha, 1, by rw [pow_one, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.span_span_singleton_iff, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.mem_span_singleton_iff]; exact ⟨1, R.one_mem, (one_mul a).symm⟩⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.self_mem_radical_singleton {R : Subalgebra k K} {a : K} (ha : a ∈ R) : a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn R {a} :=
  ⟨ha, 1, by rw [pow_one, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.mem_span_singleton_iff]; exact ⟨1, R.one_mem, (one_mul a).symm⟩⟩

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.chart_monomial_units (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ToroidalLogResolution.ToricChartMonomials.{u} p := by
  intro K _ _ _ A r Q e α f' T hfA hrad R hR
  have : IsNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) :=
    IsLocalization.isNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intPrimeToSubmonoid.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)
      (isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm)
  have hM := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomialStructure_of_quotientIsDomain_of_regular (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.quotientIsDomainWithMonomialValuations _)
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.quotientIsRegularOfEtale _)
  have hnu : ¬ IsUnit (p : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) := (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.mixedBase_intLocalizationAtPrime p).1.not_isUnit
  obtain ⟨-, -, hMc, hMd, -, -⟩ := hM K A p Q e α Fact.out hnu (_root_.Desingularization.LogResolution.ExistenceOfResolution.IntLocalizationAtPrime.unramifiedPerfectResidueAtPrimes_intLocalizationAtPrime p p Fact.out hnu).1 T R hR
  have hrR := hrad R hR
  obtain ⟨P, hP, rfl⟩ := hR
  have hAR := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.subalgebra_le_localization A P
  have heA : ∀ q ∈ Q, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q ∈ A := fun q hq => by
    rw [← T.σmono ⟨q, hq⟩]
    show _ ∈ (A : Set K)
    rw [← T.range]; exact ⟨_, rfl⟩
  have heR : ∀ q ∈ Q, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P := fun q hq => hAR (heA q hq)
  have hα : α ∈ Q := T.αint.1
  have hfR : f' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P := hAR hfA
  obtain ⟨n, hn⟩ := (hrR ▸ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.self_mem_radical_span_singleton hfR).2
  obtain ⟨c, hc, hfn⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.mem_span_singleton_iff.1 hn
  obtain ⟨N, hN⟩ := (hrR.symm ▸ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.self_mem_radical_singleton (heR α hα)).2
  obtain ⟨d, hd, heN⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.mem_span_singleton_iff.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.span_span_singleton_iff.1 hN)
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    refine ⟨heR q hq, ?_⟩
    obtain ⟨m, hm⟩ := T.αint.2 q hq
    refine ⟨n * m, c ^ m * _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e (m • α - q), (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P).mul_mem ((_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P).pow_mem hc m) (heR _ hm), ?_⟩
    rw [pow_mul, hfn, mul_pow, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.monomial_nsmul, show m • α = q + (m • α - q) by abel, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.monomial_add]
    ring_nf
  · rintro m hm ⟨n', h, hh, hf⟩
    have hE : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e α ^ (N * n') = (d ^ n' * h) * m := by
      rw [pow_mul, heN, mul_pow, hf]; ring_nf
    have hm0 : m ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hE
      exact pow_ne_zero _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.monomial_ne_zero e α) hE
    refine hMc m hm hm0 ⟨N * n', ?_⟩
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.monomial_nsmul, hE, mul_div_assoc, div_self hm0, mul_one]
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P).mul_mem ((_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P).pow_mem hd n') hh
  · intro q hq q' hq'
    constructor
    · rintro ⟨w, hw, hqw⟩
      have hE : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsMonoidIdeal Q {b | ∃ t ∈ Q, b = q' + t} :=
        ⟨by rintro _ ⟨t, ht, rfl⟩; exact Q.add_mem hq' ht,
         by rintro _ ⟨t, ht, rfl⟩ b hb; exact ⟨t + b, Q.add_mem ht hb, by abel⟩⟩
      have hmem : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomialSpanOfSet (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) e {b | ∃ t ∈ Q, b = q' + t} := by
        unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomialSpanOfSet
        rw [hqw]
        have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q' ∈ ({f | ∃ x ∈ {b | ∃ t ∈ Q, b = q' + t}, f = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e x} : Set K) :=
          ⟨q', ⟨0, Q.zero_mem, by simp⟩, rfl⟩
        have h2 := (Submodule.span (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) _).smul_mem (⟨w, hw.1⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A P) (Submodule.subset_span h1)
        rwa [Subalgebra.smul_def] at h2
      obtain ⟨b, hb, hbU, t, ht, hqt⟩ := ((hMd _ hE) q hq).1 hmem
      refine ⟨b, hb, t, ht, hbU, ?_, hqt⟩
      have h3 : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q' * _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e t = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q' * (w * _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e b) := by
        rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.monomial_add, ← hqt, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.monomial_add, hqw]; ring_nf
      rw [mul_left_cancel₀ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.monomial_ne_zero e q') h3]
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.unit_in_mul hw hbU
    · rintro ⟨c', hc', d', hd', hcU, hdU, h⟩
      refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e d' * (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e c')⁻¹, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.unit_in_mul hdU (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.unit_in_inv hcU), ?_⟩
      have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q * _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e c' = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q' * _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e d' := by
        rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.monomial_add, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.monomial_add, h]
      have hc0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.monomial_ne_zero e c'
      field_simp
      linear_combination h1

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonomialChartUnits.Monomials
