import Desingularization.FunctorialResolution.Ingredients.FlatBaseChangeProperties
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SchemeModels.RegularLocusIsOpen.RegularityViaDifferentials
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
import Desingularization.SemistableReduction.LogChartAlgebra.DimensionFormula
import Mathlib
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.Statements
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
open IsLocalRing TensorProduct KaehlerDifferential Module

universe u

namespace Desingularization.FunctorialResolution.RegularityAndDifferentials

theorem exists_mul_eq_zero_of_mem_minimalPrimes {A : Type u} [CommRing A] [IsReduced A] (Q : Ideal A) [Q.IsPrime]
    (hQ : Q ∈ minimalPrimes A) {x : A} (hx : x ∈ Q) : ∃ t : Q.primeCompl, (t : A) * x = 0 := by
  have hr := IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes (A := Localization.AtPrime Q) Q ⊥ hQ
  have hm : algebraMap A (Localization.AtPrime Q) x ∈
      ((⊥ : Ideal A).map (algebraMap A (Localization.AtPrime Q))).radical := by
    rw [hr]; exact Ideal.mem_map_of_mem _ hx
  rw [Ideal.map_bot] at hm
  obtain ⟨n, hn⟩ := hm
  have hnil : IsNilpotent (algebraMap A (Localization.AtPrime Q) x) := ⟨n, by simpa using hn⟩
  exact (IsLocalization.map_eq_zero_iff Q.primeCompl _ _).mp hnil.eq_zero

theorem isLocalization_fractionRing_quotient_minimal {A : Type u} [CommRing A] [IsReduced A] (Q : Ideal A) [Q.IsPrime]
    (hQ : Q ∈ minimalPrimes A) : IsLocalization.AtPrime (FractionRing (A ⧸ Q)) Q where
  map_units := by
    rintro ⟨s, hs⟩
    rw [IsScalarTower.algebraMap_apply A (A ⧸ Q) (FractionRing (A ⧸ Q))]
    refine IsUnit.mk0 _ ?_
    rw [ne_eq, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem]
    exact hs
  surj := by
    intro z
    obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj (nonZeroDivisors (A ⧸ Q)) z
    obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨s', hs'⟩ := Ideal.Quotient.mk_surjective (s : A ⧸ Q)
    have hs0 : s' ∉ Q := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, hs']
      exact nonZeroDivisors.ne_zero s.2
    refine ⟨(a', ⟨s', hs0⟩), ?_⟩
    simp only [IsScalarTower.algebraMap_apply A (A ⧸ Q) (FractionRing (A ⧸ Q)), Ideal.Quotient.algebraMap_eq, hs']
    exact h
  exists_of_eq := by
    intro x y h
    rw [IsScalarTower.algebraMap_apply A (A ⧸ Q) (FractionRing (A ⧸ Q)),
      IsScalarTower.algebraMap_apply A (A ⧸ Q) (FractionRing (A ⧸ Q)) y] at h
    have h1 := IsFractionRing.injective (A ⧸ Q) (FractionRing (A ⧸ Q)) h
    rw [Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq] at h1
    obtain ⟨t, ht⟩ := exists_mul_eq_zero_of_mem_minimalPrimes Q hQ h1
    exact ⟨t, by rw [← sub_eq_zero, ← mul_sub]; exact ht⟩

theorem height_map_quotient_le {A : Type u} [CommRing A] (Q p : Ideal A) [Q.IsPrime] [p.IsPrime] (h : Q ≤ p)
    [hq : (p.map (Ideal.Quotient.mk Q)).IsPrime] : (p.map (Ideal.Quotient.mk Q)).height ≤ p.height := by
  let f : PrimeSpectrum (A ⧸ Q) → PrimeSpectrum A :=
    fun x => ⟨x.asIdeal.comap (Ideal.Quotient.mk Q), Ideal.comap_isPrime _ _⟩
  have hf : StrictMono f := by
    refine Monotone.strictMono_of_injective (fun x y hxy => Ideal.comap_mono hxy) ?_
    intro x y hxy
    have : x.asIdeal.comap (Ideal.Quotient.mk Q) = y.asIdeal.comap (Ideal.Quotient.mk Q) :=
      congrArg PrimeSpectrum.asIdeal hxy
    exact PrimeSpectrum.ext (Ideal.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective this)
  have e1 := PrimeSpectrum.height_eq_orderHeight (⟨p.map (Ideal.Quotient.mk Q), hq⟩ : PrimeSpectrum (A ⧸ Q))
  have e2 := PrimeSpectrum.height_eq_orderHeight (⟨p, inferInstance⟩ : PrimeSpectrum A)
  have hfx : f ⟨p.map (Ideal.Quotient.mk Q), hq⟩ = ⟨p, inferInstance⟩ :=
    PrimeSpectrum.ext (Ideal.ext fun x => Ideal.mem_quotient_iff_mem h)
  have := Order.height_le_height_apply_of_strictMono f hf ⟨p.map (Ideal.Quotient.mk Q), hq⟩
  rw [hfx] at this
  rw [e1, e2]
  exact this

theorem trdeg_fractionRing_quotient_eq_trdeg_residueField (k : Type u) [Field k] {A : Type u} [CommRing A] [Algebra k A] (Q p : Ideal A) [Q.IsPrime]
    [p.IsPrime] (h : Q ≤ p) [(p.map (Ideal.Quotient.mk Q)).IsPrime] :
    Algebra.trdeg k (FractionRing ((A ⧸ Q) ⧸ p.map (Ideal.Quotient.mk Q))) =
      Algebra.trdeg k (ResidueField (Localization.AtPrime p)) := by
  have e1 := Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.DimensionFormula.trdeg_fractionRing k ((A ⧸ Q) ⧸ p.map (Ideal.Quotient.mk Q))
  have e2 := (DoubleQuot.quotQuotEquivQuotOfLEₐ k h).trdeg_eq
  have e3 := Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.DimensionFormula.trdeg_fractionRing k (A ⧸ p)
  have e4 := ((FractionRing.algEquiv (A ⧸ p) p.ResidueField).restrictScalars k).trdeg_eq
  rw [e1]
  exact e2.trans (e3.symm.trans e4)

section
variable (k : Type u) [Field k] [PerfectField k] (A : Type u) [CommRing A] [IsReduced A] [Algebra k A]
  [Algebra.FiniteType k A] (p : Ideal A) [p.IsPrime]

theorem isRegularLocalRing_of_free_differentials (hfree : Module.Free (Localization.AtPrime p) Ω[Localization.AtPrime p⁄k]) :
    IsRegularLocalRing (Localization.AtPrime p) := by
  haveI : Desingularization.PerfectBaseField k := Desingularization.PerfectBaseField.of_perfectField k
  have hD := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.dimensionFormula k
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  obtain ⟨Q, hQ, hQp⟩ := Ideal.exists_minimalPrimes_le (bot_le : (⊥ : Ideal A) ≤ p)
  haveI : Q.IsPrime := hQ.1.1
  set B := Localization.AtPrime p
  haveI : IsLocalization.AtPrime (FractionRing (A ⧸ Q)) Q := isLocalization_fractionRing_quotient_minimal Q hQ
  have hle : p.primeCompl ≤ Q.primeCompl := fun x hx h => hx (hQp h)
  letI : Algebra B (FractionRing (A ⧸ Q)) :=
    IsLocalization.localizationAlgebraOfSubmonoidLe B (FractionRing (A ⧸ Q)) p.primeCompl Q.primeCompl hle
  haveI : IsScalarTower A B (FractionRing (A ⧸ Q)) :=
    IsLocalization.localization_isScalarTower_of_submonoid_le B (FractionRing (A ⧸ Q)) _ _ hle
  haveI : IsLocalization (Q.primeCompl.map (algebraMap A B)) (FractionRing (A ⧸ Q)) :=
    IsLocalization.isLocalization_of_submonoid_le B (FractionRing (A ⧸ Q)) _ _ hle
  haveI : Algebra.FormallyEtale B (FractionRing (A ⧸ Q)) :=
    Algebra.FormallyEtale.of_isLocalization (Q.primeCompl.map (algebraMap A B))
  haveI : IsScalarTower k A (FractionRing (A ⧸ Q)) := IsScalarTower.of_algebraMap_eq (fun x => by
    rw [IsScalarTower.algebraMap_apply k (A ⧸ Q) (FractionRing (A ⧸ Q)),
      IsScalarTower.algebraMap_apply A (A ⧸ Q) (FractionRing (A ⧸ Q)),
      IsScalarTower.algebraMap_apply k A (A ⧸ Q)])
  haveI : IsScalarTower k B (FractionRing (A ⧸ Q)) := IsScalarTower.of_algebraMap_eq (fun x => by
    rw [IsScalarTower.algebraMap_apply k A B, ← IsScalarTower.algebraMap_apply A B (FractionRing (A ⧸ Q)),
      ← IsScalarTower.algebraMap_apply k A (FractionRing (A ⧸ Q))])
  haveI hq' : (p.map (Ideal.Quotient.mk Q)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hQp)
  obtain ⟨n, hn⟩ := Desingularization.SemistableReduction.SchemeModels.RegularLocusIsOpen.exists_trdeg_eq_natCast k (FractionRing (A ⧸ Q))
  obtain ⟨h, d, hh, hd, hhd⟩ := hD (A ⧸ Q) n hn _ hq'
  have hgen : finrank (FractionRing (A ⧸ Q)) (FractionRing (A ⧸ Q) ⊗[B] Ω[B⁄k]) = n := by
    rw [(tensorKaehlerEquivOfFormallyEtale k B (FractionRing (A ⧸ Q))).finrank_eq]
    have := (Desingularization.SemistableReduction.SchemeModels.RegularLocusIsOpen.finrank_kaehlerDifferential_eq_trdeg k (FractionRing (A ⧸ Q))).trans hn
    exact_mod_cast this
  have : Algebra.EssFiniteType k (ResidueField B) :=
    inferInstanceAs (Algebra.EssFiniteType k (B ⧸ maximalIdeal B))
  have hres : finrank (ResidueField B) Ω[ResidueField B⁄k] = d := by
    have h1 := Desingularization.SemistableReduction.SchemeModels.RegularLocusIsOpen.finrank_kaehlerDifferential_eq_trdeg k (ResidueField B)
    have h2 := trdeg_fractionRing_quotient_eq_trdeg_residueField k Q p hQp
    have h3 : (finrank (ResidueField B) Ω[ResidueField B⁄k] : Cardinal.{u}) = d := by
      rw [h1, ← hd, h2]
    exact_mod_cast h3
  have hfib := Desingularization.LogResolution.SchemeModels.IsOpenRegularLocus.finrank_residueField_tensor_kaehlerDifferential k B
  rw [hres] at hfib
  have e1 := Module.finrank_baseChange (R := ResidueField B) (S := B) (M' := Ω[B⁄k])
  have e2 := Module.finrank_baseChange (R := FractionRing (A ⧸ Q)) (S := B) (M' := Ω[B⁄k])
  have hcot : finrank (ResidueField B) (CotangentSpace B) = h := by omega
  have hht : ((h : ℕ) : ℕ∞) ≤ p.height := by rw [← hh]; exact height_map_quotient_le Q p hQp
  have hdim : ringKrullDim B = (p.height : WithBot ℕ∞) := IsLocalization.AtPrime.ringKrullDim_eq_height p B
  rw [IsRegularLocalRing.iff_finrank_cotangentSpace, hdim, hcot]
  refine le_antisymm ?_ ?_
  · exact_mod_cast hht
  · have := ringKrullDim_le_spanFinrank_maximalIdeal B
    rw [hdim, spanFinrank_maximalIdeal_eq_finrank_cotangentSpace, hcot] at this
    exact this

theorem free_differentials_of_regular (hreg : IsRegularLocalRing (Localization.AtPrime p)) :
    Module.Free (Localization.AtPrime p) Ω[Localization.AtPrime p⁄k] := by
  haveI : Desingularization.PerfectBaseField k := Desingularization.PerfectBaseField.of_perfectField k
  have hD := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.dimensionFormula k
  set B := Localization.AtPrime p
  haveI : IsDomain B := Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isDomain B
  set Q := RingHom.ker (algebraMap A B) with hQdef
  haveI : Q.IsPrime := RingHom.ker_isPrime _
  have hQp : Q ≤ p := by
    intro x hx
    rw [← IsLocalization.AtPrime.under_maximalIdeal B p]
    show algebraMap A B x ∈ maximalIdeal B
    rw [RingHom.mem_ker.mp hx]; exact zero_mem _
  haveI hq' : (p.map (Ideal.Quotient.mk Q)).IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker]; exact hQp)
  set q' := p.map (Ideal.Quotient.mk Q)
  letI : Algebra (A ⧸ Q) B :=
    (Ideal.Quotient.lift Q (algebraMap A B) (fun a ha => RingHom.mem_ker.mp ha)).toAlgebra
  have hmk : ∀ a : A, algebraMap (A ⧸ Q) B (Ideal.Quotient.mk Q a) = algebraMap A B a :=
    fun a => Ideal.Quotient.lift_mk _ _ _
  haveI : IsScalarTower A (A ⧸ Q) B := IsScalarTower.of_algebraMap_eq (fun x => (hmk x).symm)
  haveI : IsScalarTower k (A ⧸ Q) B := IsScalarTower.of_algebraMap_eq (fun x => by
    rw [IsScalarTower.algebraMap_apply k A (A ⧸ Q), ← IsScalarTower.algebraMap_apply A (A ⧸ Q) B,
      ← IsScalarTower.algebraMap_apply k A B])
  haveI : IsLocalization.AtPrime B q' :=
    { map_units := by
        rintro ⟨s, hs⟩
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective s
        have ha : a ∉ p := fun h => hs (Ideal.mem_map_of_mem _ h)
        show IsUnit (algebraMap (A ⧸ Q) B (Ideal.Quotient.mk Q a))
        rw [hmk]
        exact IsLocalization.map_units B (⟨a, ha⟩ : p.primeCompl)
      surj := by
        intro z
        obtain ⟨⟨a, s⟩, hz⟩ := IsLocalization.surj p.primeCompl z
        have hs : Ideal.Quotient.mk Q (s : A) ∉ q' := by
          rw [Ideal.mem_quotient_iff_mem hQp]; exact s.2
        refine ⟨(Ideal.Quotient.mk Q a, ⟨_, hs⟩), ?_⟩
        show z * algebraMap (A ⧸ Q) B (Ideal.Quotient.mk Q s) = algebraMap (A ⧸ Q) B (Ideal.Quotient.mk Q a)
        rw [hmk, hmk]
        exact hz
      exists_of_eq := by
        intro x y hxy
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
        refine ⟨1, ?_⟩
        rw [hmk, hmk] at hxy
        rw [OneMemClass.coe_one, one_mul, one_mul, Ideal.Quotient.eq, RingHom.mem_ker, map_sub, sub_eq_zero]
        exact hxy }
  have hiff := Desingularization.SemistableReduction.SchemeModels.RegularLocusIsOpen.isRegularLocalRing_iff_free_kaehlerDifferential k (A ⧸ Q) hD q'
  have e := IsLocalization.algEquiv q'.primeCompl (Localization.AtPrime q') B
  have hreg' : IsRegularLocalRing (Localization.AtPrime q') :=
    IsRegularLocalRing.of_ringEquiv e.symm.toRingEquiv
  haveI hfree' := hiff.mp hreg'
  letI : Algebra (Localization.AtPrime q') B :=
    IsLocalization.localizationAlgebraOfSubmonoidLe (Localization.AtPrime q') B q'.primeCompl q'.primeCompl le_rfl
  haveI : IsScalarTower (A ⧸ Q) (Localization.AtPrime q') B :=
    IsLocalization.localization_isScalarTower_of_submonoid_le (Localization.AtPrime q') B _ _ le_rfl
  haveI : IsLocalization (q'.primeCompl.map (algebraMap (A ⧸ Q) (Localization.AtPrime q'))) B :=
    IsLocalization.isLocalization_of_submonoid_le (Localization.AtPrime q') B _ _ le_rfl
  haveI : Algebra.FormallyEtale (Localization.AtPrime q') B :=
    Algebra.FormallyEtale.of_isLocalization (q'.primeCompl.map (algebraMap (A ⧸ Q) (Localization.AtPrime q')))
  haveI : IsScalarTower k (Localization.AtPrime q') B := IsScalarTower.of_algebraMap_eq (fun x => by
    rw [IsScalarTower.algebraMap_apply k (A ⧸ Q) (Localization.AtPrime q') x,
      ← IsScalarTower.algebraMap_apply (A ⧸ Q) (Localization.AtPrime q') B,
      ← IsScalarTower.algebraMap_apply k (A ⧸ Q) B])
  exact Module.Free.of_equiv (tensorKaehlerEquivOfFormallyEtale k (Localization.AtPrime q') B)

end

theorem regular_iff_free_differentials : Desingularization.FunctorialResolution.Ingredients.RegularIffFreeDifferentials.{u} := by
  intro k _ _ A _ _ _ _ p _
  exact ⟨free_differentials_of_regular k A p, isRegularLocalRing_of_free_differentials k A p⟩

end Desingularization.FunctorialResolution.RegularityAndDifferentials
