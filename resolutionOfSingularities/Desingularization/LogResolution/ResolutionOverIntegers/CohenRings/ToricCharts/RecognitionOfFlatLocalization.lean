import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.FrobeniusTwistLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricPBasisChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.PBasis
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace FrobeniusTwist
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension IsLocalRing
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.FlatRelativelyPerfectRecognition

variable {p : ℕ} [Fact p.Prime]

section
open MvPolynomial

theorem relativeFrobeniusBijectiveAtOfFlat : RelativeFrobeniusBijectiveAtOfFlat.{u} p := by
  intro r Q C _ _ χ c' c'' y' y'' z _ _ H hflat
  letI := (toricPolynomialLift (p := p) χ (Fin.append y' y'')).toAlgebra
  haveI := ToricRelativeFrobenius.charP_toricPolynomialRing (p := p) Q (c' + c'')
  let A := ToricPolynomialRing (ZMod p) Q (c' + c'')
  let D := Localization.AtPrime z
  letI algAD : Algebra A D := ((algebraMap C D).comp (algebraMap A C)).toAlgebra
  haveI : @Module.Flat A D _ _ (@Algebra.toModule _ _ _ _ algAD) := hflat
  haveI := charP_localizationAtPrime (p := p) (z := z)
  haveI : Module.Finite A (FrobeniusTwist p A) := finite_frobeniusTwist_toricPolynomialRing Q (c' + c'') H.toric
  haveI : IsNoetherianRing C := H.noeth
  haveI : IsNoetherianRing (TensorProduct A C (FrobeniusTwist p A)) := IsNoetherianRing.of_finite C _
  haveI : IsNoetherianRing (FrobeniusTwistLocalization (p := p) A C z) :=
    IsLocalization.isNoetherianRing (frobeniusTwistPrimeComplSubmonoid (p := p) A C z) _ inferInstance
  let P : Ideal A := Ideal.comap (algebraMap A D) (maximalIdeal D)
  have hmax : ∀ x : C, x ∈ z → algebraMap C D x ∈ maximalIdeal D := fun x hx =>
    (IsLocalization.AtPrime.to_map_mem_maximal_iff D z x).mpr hx
  have hy' : ∀ i, y' i ∈ z := by
    intro i
    have : algebraMap C D (y' i) ∈ maximalIdeal D := by
      rw [H.rsop]; exact Ideal.mem_sup_right (Ideal.subset_span ⟨i, rfl⟩)
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff D z _).mp this
  have hq : ∀ q : Q, q ≠ 0 → (MvPolynomial.C (AddMonoidAlgebra.single q 1) : A) ∈ P := by
    intro q hq0
    show algebraMap C D (toricPolynomialLift (p := p) χ (Fin.append y' y'') _) ∈ maximalIdeal D
    rw [toricPolynomialLift_C_single]; exact hmax _ (H.chi_mem q hq0)
  have hx : ∀ i : Fin c', (X (Fin.castAdd c'' i) : A) ∈ P := by
    intro i
    show algebraMap C D (toricPolynomialLift (p := p) χ (Fin.append y' y'') _) ∈ maximalIdeal D
    rw [toricPolynomialLift_X, Fin.append_left]; exact hmax _ (hy' i)
  have hm : maximalIdeal D ≤ P.map (algebraMap A D) := by
    rw [H.rsop]
    refine sup_le ?_ ?_
    · rw [Ideal.map_le_iff_le_comap, nonzeroChartIdeal, Ideal.span_le]
      rintro _ ⟨q, rfl⟩
      have e : algebraMap C D (χ (Multiplicative.ofAdd q.1)) =
          algebraMap A D (MvPolynomial.C (AddMonoidAlgebra.single q.1 1)) := by
        show _ = algebraMap C D (toricPolynomialLift (p := p) χ (Fin.append y' y'') _)
        rw [toricPolynomialLift_C_single]
      show algebraMap C D (χ (Multiplicative.ofAdd q.1)) ∈ P.map (algebraMap A D)
      rw [e]; exact Ideal.mem_map_of_mem _ (hq q.1 q.2)
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      have e : algebraMap C D (y' i) = algebraMap A D (X (Fin.castAdd c'' i)) := by
        show _ = algebraMap C D (toricPolynomialLift (p := p) χ (Fin.append y' y'') _)
        rw [toricPolynomialLift_X, Fin.append_left]
      show algebraMap C D (y' i) ∈ P.map (algebraMap A D)
      rw [e]; exact Ideal.mem_map_of_mem _ (hx i)
  let ybar : Fin c'' → ResidueField D := fun j => residue D (algebraMap C D (y'' j))
  have hPB : IsPBasisOfRing p ybar := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.isPBasis_iff_isPBasisOfRing (p := p) ybar).mp H.pbasis
  have hres : ∀ α, residue D (algebraMap A D (lastVariablesMonomial p Q c' c'' α)) = NilpotentLifting.monomial ybar α := by
    intro α
    show residue D (algebraMap C D (toricPolynomialLift (p := p) χ (Fin.append y' y'') (lastVariablesMonomial p Q c' c'' α))) = _
    rw [lastVariablesMonomial, PBasisPair.map_monomial, PBasisPair.map_monomial, PBasisPair.map_monomial]
    congr 1
    funext j
    rw [toricPolynomialLift_X, Fin.append_right]
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hind : ∀ d : (Fin c'' → Fin p) → D,
      ∑ α, d α ^ p * algebraMap A D (lastVariablesMonomial p Q c' c'' α) ∈ maximalIdeal D →
      ∀ α, d α ∈ maximalIdeal D := by
    intro d hd α
    have h0 := (residue_eq_zero_iff _).mpr hd
    simp only [map_sum, map_mul, map_pow, hres] at h0
    obtain ⟨c0, -, hu⟩ := hPB 0
    have h1 := hu (fun α => residue D (d α)) h0.symm
    have h2 := hu 0 (by simp [hp0])
    exact (residue_eq_zero_iff _).mp (congrFun (h1.trans h2.symm) α)
  have hsp : ∀ d : D, ∃ c : (Fin c'' → Fin p) → D,
      d - ∑ α, c α ^ p * algebraMap A D (lastVariablesMonomial p Q c' c'' α) ∈ maximalIdeal D := by
    intro d
    obtain ⟨c0, hc0, -⟩ := hPB (residue D d)
    choose cl hcl using fun α => residue_surjective (c0 α)
    refine ⟨cl, ?_⟩
    rw [← residue_eq_zero_iff, map_sub, map_sum]
    simp only [map_mul, map_pow, hres, hcl]
    rw [← hc0, sub_self]
  have hgen : ∀ x : FrobeniusTwistLocalization (p := p) A C z, ∃ d : (Fin c'' → Fin p) → D,
      x - ∑ α, frobeniusTwistLocalizationIncludeLeft (p := p) A C z (d α) * frobeniusTwistLocalizationIncludeRight (p := p) A C z (lastVariablesMonomial p Q c' c'' α) ∈
        P.map (frobeniusTwistLocalizationIncludeRight (p := p) A C z) := by
    intro x
    obtain ⟨⟨m, s⟩, hms⟩ := IsLocalization.surj (frobeniusTwistPrimeComplSubmonoid (p := p) A C z) x
    obtain ⟨s0, hs0, hss⟩ := s.2
    obtain ⟨c, hc⟩ := exists_sub_sum_frobeniusTwistIncludeLeft_mul_mem (p := p) (C := C) P (lastVariablesMonomial p Q c' c'') (exists_sub_sum_pow_mul_lastVariablesMonomial_mem P hq hx) m
    let w : D := IsLocalization.mk' D (1 : C) (⟨s0, hs0⟩ : z.primeCompl)
    have hu : algebraMap _ (FrobeniusTwistLocalization (p := p) A C z) (s : TensorProduct A C (FrobeniusTwist p A)) *
        frobeniusTwistLocalizationIncludeLeft (p := p) A C z w = 1 := by
      rw [← hss, ← frobeniusTwistLocalizationIncludeLeft_algebraMap, ← map_mul, mul_comm, IsLocalization.mk'_spec, map_one, map_one]
    have hxm : x = algebraMap _ (FrobeniusTwistLocalization (p := p) A C z) m * frobeniusTwistLocalizationIncludeLeft (p := p) A C z w := by
      simp only at hms
      rw [← hms, mul_assoc, hu, mul_one]
    refine ⟨fun α => algebraMap C D (c α) * w, ?_⟩
    have h := Ideal.mul_mem_right (frobeniusTwistLocalizationIncludeLeft (p := p) A C z w) _
      (Ideal.mem_map_of_mem (algebraMap _ (FrobeniusTwistLocalization (p := p) A C z)) hc)
    rw [Ideal.map_map] at h
    change _ ∈ P.map (frobeniusTwistLocalizationIncludeRight (p := p) A C z) at h
    convert h using 1
    rw [hxm, map_sub, map_sum, sub_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [map_mul, map_mul, frobeniusTwistLocalizationIncludeLeft_algebraMap, frobeniusTwistLocalizationIncludeRight, RingHom.comp_apply]
    ring
  have hfin : (localizedRelativeFrobenius (p := p) A C z).Finite := by
    have hfr : (frobenius D p).Finite := finite_frobenius_of_isLocalization z.primeCompl H.ffin
    have e : (localizedRelativeFrobenius (p := p) A C z).comp (frobeniusTwistLocalizationIncludeLeft (p := p) A C z) = frobenius D p :=
      RingHom.ext fun d => by rw [RingHom.comp_apply, localizedRelativeFrobenius_includeLeft, frobenius_def]
    exact RingHom.Finite.of_comp_finite (e ▸ hfr)
  have hbij := bijective_of_flat_of_finite (p := p) (A := A) (D := D) (localizedRelativeFrobenius (p := p) A C z) (frobeniusTwistLocalizationIncludeLeft (p := p) A C z)
    (frobeniusTwistLocalizationIncludeRight (p := p) A C z) localizedRelativeFrobenius_includeLeft localizedRelativeFrobenius_includeRight pow_eq_includeLeft_localizedRelativeFrobenius frobeniusTwistLocalizationIncludeLeft_algebraMap_algebraMap hfin P (fun a ha => ha) hm
    (lastVariablesMonomial p Q c' c'') hgen hind hsp
  exact exists_not_mem_of_bijective_localizedRelativeFrobenius (p := p) A C z H.ffin hbij

theorem recognitionLemma_of_localizationFlatOverToricPolynomial (h1 : LocalizationFlatOverToricPolynomial.{u} p) (h3 : ExistsAwayFlatOfRelativelyPerfect.{u} p) : RecognitionLemma.{u} p :=
  recognitionLemma_of_relativeFrobeniusBijectiveAtOfFlat h1 relativeFrobeniusBijectiveAtOfFlat h3

end

end FrobeniusTwist
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
