import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.BoundaryPrimeFlatness
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.FaceComplementIdeal

universe w

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts
namespace InteriorMonomialDenominator

variable {p r c : ℕ} [Fact p.Prime] {Q : AddSubmonoid (Fin r → ℤ)} {S : Type w} [CommRing S]

theorem isBoundaryPrime_of_isMaximal (T : ToricAdicChartPair p Q c S) (M : Ideal S) [hM : M.IsMaximal] : IsBoundaryPrime T M := by
  haveI : IsAdicComplete (Ideal.span {(p : S), T.uniformizerCharacter}) S := T.isAdicComplete
  have hjac := IsAdicComplete.le_jacobson_bot (I := Ideal.span {(p : S), T.uniformizerCharacter}) (R := S)
  have hle : (⊥ : Ideal S).jacobson ≤ M := sInf_le ⟨bot_le, hM⟩
  exact ⟨hle (hjac (Ideal.subset_span (by simp))), hle (hjac (Ideal.subset_span (by simp)))⟩

theorem monomial_ne_zero_localizationQuotient (T : ToricAdicChartPair p Q c S) (z : Ideal S) [z.IsPrime] (h : IsBoundaryPrime T z) (q : Q) :
    letI := algebraMonoidAlgebra T.toToricFPair
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial ULiftInt Q (LocalizationQuotient z T.boundaryEquation) q ≠ 0 := by
  letI := algebraMonoidAlgebra T.toToricFPair
  intro h0
  have hE : IsMonoidIdeal Q (∅ : Set (Fin r → ℤ)) := ⟨Set.empty_subset _, fun a ha => ha.elim⟩
  obtain ⟨f, -, hf⟩ := ((flatness_of_isBoundaryPrime T z h).2.1 ∅ hE q).1 (by rw [h0]; exact Ideal.zero_mem _)
  simp at hf

theorem localizationQuotient_monomial_eq (T : ToricAdicChartPair p Q c S) (z : Ideal S) [z.IsPrime] (q : Q) :
    letI := algebraMonoidAlgebra T.toToricFPair
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial ULiftInt Q (LocalizationQuotient z T.boundaryEquation) q = Ideal.Quotient.mk _ (algebraMap S (LocalizationAt z) (T.χ (Multiplicative.ofAdd q))) := by
  letI := algebraMonoidAlgebra T.toToricFPair
  rw [← monomial_eq_character T.toToricFPair q, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.monomial, ← IsScalarTower.algebraMap_apply, Ideal.Quotient.mk_algebraMap]

theorem eq_zero_of_character_mul_eq_zero (T : ToricAdicChartPair p Q c S) (q : Q) (x : S ⧸ Ideal.span {T.boundaryEquation})
    (h : Ideal.Quotient.mk _ (T.χ (Multiplicative.ofAdd q)) * x = 0) : x = 0 := by
  letI := algebraMonoidAlgebra T.toToricFPair
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at h
  rw [Ideal.Quotient.eq_zero_iff_mem]
  by_contra hs
  set J : Ideal S := (Ideal.span {T.boundaryEquation}).colon {s} with hJ
  have hJ1 : J ≠ ⊤ := by
    intro htop
    have h1 : (1 : S) ∈ J := htop ▸ Submodule.mem_top
    rw [hJ, Submodule.mem_colon_singleton, one_smul] at h1
    exact hs h1
  obtain ⟨M, hM, hJM⟩ := Ideal.exists_le_maximal J hJ1
  have hBoundaryMem : T.boundaryEquation ∈ M := hJM (by
    rw [hJ, Submodule.mem_colon_singleton, smul_eq_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))
  have hH := isBoundaryPrime_of_isMaximal T M
  haveI := (regularity_of_isBoundaryPrime T M hH).1
  have hne := monomial_ne_zero_localizationQuotient T M hH q
  rw [localizationQuotient_monomial_eq] at hne
  have h0 : (Ideal.Quotient.mk (Ideal.span {algebraMap S (LocalizationAt M) T.boundaryEquation})
      (algebraMap S (LocalizationAt M) (T.χ (Multiplicative.ofAdd q)))) *
      Ideal.Quotient.mk (Ideal.span {algebraMap S (LocalizationAt M) T.boundaryEquation}) (algebraMap S (LocalizationAt M) s) = 0 := by
    rw [← map_mul, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp h
    exact Ideal.mem_span_singleton'.mpr ⟨algebraMap S _ u, by rw [← map_mul, hu]⟩
  have hs0 := (mul_eq_zero.mp h0).resolve_left hne
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at hs0
  obtain ⟨v, hv⟩ := hs0
  obtain ⟨⟨a, t⟩, rfl⟩ := IsLocalization.mk'_surjective M.primeCompl v
  have e1 : algebraMap S (LocalizationAt M) (a * T.boundaryEquation) = algebraMap S (LocalizationAt M) ((t : S) * s) := by
    rw [map_mul, map_mul, ← IsLocalization.mk'_spec (LocalizationAt M) a t]
    simp only at hv
    rw [← hv]; ring
  obtain ⟨c', hc'⟩ := (IsLocalization.eq_iff_exists M.primeCompl (LocalizationAt M)).mp e1
  have hct : (c' : S) * t ∈ J := by
    rw [hJ, Submodule.mem_colon_singleton, smul_eq_mul]
    exact Ideal.mem_span_singleton'.mpr ⟨(c' : S) * a, by linear_combination hc'⟩
  exact (hM.isPrime.mem_or_mem (hJM hct)).elim c'.2 t.2

end InteriorMonomialDenominator
end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts
