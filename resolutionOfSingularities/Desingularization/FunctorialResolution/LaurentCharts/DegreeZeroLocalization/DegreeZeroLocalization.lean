import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInverseBasics
import Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.ContractionSpans
import Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.DenominatorsOutsidePrimes
import Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.DividingPowers
import Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.FiniteGeneration
import Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IntegralClosedness
import Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IteratedChartProperties
import Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.WeightZeroElements
namespace Desingularization.FunctorialResolution.LaurentCharts.DegreeZeroLocalization.DegreeZeroLocalization
universe u

section

open AddMonoidAlgebra

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.DegreeZeroLocalization.le_localization (W : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (h : K) : W ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted W h 0 :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.DegreeZeroLocalization.homInv_mem_localization (W : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (h : K) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse h 0 ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted W h 0 :=
  Algebra.subset_adjoin (Or.inr rfl)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.DegreeZeroLocalization.isGradedSub_localization {W : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hW : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra W) {h : K} (hh : h ≠ 0)
    (hhW : (single 0 h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ W) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted W h 0) :=
  _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.OddQuotientLocalization.piInverted_graded hW hh hhW

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.DegreeZeroLocalization.finiteType_and_noetherian_localization {W : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hW : Algebra.FiniteType k W) (h : K) :
    Algebra.FiniteType k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted W h 0) ∧ IsNoetherianRing (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted W h 0) := by
  have hfg : (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted W h 0).FG :=
    _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.adjoin_union_fg ((Subalgebra.fg_iff_finiteType W).2 hW) (Set.finite_singleton _)
  haveI := (Subalgebra.fg_iff_finiteType _).1 hfg
  exact ⟨inferInstance, Algebra.FiniteType.isNoetherianRing k _⟩

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.DegreeZeroLocalization.homInv_mem_localization_of_dvdPow {L : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {c c' : K} {n n' : Fin r → ℤ} (hc : c ≠ 0) (hc' : c' ≠ 0)
    (hd : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.DividesPower L c' n' c n) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c' n' ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted L c n := by
  obtain ⟨N, x, hx, e⟩ := hd
  have key : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c' n' = x * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n ^ N := by
    have h1 : (single n' c' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c' n' = 1 := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.single_mul_monomialInverse hc' n'
    have h2 : (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ N * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n ^ N = 1 := by
      rw [← mul_pow, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.single_mul_monomialInverse hc n, one_pow]
    calc _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c' n' = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c' n' * ((single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ N * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n ^ N) := by rw [h2, mul_one]
      _ = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c' n' * (single n' c' * x * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n ^ N) := by rw [e]
      _ = (single n' c' * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c' n') * (x * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n ^ N) := by ring
      _ = x * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n ^ N := by rw [h1, one_mul]
  rw [key]
  exact (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted L c n).mul_mem (Algebra.subset_adjoin (Or.inl hx))
    ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted L c n).pow_mem (Algebra.subset_adjoin (Or.inr rfl)) N)

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.DegreeZeroLocalization.rootOffZ_localization {W : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {h : K} (hh : h ≠ 0) (hhW : (single 0 h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ W)
    {cπ cπ' : K} {nπ nπ' : Fin r → ℤ} (hcπ : cπ ≠ 0) (hcπ' : cπ' ≠ 0)
    (hd : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.DividesPower (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted W h 0) cπ' nπ' cπ nπ) (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasParityFactorization W cπ' nπ' Finset.univ) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasParityFactorization (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted W h 0) cπ nπ Finset.univ := by
  intro f hf lam hfl
  obtain ⟨N, hN⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.exists_pow_mul_mem_of_mem_awayFromMonomial hh hhW f hf
  have hw : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree ((single 0 h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ N * f) lam := by
    have h0 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree ((single 0 h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ N) 0 := by
      rw [AddMonoidAlgebra.single_pow]
      simpa using _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.isHomogeneousOfDegree_single (r := r) (N • (0 : Fin r → ℤ)) (h ^ N)
    simpa using _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.homogeneous_mul h0 hfl
  obtain ⟨v, hv, v', hv', g, hg, hvv, hvh, hgW, he⟩ := hR _ hN lam hw
  have hsub : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted W cπ' nπ' ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted W h 0) cπ nπ := by
    refine Algebra.adjoin_le ?_
    rintro x (hx | hx)
    · exact Algebra.subset_adjoin (Or.inl (_root_.Desingularization.FunctorialResolution.LaurentCharts.DegreeZeroLocalization.le_localization W h hx))
    · rw [Set.mem_singleton_iff.1 hx]; exact _root_.Desingularization.FunctorialResolution.LaurentCharts.DegreeZeroLocalization.homInv_mem_localization_of_dvdPow hcπ hcπ' hd
  have hhinv : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse h 0 ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted W h 0) cπ nπ :=
    Algebra.subset_adjoin (Or.inl (_root_.Desingularization.FunctorialResolution.LaurentCharts.DegreeZeroLocalization.homInv_mem_localization W h))
  refine ⟨v, hsub hv, v', hsub hv', _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse h 0 ^ N * g,
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted W h 0) cπ nπ).mul_mem ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted _ cπ nπ).pow_mem hhinv N) (hsub hg), hvv, hvh, ?_, ?_⟩
  · refine (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroSubalgebra k K r).mul_mem ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroSubalgebra k K r).pow_mem ?_ N) hgW
    have := _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.isHomogeneousOfDegree_monomialInverse (r := r) h 0
    rw [neg_zero] at this
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.LocalizationIntegrality.mem_degreeZeroSubalgebra_of_isHomogeneousOfDegree_zero this
  · rw [← _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.monomialInv_pow_mul hh 0 N f, he]
    ring

private theorem not_mem_of_dvdPow {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {Q : Ideal R} [hQ : Q.IsPrime] {c c' : K}
    {n n' : Fin r → ℤ} (hd : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.DividesPower R c' n' c n) (h' : (single n' c' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) (h : (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R)
    (hnQ : (⟨_, h⟩ : R) ∉ Q) : (⟨_, h'⟩ : R) ∉ Q := by
  intro hm
  obtain ⟨N, x, hxR, e⟩ := hd
  have e' : (⟨_, h⟩ : R) ^ N = ⟨_, h'⟩ * ⟨x, hxR⟩ := Subtype.ext (by
    rw [SubmonoidClass.coe_pow, MulMemClass.coe_mul]; exact e)
  exact hnQ (hQ.mem_of_pow_mem N (e' ▸ Q.mul_mem_right _ hm))

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.DegreeZeroLocalization.isRegularLocalRing_localization {W : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {h : K} (hh : h ≠ 0) (hhW : (single 0 h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ W)
    {cπ cπ' : K} {nπ nπ' : Fin r → ℤ} (hπ'W : (single nπ' cπ' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ W)
    (hd : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.DividesPower (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted W h 0) cπ' nπ' cπ nπ)
    (hreg : ∀ (P : Ideal W) [P.IsPrime], _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal W P → (⟨_, hπ'W⟩ : W) ∉ P →
      IsRegularLocalRing (Localization.AtPrime P))
    (Q : Ideal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted W h 0)) [hQp : Q.IsPrime] (hQ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted W h 0) Q)
    (hπ : (single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted W h 0) (hπQ : (⟨_, hπ⟩ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted W h 0) ∉ Q) :
    IsRegularLocalRing (Localization.AtPrime Q) := by
  have hAC := _root_.Desingularization.FunctorialResolution.LaurentCharts.DegreeZeroLocalization.le_localization W h
  have hπ'Q := not_mem_of_dvdPow hd (hAC hπ'W) hπ hπQ
  have hunit : (⟨_, hAC hhW⟩ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted W h 0) * ⟨_, _root_.Desingularization.FunctorialResolution.LaurentCharts.DegreeZeroLocalization.homInv_mem_localization W h⟩ = 1 :=
    Subtype.ext (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.single_mul_monomialInverse hh 0)
  have hhQ : (⟨_, hAC hhW⟩ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted W h 0) ∉ Q := fun hm =>
    hQp.ne_top ((Ideal.eq_top_iff_one Q).2 (hunit ▸ Q.mul_mem_right _ hm))
  have hgood : ∀ x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted W h 0, _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.HasDenominatorOutside hAC Q x :=
    _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.hasDenominatorOutside_awayFromMonomial hAC hQp (fun x hx => ⟨1, W.one_mem, fun hm => hQp.ne_top ((Ideal.eq_top_iff_one Q).2 hm),
      by rw [one_mul]; exact hx⟩) hh hhW (hAC hhW) hhQ
  obtain ⟨eq⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.nonempty_localization_equiv_comap hAC Q hgood
  have hP : (⟨_, hπ'W⟩ : W) ∉ Q.comap (Subalgebra.inclusion hAC) := by
    intro hm
    have h2 := Ideal.mem_comap.1 hm
    rw [Subalgebra.inclusion_mk] at h2
    exact hπ'Q h2
  haveI := hreg _ (fun f hf n hn => hQ ⟨f, hAC f.2⟩ hf n (hAC hn)) hP
  exact IsRegularLocalRing.of_ringEquiv eq.symm

end

end Desingularization.FunctorialResolution.LaurentCharts.DegreeZeroLocalization.DegreeZeroLocalization
