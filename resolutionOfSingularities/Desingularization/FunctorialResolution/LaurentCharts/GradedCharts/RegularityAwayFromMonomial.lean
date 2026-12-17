import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.LaurentCharts.Definitions
import Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.DenominatorsOutsidePrimes
import Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.DividingPowers
import Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.GradedSubalgebras
import Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IntegralClosedness
namespace Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.RegularityAwayFromMonomial
universe u

section

open AddMonoidAlgebra

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r : ℕ}

private theorem not_mem_of_dividesPower {R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {Q : Ideal R} [hQ : Q.IsPrime] {c c' : K}
    {n n' : Fin r → ℤ} (hd : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.DividesPower R c' n' c n) (h' : (single n' c' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R) (h : (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R)
    (hnQ : (⟨_, h⟩ : R) ∉ Q) : (⟨_, h'⟩ : R) ∉ Q := by
  intro hm
  obtain ⟨N, x, hxR, e⟩ := hd
  have e' : (⟨_, h⟩ : R) ^ N = ⟨_, h'⟩ * ⟨x, hxR⟩ := Subtype.ext (by
    rw [SubmonoidClass.coe_pow, MulMemClass.coe_mul]; exact e)
  have hpow : (⟨_, h⟩ : R) ^ N ∈ Q := by
    rw [e']
    exact Q.mul_mem_right _ hm
  exact hnQ (hQ.mem_of_pow_mem N hpow)

private theorem isRegularLocalRing_of_hasDenominatorOutside {A C : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hAC : A ≤ C) (Q : Ideal C) [Q.IsPrime]
    (hC : ∀ x ∈ C, _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.HasDenominatorOutside hAC Q x) (hA : IsRegularLocalRing (Localization.AtPrime (Q.comap (Subalgebra.inclusion hAC)))) :
    IsRegularLocalRing (Localization.AtPrime Q) := by
  obtain ⟨eq⟩ := _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.nonempty_localization_equiv_comap hAC Q hC
  exact IsRegularLocalRing.of_ringEquiv eq.symm

private theorem isHomogeneousIdeal_comap {A C : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hAC : A ≤ C) (Q : Ideal C) (hQ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal C Q) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal A (Q.comap (Subalgebra.inclusion hAC)) := fun f hf n h => hQ ⟨f, hAC f.2⟩ hf n (hAC h)

private theorem not_mem_comap_inclusion {A C : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hAC : A ≤ C) (Q : Ideal C) {x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hx : x ∈ A)
    (h : (⟨x, hAC hx⟩ : C) ∉ Q) : (⟨x, hx⟩ : A) ∉ Q.comap (Subalgebra.inclusion hAC) := fun hm => by
  have h2 := Ideal.mem_comap.1 hm
  rw [Subalgebra.inclusion_mk] at h2
  exact h h2

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.iteratedNormalizedBlowupChart_regular_awayFromMonomial (O : Subalgebra k K) (l : Fin r → K) (Gn : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (cn : K) (nn : Fin r → ℤ)
    (GJ : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (cJ : K) (nJ : Fin r → ℤ) (cπ : K) (nπ : Fin r → ℤ) (cπ' : K) (nπ' : Fin r → ℤ)
    (hcπ : cπ ≠ 0) (hcπ' : cπ' ≠ 0) (hπ'Y : (single nπ' cπ' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l)
    (hcn : cn ≠ 0) (hgn : (single nn cn : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) (hGn : Gn ⊆ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l)
    (hcJ : cJ ≠ 0) (hgJ : (single nJ cJ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn)
    (hGJ : GJ ⊆ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn)
    (h1 : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.DividesPower (_root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O l Gn cn nn GJ cJ nJ) cπ nπ cπ' nπ')
    (h2 : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.DividesPower (_root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O l Gn cn nn GJ cJ nJ) cπ' nπ' cπ nπ)
    (hen : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.DividesPower (_root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O l Gn cn nn GJ cJ nJ) cn nn cπ nπ)
    (heJ : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.DividesPower (_root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O l Gn cn nn GJ cJ nJ) cJ nJ cπ nπ)
    (hYreg : ∀ (P : Ideal (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l)) [P.IsPrime], _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) P → (⟨_, hπ'Y⟩ : _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) ∉ P →
      IsRegularLocalRing (Localization.AtPrime P))
    (Q : Ideal (_root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O l Gn cn nn GJ cJ nJ)) [Q.IsPrime] (hQ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal (_root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O l Gn cn nn GJ cJ nJ) Q)
    (hπ : (single nπ cπ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O l Gn cn nn GJ cJ nJ) (hπQ : (⟨_, hπ⟩ : _root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O l Gn cn nn GJ cJ nJ) ∉ Q) :
    IsRegularLocalRing (Localization.AtPrime Q) := by
  have hYR := _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.normalizedLaurentChart_le_iteratedNormalizedBlowupChart O l Gn cn nn GJ cJ nJ
  have hπ'Q := not_mem_of_dividesPower h2 (hYR hπ'Y) hπ hπQ
  have hgnQ := not_mem_of_dividesPower hen (hYR hgn) hπ hπQ
  have hgJR : (single nJ cJ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O l Gn cn nn GJ cJ nJ := _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.le_normalizedGradedBlowup _ GJ cJ nJ hgJ
  have hgJQ := not_mem_of_dividesPower heJ hgJR hπ hπQ
  have hQp : Q.IsPrime := inferInstance
  have hY0 : _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) cπ' nπ' := fun _ hx => Algebra.subset_adjoin (Or.inl hx)
  have hR1 : _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) cπ' nπ') cn nn :=
    _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.normalizedGradedBlowup_le_awayFromMonomial hY0 (hGn.trans hY0)
      (_root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.awayFromMonomial_integrallyClosedIn (_root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.awayFromMonomial_integrallyClosedIn (_root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.normalizedLaurentChart_integrallyClosedIn O l) hcπ' hπ'Y) hcn (hY0 hgn))
  have g0 := _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.hasDenominatorOutside_awayFromMonomial hYR hQp (fun x hx => ⟨1, (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l).one_mem, fun h => hQp.ne_top ((Ideal.eq_top_iff_one Q).2 h),
    by rw [one_mul]; exact hx⟩) hcπ' hπ'Y (hYR hπ'Y) hπ'Q
  have g1 := _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.hasDenominatorOutside_awayFromMonomial hYR hQp g0 hcn (hY0 hgn) (hYR hgn) hgnQ
  have g2 := _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.hasDenominatorOutside_awayFromMonomial hYR hQp g1 hcJ (hR1 hgJ) hgJR hgJQ
  have e := _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.awayFromMonomial_iteratedNormalizedBlowupChart_eq O l Gn cn nn GJ cJ nJ cπ nπ cπ' nπ' hcπ hcπ' hπ'Y hcn hgn hGn hcJ hgJ hGJ h1 h2 hen heJ
  have hgood : ∀ x ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O l Gn cn nn GJ cJ nJ, _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.HasDenominatorOutside hYR Q x := fun x hx =>
    g2 x (e.le (Algebra.subset_adjoin (Or.inl hx)))
  exact isRegularLocalRing_of_hasDenominatorOutside hYR Q hgood (hYreg _ (isHomogeneousIdeal_comap hYR Q hQ) (not_mem_comap_inclusion hYR Q hπ'Y hπ'Q))

end

end Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.RegularityAwayFromMonomial
