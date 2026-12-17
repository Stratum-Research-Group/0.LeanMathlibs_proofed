import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.MonomialInverseBasics
import Desingularization.FunctorialResolution.LaurentCharts.Definitions
import Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.GradedSubalgebras
import Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IntegralClosedness
import Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.SquareRootClosedness
import Desingularization.FunctorialResolution.LaurentCharts.NormalizedLaurentCharts
namespace Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.DividingPowers
universe u

section

open AddMonoidAlgebra

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r : ℕ}

def _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.DividesPower (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (c' : K) (n' : Fin r → ℤ) (c : K) (n : Fin r → ℤ) : Prop :=
  ∃ (N : ℕ) (h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r), h ∈ R ∧ (single n c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ N = single n' c' * h

private theorem monomialInv_mem_of_pow_eq_mul {B : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} {c c' : K} {n n' : Fin r → ℤ} (hc : c ≠ 0)
    (hc' : c' ≠ 0) (hinv : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c' n' ∈ B) {N : ℕ} {h : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r} (hh : h ∈ B)
    (e : (single n' c' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ^ N = single n c * h) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n ∈ B := by
  have eq : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n = h * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c' n' ^ N :=
    calc _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n * ((single n' c' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c' n') ^ N := by
          rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.single_mul_monomialInverse hc', one_pow, mul_one]
      _ = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n * (single n c * h) * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c' n' ^ N := by rw [mul_pow, ← e]; ring
      _ = h * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c' n' ^ N := by
          rw [← mul_assoc, mul_comm (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n) (single n c), _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.single_mul_monomialInverse hc, one_mul]
  rw [eq]
  exact B.mul_mem hh (B.pow_mem hinv N)

private theorem monomialInv_mem_of_dividesPower {R B : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)} (hRB : R ≤ B) {c c' : K} {n n' : Fin r → ℤ}
    (hc : c ≠ 0) (hc' : c' ≠ 0) (hinv : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c' n' ∈ B) (hd : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.DividesPower R c n c' n') : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c n ∈ B := by
  obtain ⟨N, h, hh, e⟩ := hd
  exact monomialInv_mem_of_pow_eq_mul hc hc' hinv (hRB hh) e

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.awayFromMonomial_iteratedNormalizedBlowupChart_eq (O : Subalgebra k K) (l : Fin r → K) (Gn : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (cn : K) (nn : Fin r → ℤ)
    (GJ : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (cJ : K) (nJ : Fin r → ℤ) (cπ : K) (nπ : Fin r → ℤ) (cπ' : K) (nπ' : Fin r → ℤ)
    (hcπ : cπ ≠ 0) (hcπ' : cπ' ≠ 0) (hπ'Y : (single nπ' cπ' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l)
    (hcn : cn ≠ 0) (hgn : (single nn cn : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) (hGn : Gn ⊆ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l)
    (hcJ : cJ ≠ 0) (hgJ : (single nJ cJ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn)
    (hGJ : GJ ⊆ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn)
    (h1 : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.DividesPower (_root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O l Gn cn nn GJ cJ nJ) cπ nπ cπ' nπ')
    (h2 : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.DividesPower (_root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O l Gn cn nn GJ cJ nJ) cπ' nπ' cπ nπ)
    (hen : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.DividesPower (_root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O l Gn cn nn GJ cJ nJ) cn nn cπ nπ)
    (heJ : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.DividesPower (_root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O l Gn cn nn GJ cJ nJ) cJ nJ cπ nπ) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O l Gn cn nn GJ cJ nJ) cπ nπ = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) cπ' nπ') cn nn) cJ nJ := by
  have iB0 := _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.awayFromMonomial_integrallyClosedIn (_root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.normalizedLaurentChart_integrallyClosedIn O l) hcπ' hπ'Y
  have hY0 : _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) cπ' nπ' := fun _ hx => Algebra.subset_adjoin (Or.inl hx)
  have iB1 := _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.awayFromMonomial_integrallyClosedIn iB0 hcn (hY0 hgn)
  have hR1 : _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) cπ' nπ') cn nn :=
    _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.normalizedGradedBlowup_le_awayFromMonomial hY0 (hGn.trans hY0) iB1
  have iB2 := _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.awayFromMonomial_integrallyClosedIn iB1 hcJ (hR1 hgJ)
  have hRg : _root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O l Gn cn nn GJ cJ nJ ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) cπ' nπ') cn nn) cJ nJ :=
    _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.normalizedGradedBlowup_le_awayFromMonomial hR1 (hGJ.trans hR1) iB2
  have h01 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) cπ' nπ' ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) cπ' nπ') cn nn :=
    fun _ hx => Algebra.subset_adjoin (Or.inl hx)
  have h12 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) cπ' nπ') cn nn ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) cπ' nπ') cn nn) cJ nJ :=
    fun _ hx => Algebra.subset_adjoin (Or.inl hx)
  have hYR := _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.normalizedLaurentChart_le_iteratedNormalizedBlowupChart O l Gn cn nn GJ cJ nJ
  have hRZ : _root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O l Gn cn nn GJ cJ nJ ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O l Gn cn nn GJ cJ nJ) cπ nπ :=
    fun _ hx => Algebra.subset_adjoin (Or.inl hx)
  have hπZ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse cπ nπ ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O l Gn cn nn GJ cJ nJ) cπ nπ := Algebra.subset_adjoin (Or.inr rfl)
  refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_)
  · refine Set.union_subset hRg (Set.singleton_subset_iff.2 ?_)
    exact monomialInv_mem_of_dividesPower hRg hcπ hcπ' (h12 (h01 (Algebra.subset_adjoin (Or.inr rfl)))) h1
  · refine Set.union_subset (Algebra.adjoin_le (Set.union_subset (Algebra.adjoin_le (Set.union_subset
      (hYR.trans hRZ) (Set.singleton_subset_iff.2 ?_))) (Set.singleton_subset_iff.2 ?_)))
      (Set.singleton_subset_iff.2 ?_)
    · exact monomialInv_mem_of_dividesPower hRZ hcπ' hcπ hπZ h2
    · exact monomialInv_mem_of_dividesPower hRZ hcn hcπ hπZ hen
    · exact monomialInv_mem_of_dividesPower hRZ hcJ hcπ hπZ heJ

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.iteratedNormalizedBlowupChart_awayFromMonomial_eq_and_root (O : Subalgebra k K) (l : Fin r → K) (hl : ∀ D, l D ≠ 0) (Gn : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (cn : K)
    (nn : Fin r → ℤ) (GJ : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (cJ : K) (nJ : Fin r → ℤ) (cπ : K) (nπ : Fin r → ℤ) (cπ' : K)
    (nπ' : Fin r → ℤ) (hcπ : cπ ≠ 0) (hcπ' : cπ' ≠ 0) (hπ'Y : (single nπ' cπ' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l)
    (hsq : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IsSquareRootClosedAwayFromMonomial O l cπ' nπ')
    (hcn : cn ≠ 0) (hgn : (single nn cn : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) (hGn : Gn ⊆ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l)
    (hcJ : cJ ≠ 0) (hgJ : (single nJ cJ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn)
    (hGJ : GJ ⊆ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn)
    (h1 : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.DividesPower (_root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O l Gn cn nn GJ cJ nJ) cπ nπ cπ' nπ')
    (h2 : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.DividesPower (_root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O l Gn cn nn GJ cJ nJ) cπ' nπ' cπ nπ)
    (hen : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.DividesPower (_root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O l Gn cn nn GJ cJ nJ) cn nn cπ nπ)
    (heJ : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.DividesPower (_root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O l Gn cn nn GJ cJ nJ) cJ nJ cπ nπ) :
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasParityFactorization (_root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O l Gn cn nn GJ cJ nJ) cπ nπ Finset.univ := by
  have e := _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.awayFromMonomial_iteratedNormalizedBlowupChart_eq O l Gn cn nn GJ cJ nJ cπ nπ cπ' nπ' hcπ hcπ' hπ'Y hcn hgn hGn hcJ hgJ hGJ h1 h2 hen heJ
  have hY0 : _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) cπ' nπ' := fun _ hx => Algebra.subset_adjoin (Or.inl hx)
  have hR1 : _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedGradedBlowup (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) Gn cn nn ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l) cπ' nπ') cn nn :=
    _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.normalizedGradedBlowup_le_awayFromMonomial hY0 (hGn.trans hY0)
      (_root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.awayFromMonomial_integrallyClosedIn (_root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.awayFromMonomial_integrallyClosedIn (_root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.normalizedLaurentChart_integrallyClosedIn O l) hcπ' hπ'Y) hcn (hY0 hgn))
  have hU : _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.IsEvenRoundingClosed (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O l Gn cn nn GJ cJ nJ) cπ nπ) := by
    rw [e]
    exact _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.isEvenRoundingClosed_awayFromMonomial (_root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.isEvenRoundingClosed_awayFromMonomial (_root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.isEvenRoundingClosed_awayFromMonomial_normalizedLaurentChart hl hsq) hcn (hY0 hgn)) hcJ (hR1 hgJ)
  have hYZ : _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.piInverted (_root_.Desingularization.FunctorialResolution.LaurentCharts.iteratedNormalizedBlowupChart O l Gn cn nn GJ cJ nJ) cπ nπ :=
    (_root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.normalizedLaurentChart_le_iteratedNormalizedBlowupChart O l Gn cn nn GJ cJ nJ).trans (fun _ hx => Algebra.subset_adjoin (Or.inl hx))
  have hτ : ∀ D, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D (l D)⁻¹ ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l ∧ _root_.Desingularization.FunctorialResolution.LaurentCharts.inverseSquareMonomial D (l D) ∈ _root_.Desingularization.FunctorialResolution.LaurentCharts.normalizedLaurentChart O l := fun D =>
    ⟨_root_.Desingularization.FunctorialResolution.LaurentCharts.mem_normalizedLaurentChart_of_mem_adjoin (Algebra.subset_adjoin (Or.inl (Or.inr ⟨D, rfl⟩))),
      _root_.Desingularization.FunctorialResolution.LaurentCharts.mem_normalizedLaurentChart_of_mem_adjoin (Algebra.subset_adjoin (Or.inr ⟨D, rfl⟩))⟩
  intro f hf lam hlam
  exact _root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.exists_unit_mul_decomposition hl hU (fun a => hYZ (_root_.Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.weightTwoMonomialProd_mem hl hτ a)) (Algebra.subset_adjoin (Or.inl hf)) hlam

end

end Desingularization.FunctorialResolution.LaurentCharts.GradedCharts.DividingPowers
