import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.GradedPBasisOfOrthogonal
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.SeparatingBasisOfSpan
import Desingularization.SemistableReduction.AbhyankarInequality.AbhyankarIndependence
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.GradedExtensions

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem exists_trdeg_eq_nat [Algebra.EssFiniteType k K] : ∃ N : ℕ, Algebra.trdeg k K = N :=
  Cardinal.lt_aleph0.1 (trdeg_lt_aleph0 k K)

theorem card_le_trdeg_of_algebraicIndependent {N : ℕ} (hN : Algebra.trdeg k K = N) {ι : Type} [Fintype ι] {z : ι → K}
    (hz : AlgebraicIndependent k z) : Fintype.card ι ≤ N := by
  have h := hz.lift_cardinalMk_le_trdeg
  rw [hN] at h
  simp at h
  exact_mod_cast h

end
end Desingularization.SemistableReduction.AlgClosedValuedFields.GradedExtensions

namespace Desingularization.SemistableReduction.AlgClosedValuedFields
open Desingularization.SemistableReduction.AlgClosedValuedFields.GradedExtensions Desingularization.SemistableReduction.AlgClosedValuedFields.ImmediateExtensions

theorem exists_residuallyIndependent_family {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p] :
    ExistsGradedPBasis k p := by
  intro K _ _ v hV
  obtain ⟨hfin, hk, -⟩ := hV
  have := hfin
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  obtain ⟨N, hN⟩ := exists_trdeg_eq_nat (k := k) (K := K)
  have hvb : ∀ (m : ℕ) (x : Fin m → K), Desingularization.MultiplicativelyIndependentValues v x → m ≤ N := fun m x hx => by
    have := card_le_trdeg_of_algebraicIndependent hN (ImmediateExtensions.AbhyankarIndependence.algebraicIndependent_sumElim hx (ImmediateExtensions.AbhyankarIndependence.algebraicIndependentResidues_zero hk Fin.elim0))
    simpa using this
  have hrb : ∀ (m : ℕ) (W : Fin m → K), Desingularization.AlgebraicIndependentResidues k v W → m ≤ N := fun m W hW => by
    have := card_le_trdeg_of_algebraicIndependent hN (ImmediateExtensions.AbhyankarIndependence.algebraicIndependent_sumElim (ImmediateExtensions.AbhyankarIndependence.multiplicativelyIndependentValues_zero Fin.elim0) hW)
    simpa using this
  obtain ⟨a, x, hx, hxa⟩ := exists_isValueIndependent_forall_isMonomialValue (p := p) (v := v) N hvb
  obtain ⟨b, W, hW1, hWO, hWa⟩ := exists_isOrthogonal_approx_integral (p := p) (k := k) hk N hrb
  have hO := isOrthogonal_append hx hW1 hWO
  have hA := exists_approx_basisMonomial_append hx hxa hWa
  have hB : ∀ (m : ℕ) (z : Fin m → K),
      IsOrthogonal (trivialValuation K) (frobeniusImage p ⊤) (fun I : Fin m → Fin p => basisMonomial z I) → m ≤ N := fun m z hz => by
    have := card_le_trdeg_of_algebraicIndependent hN (algebraicIndependent_of_orthogonal_monomials (k := k) (ne_zero_of_isOrthogonal_basisMonomial hz) hz)
    simpa using this
  obtain ⟨n, τ, hsn, hτ, hτO, hτs⟩ :=
    exists_extension_isOrthogonal_forall_isPowCombination (p := p) N hB N (a + b) (Fin.append x W) (by omega) hO.trivialValuation
  refine ⟨n, a + b, τ, ?_, isGradedPBasis_of_isOrthogonal_of_approx hsn (Fin.append x W) τ hτ hO hA, ?_⟩
  · refine AlmostOrthogonalPBasis.isSeparatingTranscendenceBasis_of_span (p := p) n τ ?_ fun g => ?_
    · have := (algebraicIndependent_of_orthogonal_monomials (k := k) (ne_zero_of_isOrthogonal_basisMonomial hτO) hτO).lift_cardinalMk_le_trdeg
      simpa using this
    · obtain ⟨c, hc, hg⟩ := hτs g
      choose f _ hf using fun I => mem_frobeniusImage_iff.1 (hc I)
      exact ⟨f, by rw [hg]; exact Finset.sum_congr rfl fun I _ => by rw [hf, mul_comm]⟩
  · have h1 : a ≤ Desingularization.rationalRank v :=
      le_csSup ⟨N, fun m ⟨y, hy⟩ => hvb m y hy⟩ ⟨x, valIndep_of_isValueIndependent hx⟩
    have h2 : b ≤ Desingularization.residueTrdeg k v :=
      le_csSup ⟨N, fun m ⟨y, hy⟩ => hrb m y hy⟩ ⟨W, residuallyIndependent_of_orthogonal (p := p) v hk hW1 hWO⟩
    omega

end Desingularization.SemistableReduction.AlgClosedValuedFields
