import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.GradedBasis
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SeparableSpan
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarInequality.AbhyankarInequality
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.InitialForms

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem natTranscendenceDegree_eq [Algebra.EssFiniteType k K] : ∃ N : ℕ, Algebra.trdeg k K = N :=
  Cardinal.lt_aleph0.1 (trdeg_lt_aleph0 k K)

theorem card_le_transcendenceDegree {N : ℕ} (hN : Algebra.trdeg k K = N) {ι : Type} [Fintype ι] {z : ι → K}
    (hz : AlgebraicIndependent k z) : Fintype.card ι ≤ N := by
  have h := hz.lift_cardinalMk_le_trdeg
  rw [hN] at h
  simp at h
  exact_mod_cast h

end
end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.InitialForms

namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.InitialForms Desingularization.SemistableReduction.RegularModels.AdditiveCurves.ImmediateOrthogonality

theorem abhyankar_inequality {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p] :
    GradedExistence k p := by
  intro K _ _ v hV
  obtain ⟨hfin, -, -⟩ := hV
  have := hfin
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  obtain ⟨N, hN⟩ := natTranscendenceDegree_eq (k := k) (K := K)
  have hv' : ∀ c : k, v (algebraMap k K c) = (v.comap (algebraMap k K)) c := fun _ => rfl
  have hvb : ∀ (m : ℕ) (x : Fin m → K), IsValueIndependent k v x → m ≤ N := fun m x hx => by
    have := Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarInequality.card_le hv' hN hx (Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarInequality.isResidueAlgIndependent_zero hv' Fin.elim0)
    omega
  have hrb : ∀ (m : ℕ) (W : Fin m → K), IsResidueAlgIndependent k v W → m ≤ N := fun m W hW => by
    have := Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarInequality.card_le hv' hN (Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarInequality.isValueIndependent_zero Fin.elim0) hW
    omega
  obtain ⟨a, x, hx, hxa⟩ := exists_orthogonal_extension (p := p) (v := v) N hvb
  obtain ⟨b, W, hW1, hWO, hWa⟩ := valuation_sum_eq_min (p := p) (k := k) N hrb
  have hO := isOrthogonal_append hx hW1 hWO
  have hA := approximation_append hx hxa hWa
  have hB : ∀ (m : ℕ) (z : Fin m → K),
      Orthogonal (initialWeight K) (powerMap p ⊤) (fun I : Fin m → Fin p => monomial z I) → m ≤ N := fun m z hz => by
    have := card_le_transcendenceDegree hN (algebraicIndependent_of_isOrthogonal (k := k) (ne_zero_of_isOrthogonal hz) hz)
    simpa using this
  obtain ⟨n, τ, hsn, hτ, hτO, hτs⟩ :=
    exists_max_valuation (p := p) N hB N (a + b) (Fin.append x W) (by omega) hO.of_trivial
  refine ⟨n, a + b, τ, ?_, basis_of_graded hsn (Fin.append x W) τ hτ hO hA, ?_⟩
  · refine PowerSeriesBounds.separable_of_span (p := p) n τ ?_ fun g => ?_
    · have := (algebraicIndependent_of_isOrthogonal (k := k) (ne_zero_of_isOrthogonal hτO) hτO).lift_cardinalMk_le_trdeg
      simpa using this
    · obtain ⟨c, hc, hg⟩ := hτs g
      choose f _ hf using fun I => mem_powers.1 (hc I)
      exact ⟨f, by rw [hg]; exact Finset.sum_congr rfl fun I _ => by rw [hf, mul_comm]⟩
  · have h1 : a ≤ rationalRank k v :=
      le_csSup ⟨N, fun m ⟨y, hy⟩ => hvb m y hy⟩ ⟨x, linearIndependent_valuations_of_monomialValuation hx⟩
    have h2 : b ≤ residueTranscendenceDegree k v :=
      le_csSup ⟨N, fun m ⟨y, hy⟩ => hrb m y hy⟩ ⟨W, algebraicIndependent_residue_of_isOrthogonal (p := p) v hW1 hWO⟩
    omega

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves
