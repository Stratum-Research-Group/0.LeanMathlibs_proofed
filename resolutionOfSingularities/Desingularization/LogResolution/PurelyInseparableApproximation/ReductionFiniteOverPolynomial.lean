import Desingularization.LogResolution.PurelyInseparableApproximation.TateSpanFiniteness
import Desingularization.LogResolution.PurelyInseparableApproximation.IntegralAdjoinAlgebraic
import Desingularization.NoetherNormalization.NoetherNormalizationAdjoin
import Desingularization.NoetherNormalization.SpanOfMulMem
import Desingularization.LogResolution.PurelyInseparableApproximation.IntegralAevalSpan
universe u

namespace Desingularization.LogResolution.DeckTransformations
open Desingularization.LogResolution.DeckTransformations.IntegralAdjoin Desingularization.FiniteGeneration.NoetherNormalization

theorem reductionFiniteOverPolynomial_of_normalizationFinite {p : ℕ} [Fact p.Prime] (hF : LinearDisjointOfFreeOverAlgClosed.{u}) (hN : NormalizationFiniteOfFFinite.{u} p) : ReductionFiniteOverPolynomial.{u} p := by
  intro k₀ κ _ _ _ _ _ m M R x hFF hxR hfin H1 H2
  obtain ⟨w, hwx, hwk, hwκ, hfinw, -⟩ := Desingularization.FiniteGeneration.NoetherNormalization.exists_noetherNormalization_in_adjoin R x hxR hfin H2
  obtain ⟨D, hD⟩ := H1 w hwx hwk
  have hSR : Algebra.adjoin k₀ (Set.range x) ≤ R := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    exact hxR a
  have hwR : ∀ i, w i ∈ R := fun i => hSR (hwx i)
  have hint : ∀ r ∈ R, IsIntegral (Algebra.adjoin k₀ (Set.range w)) r := by
    intro r hr
    refine isIntegral_adjoin_of_isIntegral_of_isAlgebraic hF w hwκ r (IsIntegral.of_finite _ r) ?_
    by_contra htr
    have hind : AlgebraicIndependent k₀ (fun o : Option (Fin m) => o.elim r w) :=
      AlgebraicIndependent.option_iff.2 ⟨hwk, htr⟩
    have hmem : ∀ o : Option (Fin m), o.elim r w ∈ R := by
      rintro (_ | j)
      · exact hr
      · exact hwR j
    apply H2 (fun i => ⟨(finSuccEquiv m i).elim r w, hmem _⟩)
    exact AlgebraicIndependent.of_comp R.val (hind.comp _ (finSuccEquiv m).injective)
  obtain ⟨d, e, -, hrel⟩ := Desingularization.FiniteGeneration.NoetherNormalization.exists_linearIndependent_smul_mem_span (T := Algebra.adjoin k₀ (Set.range w))
    (R : Set (MvPolynomial (Fin m) κ)) D hD
  obtain ⟨δ, hδ0, hkey⟩ := exists_aeval_mul_mem_span_of_isIntegral hN hFF R w hwk (fun i => (e i : MvPolynomial (Fin m) κ))
    (fun i => (e i).2) hrel hint
  have hδm : MvPolynomial.aeval w δ ∈ Algebra.adjoin k₀ (Set.range w) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨δ, rfl⟩
  have hδne : MvPolynomial.aeval w δ ≠ 0 := (map_ne_zero_iff _ hwk).2 hδ0
  obtain ⟨s, b, hb, hspan⟩ := Desingularization.FiniteGeneration.NoetherNormalization.exists_finset_span_of_mul_mem_span R w hwR _ _ hδm hδne hkey
  exact ⟨w, s, b, hwx, hwκ, hfinw, hb, hspan⟩

end Desingularization.LogResolution.DeckTransformations
