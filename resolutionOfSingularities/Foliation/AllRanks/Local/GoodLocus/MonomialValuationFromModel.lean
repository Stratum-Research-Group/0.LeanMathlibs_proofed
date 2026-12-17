import Foliation.AllRanks.Local.GoodLocus.WeightedOrderValuation
import Foliation.AllRanks.Local.GoodLocus.CoefficientBoundAtStronglyGoodPrimes
import Foliation.AllRanks.Local.GoodLocus.ValuativeCriterionForSG

universe u

namespace Foliation.AllRanks.Local.GoodLocus

open IsLocalRing GoodLocus Statement.CompleteModels

def LogRegularModelPointExists : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [IsAlgClosed k]
    (B : Type u) [CommRing B] [IsDomain B] [Algebra k B] [Algebra.FiniteType k B]
    (L : Type u) [Field L] [Algebra B L] [IsFractionRing B L] [Algebra k L] [IsScalarTower k B L]
    (Q : Ideal B) [Q.IsPrime], ¬ Q.IsMaximal →
    ∀ μ : AddValuation L (WithTop ℤ), IsDivisorial k μ → IsCentredAt μ Q →
    ∀ θ : Derivation k L L, PreservesValuation μ θ →
    ∀ s : L, μ s = ((1 : ℤ) : WithTop ℤ) →
    ∀ (r : ℕ) (v : Fin r → L), (∀ i, μ (v i) = 0) →
    ∀ h : B, h ∉ Q →
    ∃ (A : Subalgebra k L) (_ : A.FG) (_ : ∀ z : L, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ z = a / b)
      (D : Ideal A) (_ : D.IsMaximal) (O : Subalgebra k L) (_ : (O : Set L) = localizationSet k A D)
      (_ : IsRegularLocalRing O) (m : ℕ) (x : Fin (m + 1 + 1) → O),
      Ideal.span (Set.range x) = maximalIdeal O ∧ ringKrullDim O = (m + 1 + 1 : ℕ) ∧ (x 0 : L) = s ∧
      (∀ a ∈ O, θ a ∈ O) ∧ (∃ z ∈ O, θ s = s * z) ∧ (∀ i, v i ∈ O ∧ (v i)⁻¹ ∈ O) ∧
      ∃ p : Ideal B, p.IsMaximal ∧ Q ≤ p ∧ h ∉ p ∧
        ∀ b : B, algebraMap B L b ∈ O ∧ (IsNonunitIn (O : Set L) (algebraMap B L b) ↔ b ∈ p)

theorem centredMonomialValuationExists_of_logRegularModelPointExists (hMR : LogRegularModelPointExists.{u}) : CentredMonomialValuationExists.{u} := by
  intro k _ _ _ B _ _ _ _ L _ _ _ _ _ Q _ hQmax μ hdiv hcen θ hθ s hs r v hv h hh N hN
  obtain ⟨A, hAfg, hAfrac, D, hD, O, hO, hreg, m, x, hspan, hdim, hx0, hθO, hθs, hvO, p, hp, hQp, hhp, hB⟩ :=
    hMR k B L Q hQmax μ hdiv hcen θ hθ s hs r v hv h hh
  obtain ⟨μ', hdiv', hdom, hμ's, hθb⟩ := weightedOrderValuationExists k L A hAfg hAfrac D hD O hO m x hspan hdim N hN
  refine ⟨p, hp, hQp, hhp, μ', hdiv', ?_, by rw [← hx0]; exact hμ's, ?_, hθb θ hθO (by rw [hx0]; exact hθs)⟩
  · intro b
    obtain ⟨hbO, hiff⟩ := hB b
    have := hdom _ hbO
    exact ⟨this.1, this.2.trans hiff⟩
  · intro i
    have hv0 : v i ≠ 0 := by
      intro h0; have := hv i; rw [h0, AddValuation.map_zero] at this; exact WithTop.top_ne_zero this
    have h1 := (hdom _ (hvO i).1).1
    have h2 := (hdom _ (hvO i).2).1
    rw [AddValuation.map_inv] at h2
    have hne : μ' (v i) ≠ ⊤ := by rw [Ne, AddValuation.top_iff]; exact hv0
    obtain ⟨z, hz⟩ := WithTop.ne_top_iff_exists.1 hne
    rw [← hz] at h1 h2 ⊢
    rw [← WithTop.LinearOrderedAddCommGroup.coe_neg] at h2
    have a1 : (0 : ℤ) ≤ z := by exact_mod_cast h1
    have a2 : (0 : ℤ) ≤ -z := by exact_mod_cast h2
    have : z = 0 := by omega
    rw [this]; rfl

end Foliation.AllRanks.Local.GoodLocus

namespace Foliation.AllRanks.Local.GoodLocus

open GoodLocus

theorem preservingDerivationsInValuationSpan_of_isStronglyGood_of_logRegularModelPointExists (h3 : StronglyGoodImpliesValuationSpan.{u}) (h8a : StronglyGoodLocusOpen.{u}) (hMR : LogRegularModelPointExists.{u}) : ValuationSpanOnStronglyGoodLocus.{u} :=
  preservingDerivationsInValuationSpan_of_isStronglyGood_of_closedPoint_isOpen_centredMonomialValuationExists h3 h8a (centredMonomialValuationExists_of_logRegularModelPointExists hMR)

theorem preservingDerivationsInValuationSpan_iff_isStronglyGood_of_logRegularModelPointExists (h3 : StronglyGoodImpliesValuationSpan.{u}) (h4 : ValuationSpanImpliesStronglyGood.{u}) (h8a : StronglyGoodLocusOpen.{u}) (hMR : LogRegularModelPointExists.{u}) :
    ValuationSpanIffStronglyGoodAtClosedPoints.{u} :=
  preservingDerivationsInValuationSpan_iff_isStronglyGood_of_converseAtClosed_of_isOpen h4 h8a (preservingDerivationsInValuationSpan_of_isStronglyGood_of_logRegularModelPointExists h3 h8a hMR)

end Foliation.AllRanks.Local.GoodLocus
