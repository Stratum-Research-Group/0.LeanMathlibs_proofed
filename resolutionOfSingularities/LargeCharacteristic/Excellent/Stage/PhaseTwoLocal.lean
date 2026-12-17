import LargeCharacteristic.Stage.PhaseTwoLocal

noncomputable section

open IsLocalRing

namespace LargeCharacteristic.Excellent

namespace PhaseTwoLocal

open LargeCharacteristic.PhaseTwoLocal

variable {R : Type*} [CommRing R] {r : ℕ}

open Classical in

theorem isRegularLocalRing_quotient_plusT {k : Type*} [Field k] [Algebra k R]
    {st : AffineStage R r} (D : st.StageFiltration) (M j : ℕ) (hM : 1 ≤ M)
    (qp : Ideal D.plus) [qp.IsPrime] (hqp : IsHomogeneousIdealOf qp) (hT : D.plusT ∈ qp)
    (hreg : IsRegularLocalRing (Localization.AtPrime (qp.comap D.includeBase)))
    {e : ℕ} (t : Fin e → st.algebra) (d : Fin e → Fin r → ℤ) (a : Fin e → ℕ)
    (ht : ∀ i, (t i : Laurent R r).IsHomogeneousOfDegree (d i) ∧ t i ∈ qp.comap D.includeBase)
    (hspan : Ideal.span (Set.range fun i =>
        algebraMap st.algebra (Localization.AtPrime (qp.comap D.includeBase)) (t i)) =
      maximalIdeal (Localization.AtPrime (qp.comap D.includeBase)))
    (hdim : ringKrullDim (Localization.AtPrime (qp.comap D.includeBase)) = ((e : ℕ∞) : WithBot ℕ∞))
    (hFF : ∀ i : ℤ, (D.FF i).map (algebraMap st.algebra (Localization.AtPrime (qp.comap D.includeBase))) =
      Ideal.span {y | ∃ b : Fin e →₀ ℕ, i ≤ ∑ k, (b k : ℤ) * (a k : ℤ) ∧
        ∏ k, algebraMap st.algebra (Localization.AtPrime (qp.comap D.includeBase)) (t k) ^ b k = y})
    (ι : ∀ j', st.tauElem j' ∈ qp.comap D.includeBase → Fin e)
    (hι : ∀ j' (hj' : st.tauElem j' ∈ qp.comap D.includeBase),
      t (ι j' hj') = st.tauElem j' ∧ a (ι j' hj') = D.eps j')
    (hιinj : ∀ j₁ j₂ (h₁ : st.tauElem j₁ ∈ qp.comap D.includeBase)
      (h₂ : st.tauElem j₂ ∈ qp.comap D.includeBase), ι j₁ h₁ = ι j₂ h₂ → j₁ = j₂) :
    IsRegularLocalRing (Localization.AtPrime qp ⧸
        Ideal.span {algebraMap D.plus (Localization.AtPrime qp) D.plusT}) ∧
      ∀ α : Fin r → Localization.AtPrime qp ⧸
          Ideal.span {algebraMap D.plus (Localization.AtPrime qp) D.plusT},
        (∑ j' ∈ Finset.univ.filter
            (fun j' => D.toPlus M j hM ((D.next M j hM).tauElem (Fin.castSucc j')) ∈ qp),
          α j' * Ideal.Quotient.mk _ (algebraMap D.plus (Localization.AtPrime qp)
            (D.toPlus M j hM ((D.next M j hM).tauElem (Fin.castSucc j'))))) ∈
          ((maximalIdeal (Localization.AtPrime qp)).map
            (Ideal.Quotient.mk (Ideal.span {algebraMap D.plus (Localization.AtPrime qp) D.plusT}))) ^ 2 →
        ∀ j', D.toPlus M j hM ((D.next M j hM).tauElem (Fin.castSucc j')) ∈ qp →
          α j' ∈ (maximalIdeal (Localization.AtPrime qp)).map
            (Ideal.Quotient.mk (Ideal.span {algebraMap D.plus (Localization.AtPrime qp) D.plusT})) :=
  D.plusTLocal_main (k := k) M j hM qp hT hreg t a hspan hdim hFF ι hι hιinj
    (fun _ _ _ _ _ t ht hdim a =>
      laurentAdjoinQuotient_equiv t a ht hdim (laurentAdjoin t a) rfl)
    (fun A i1 i2 i3 _ t ht hdim _ Q i4 hQ =>
      @LargeCharacteristic.PhaseTwoLocal.isRegularLocalRing_localization_mvPolynomial A i1 i2 i3 _ t ht hdim _ Q i4 hQ)

end PhaseTwoLocal

end LargeCharacteristic.Excellent

end
