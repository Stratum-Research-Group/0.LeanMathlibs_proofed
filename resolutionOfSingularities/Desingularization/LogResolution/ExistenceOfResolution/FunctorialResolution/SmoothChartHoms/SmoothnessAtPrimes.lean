import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.DualNumbers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.IntegersModPrime
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.TangentVectors
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.SmoothnessAtPrimes
universe u

section

variable {p : ℕ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.formallySmooth_at_of_quotient {S₁ S'' : Type u} [CommRing S₁] [CommRing S''] {n n'' : ℕ} (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S₁) (C'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n'' S'')
    (Φ : S₁ →+* S'') (E : S'') (φq : (S₁ ⧸ Ideal.span {C.equation p}) →+* (S'' ⧸ Ideal.span {E}))
    (hφq : ∀ s, φq (Ideal.Quotient.mk _ s) = Ideal.Quotient.mk _ (Φ s)) (hsm : φq.FormallySmooth)
    (Q : Ideal S'') (hEQ : E ∈ Q) (j : Fin n) (hj : 2 ≤ C.α j) (hjQ : Φ (C.coord j) ∈ Q)
    [Algebra (S₁ ⧸ Ideal.span {((p : ℕ) : S₁)}) (S'' ⧸ Ideal.span {((p : ℕ) : S'')})]
    (hA : ∀ s, algebraMap (S₁ ⧸ Ideal.span {((p : ℕ) : S₁)}) (S'' ⧸ Ideal.span {((p : ℕ) : S'')})
      (Ideal.Quotient.mk _ s) = Ideal.Quotient.mk _ (Φ s))
    (Qb : Ideal (S'' ⧸ Ideal.span {((p : ℕ) : S'')})) [Qb.IsPrime]
    (hQb : ∀ s, Ideal.Quotient.mk _ s ∈ Qb ↔ s ∈ Q) :
    Algebra.IsSmoothAt (S₁ ⧸ Ideal.span {((p : ℕ) : S₁)}) Qb := by
  letI : Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.IntModPrime p) (S₁ ⧸ Ideal.span {((p : ℕ) : S₁)}) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.algebraIntModPrime p _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.natCast_eq_zero_quotient p S₁)
  letI : Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.IntModPrime p) (S'' ⧸ Ideal.span {((p : ℕ) : S'')}) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.algebraIntModPrime p _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.natCast_eq_zero_quotient p S'')
  haveI : IsScalarTower (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.IntModPrime p) (S₁ ⧸ Ideal.span {((p : ℕ) : S₁)}) (Localization.AtPrime Qb) :=
    IsScalarTower.of_algebraMap_eq' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.ringHom_intModPrime_ext p _ _)
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.formallySmooth_int C''
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.essFiniteType_int C
  haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.essFiniteType_int C''
  haveI : Algebra.FormallySmooth (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.IntModPrime p) (S'' ⧸ Ideal.span {((p : ℕ) : S'')}) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.formallySmooth_quotient_prime p S''
  haveI : Algebra.EssFiniteType (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.IntModPrime p) (S₁ ⧸ Ideal.span {((p : ℕ) : S₁)}) :=
    Algebra.EssFiniteType.of_comp ℤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.IntModPrime p) _
  haveI : Algebra.EssFiniteType (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.IntModPrime p) (Localization.AtPrime Qb) :=
    Algebra.EssFiniteType.of_comp ℤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.IntModPrime p) _
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.formallySmooth_of_tangentVectorsExtend (k := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.IntModPrime p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.tangentVectorsExtend_of_formallySmooth_quotient C Φ E φq hφq hsm Q hEQ j hj hjQ hA Qb hQb)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SmoothChartHoms.SmoothnessAtPrimes
