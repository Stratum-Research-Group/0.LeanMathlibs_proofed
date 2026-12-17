import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FormalEtaleLifting
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
open NNReal

universe u w

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

structure StrictLogChart (p : ℕ) (n : ℕ) (S : Type w) [CommRing S] where
  xs : Finset (Fin n)
  xs_ne : xs.Nonempty
  τ : MvPolynomial (Fin n) ℤ →+* S
  fpair : IsPBasisPair p (fun i => τ (MvPolynomial.X i))
  noeth : IsNoetherianRing S
  α : Fin n → ℕ
  α_pos : ∀ i ∈ xs, 1 ≤ α i
  α_zero : ∀ i ∉ xs, α i = 0
  g : S
  complete : IsAdicComplete (Ideal.span {(p : S), ∏ i, τ (MvPolynomial.X i) ^ α i}) S

namespace StrictLogChart

variable {p n : ℕ} {S : Type w} [CommRing S]

noncomputable def coord (C : StrictLogChart p n S) (i : Fin n) : S := C.τ (MvPolynomial.X i)

noncomputable def logFactor (C : StrictLogChart p n S) (i : Fin n) : S := if i ∈ C.xs then C.coord i else 1

noncomputable def monomial (C : StrictLogChart p n S) : S := ∏ i, C.coord i ^ C.α i

noncomputable def definingEquation (p : ℕ) {n : ℕ} {S : Type w} [CommRing S] (C : StrictLogChart p n S) : S := (p : S) - C.monomial * C.g

noncomputable def completionIdeal (C : StrictLogChart p n S) : Ideal S := Ideal.span {(p : S), C.monomial}

end StrictLogChart

structure ChartOfAffine {p n : ℕ} {S : Type w} [CommRing S] (C : StrictLogChart p n S) (R : Type u) [CommRing R]
    (πI : Ideal R) where
  ι : R →+* S ⧸ Ideal.span {C.definingEquation p}
  hπ : πI.map ι = Ideal.span {Ideal.Quotient.mk _ C.monomial}
  modπ : ∀ m : ℕ, (∀ s : S, ∃ r : R, ∃ y : S,
      Ideal.Quotient.mk _ s - ι r = Ideal.Quotient.mk _ (C.monomial ^ m * y)) ∧
    ∀ r : R, (∃ y : S, ι r = Ideal.Quotient.mk _ (C.monomial ^ m * y)) → r ∈ πI ^ m

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {n : ℕ} {S : Type w} [CommRing S]

def IsLift (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (C : StrictLogChart p n S) (j : S →+* WittVector p O) (τ₀ : Fin n → O) : Prop :=
  (∀ i ∈ C.xs, ∃ w : WittVector p O, IsUnit w ∧ j (C.coord i) = WittVector.teichmuller p (τ₀ i) * w) ∧
  (∏ i, τ₀ i ^ C.α i) ≠ 0 ∧ V.v (∏ i, τ₀ i ^ C.α i) < 1

def IsNearPoint (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (j : S →+* WittVector p O) (ξ' : WittVector p O)
    (η' : S →+* WittVector p O ⧸ Ideal.span {ξ'}) : Prop :=
  ∃ ϖ : O, V.v ϖ < 1 ∧ ∀ s : S, η' s - Ideal.Quotient.mk _ (j s) ∈
    Ideal.span {Ideal.Quotient.mk (Ideal.span {ξ'}) (WittVector.teichmuller p ϖ)}

def IsNear (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (C : StrictLogChart p n S) (j j' : S →+* WittVector p O) : Prop :=
  IsNearPoint V j (j' (C.definingEquation p)) ((Ideal.Quotient.mk _).comp j')

noncomputable def chartDistance (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (C : StrictLogChart p n S) (j j' : S →+* WittVector p O) : ℝ≥0 :=
  Finset.univ.sup fun i =>
    Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C.definingEquation p)) (j' (C.coord i) - j (C.coord i)) / Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C.definingEquation p)) (j (C.logFactor i))

end

structure DoubleChart (p : ℕ) (Λ K κ Kb : Type u) [CommRing Λ] [Field K] [Algebra Λ K] [CommRing κ] [Field Kb]
    [Algebra κ Kb] where
  n : ℕ
  S : Type u
  instCommRingChartRing : CommRing S
  C : @StrictLogChart p n S instCommRingChartRing
  R : Subalgebra Λ K
  Rb : Subalgebra κ Kb
  πR : R
  πRb : Rb
  XR : Fin n → R
  XRb : Fin n → Rb
  ι : @RingHom R (S ⧸ @Ideal.span S instCommRingChartRing.toSemiring {@StrictLogChart.definingEquation p n S instCommRingChartRing C}) _
    (Ideal.Quotient.commRing _).toNonAssocSemiring
  ιb : @RingHom Rb (S ⧸ @Ideal.span S instCommRingChartRing.toSemiring {(p : S)}) _ (Ideal.Quotient.commRing _).toNonAssocSemiring
  hX : ∀ i ∈ C.xs, ι (XR i) = Ideal.Quotient.mk _ (@StrictLogChart.coord p n S instCommRingChartRing C i)
  hXb : ∀ i ∈ C.xs, ιb (XRb i) = Ideal.Quotient.mk _ (@StrictLogChart.coord p n S instCommRingChartRing C i)
  hπ : ι πR = Ideal.Quotient.mk _ (@StrictLogChart.monomial p n S instCommRingChartRing C)
  hπb : ιb πRb = Ideal.Quotient.mk _ (@StrictLogChart.monomial p n S instCommRingChartRing C)
  modπ : ∀ m : ℕ, (∀ s : S, ∃ x : R, ∃ y : S, Ideal.Quotient.mk _ s - ι x =
      Ideal.Quotient.mk _ ((@StrictLogChart.monomial p n S instCommRingChartRing C) ^ m * y)) ∧
    ∀ x : R, (∃ y : S, ι x = Ideal.Quotient.mk _ ((@StrictLogChart.monomial p n S instCommRingChartRing C) ^ m * y)) → ∃ z : R, x = πR ^ m * z
  modπb : ∀ m : ℕ, (∀ s : S, ∃ x : Rb, ∃ y : S, Ideal.Quotient.mk _ s - ιb x =
      Ideal.Quotient.mk _ ((@StrictLogChart.monomial p n S instCommRingChartRing C) ^ m * y)) ∧
    ∀ x : Rb, (∃ y : S, ιb x = Ideal.Quotient.mk _ ((@StrictLogChart.monomial p n S instCommRingChartRing C) ^ m * y)) → ∃ z : Rb, x = πRb ^ m * z
  e1 : R →+* Rb ⧸ Ideal.span {πRb}
  e1_surj : Function.Surjective e1
  e1_ker : RingHom.ker e1 = Ideal.span {πR}
  same1 : ∀ (x : R) (xb : Rb) (s sb : S), Ideal.Quotient.mk _ s = ι x → Ideal.Quotient.mk _ sb = ιb xb →
    e1 x = Ideal.Quotient.mk _ xb → s - sb ∈ @StrictLogChart.completionIdeal p n S instCommRingChartRing C
  algebraMap_mem_span_uniformizer_of_not_isUnit : ∀ c : Λ, ¬ IsUnit c → algebraMap Λ R c ∈ Ideal.span {πR}

attribute [instance] DoubleChart.instCommRingChartRing

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
