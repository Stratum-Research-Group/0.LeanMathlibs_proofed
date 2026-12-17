import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.PrimeBoundaryComponents
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.PrimeSpanCharZero
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension 
universe u

namespace PrincipalPrimeOfFibration

theorem isPrime_span_singleton_of_quotientEquiv {A B : Type*} [CommRing A] [CommRing B] {a x : A} {b y : B}
    (e : A ⧸ Ideal.span {a} ≃+* B ⧸ Ideal.span {b})
    (hxy : e (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ y)
    (ha : a ∈ Ideal.span {x}) (hb : b ∈ Ideal.span {y}) (hx : (Ideal.span {x} : Ideal A).IsPrime) :
    (Ideal.span {y} : Ideal B).IsPrime := by
  have hIa : Ideal.span {a} ≤ Ideal.span {x} := (Ideal.span_singleton_le_iff_mem _).2 ha
  have hIb : Ideal.span {b} ≤ Ideal.span {y} := (Ideal.span_singleton_le_iff_mem _).2 hb
  have hmap : (Ideal.span {y}).map (Ideal.Quotient.mk (Ideal.span {b})) =
      ((Ideal.span {x}).map (Ideal.Quotient.mk (Ideal.span {a}))).map (e : _ →+* _) := by
    simp only [Ideal.map_span, Set.image_singleton]
    rw [RingEquiv.coe_toRingHom, hxy]
  let e1 := DoubleQuot.quotQuotEquivQuotOfLE hIa
  let e2 := Ideal.quotientEquiv _ _ e hmap
  let e3 := DoubleQuot.quotQuotEquivQuotOfLE hIb
  haveI : IsDomain (A ⧸ Ideal.span {x}) := (Ideal.Quotient.isDomain_iff_prime _).2 hx
  let E : B ⧸ Ideal.span {y} ≃+* A ⧸ Ideal.span {x} := e3.symm.trans (e2.symm.trans e1)
  haveI : IsDomain (B ⧸ Ideal.span {y}) := E.toMulEquiv.isDomain
  exact (Ideal.Quotient.isDomain_iff_prime _).1 inferInstance

theorem prod_pow_mem_span_singleton {A : Type*} [CommRing A] {r : ℕ} (Y : Fin r → A) (α : Fin r → ℕ) (hα : ∀ i, 1 ≤ α i)
    (i : Fin r) : ∏ k, Y k ^ α k ∈ Ideal.span {Y i} := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  refine Ideal.mul_mem_right _ _ ?_
  rw [← Nat.sub_add_cancel (hα i), pow_succ]
  exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)

end PrincipalPrimeOfFibration

variable {p : ℕ} [Fact p.Prime]

theorem boundaryComponentsPrime_of_frobeniusLiftBase (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ] [IsLocalRing Λ] {κ : Type u} [Field κ]
    [CharP κ p] {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ) : BoundaryComponentsPrime Λ hB := by
  intro K K₁ K₂ K₃ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ jj r F F₁ A₁ F₂ AA₀ α X F₃ AA Xa Kb _ _ _ Fb AAb Xb eκ
    hTow hXa _ _ _ _ _ _ _ _ heX _ _ _ i
  obtain ⟨-, -, ⟨-, hX2, -, -, -, -, hα, -, hXp, -⟩, ⟨-, hX3, honto, hloc, -⟩⟩ := hTow
  rw [hX2, hX3] at honto hloc
  have h1 : (Ideal.span {Xa i} : Ideal AA).IsPrime :=
    Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PrimesInMixedLaurentExtension.isPrime_span_algebraMap_of_isSurjectiveOnLocalRings F₂.G F₃.G (X i) (Xa i) honto hloc (hXp i) (hXa i)
  exact ⟨h1, PrincipalPrimeOfFibration.isPrime_span_singleton_of_quotientEquiv eκ (heX i) (PrincipalPrimeOfFibration.prod_pow_mem_span_singleton Xa α hα i)
    (PrincipalPrimeOfFibration.prod_pow_mem_span_singleton Xb α hα i) h1⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
