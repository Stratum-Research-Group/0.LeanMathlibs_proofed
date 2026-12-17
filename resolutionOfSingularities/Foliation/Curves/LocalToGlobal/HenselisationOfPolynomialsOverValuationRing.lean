import Foliation.Curves.LocalToGlobal.PolynomialsOverValuationRingNormal

universe u

open Polynomial IsLocalRing

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

namespace StrictHenselianSetting

variable {S : StrictHenselianSetting k Ω E}

theorem liftedValuationRing_le_FTaField (hS : S.IsStandard) : liftedValuationRing hS ≤ (FTaField hS).toSubalgebra := fun _ h => h.1

theorem algebraicIndependent_omega_liftedValuationRing (hS : S.IsStandard) (hReg : RegularSystemOfParametersAlgebraicIndependent.{u}) {M : Fin S.dim → ℝ}
    (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) : AlgebraicIndependent (liftedValuationRing hS) (S.scaledParam M) := by
  let ι : liftedValuationRing hS →+* FTaField hS :=
    { toFun := fun a => ⟨a, a.2.1⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  letI : Algebra (liftedValuationRing hS) (FTaField hS) := ι.toAlgebra
  haveI : IsScalarTower (liftedValuationRing hS) (FTaField hS) E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hinj : Function.Injective (algebraMap (liftedValuationRing hS) (FTaField hS)) := fun a b h =>
    Subtype.ext (congrArg (fun z : FTaField hS => (z : E)) h)
  exact (algebraicIndependent_omega_FTaField hS hReg hM).restrictScalars hinj

theorem isIntegrallyClosed_of_valuationRing (A : Type*) [CommRing A] [IsDomain A] [ValuationRing A] :
    IsIntegrallyClosed A := inferInstance

theorem aeval_omega_mem_valuationRingLiftAdjoinScaledParams (hS : S.IsStandard) {M : Fin S.dim → ℝ} (p : MvPolynomial (Fin S.dim) (liftedValuationRing hS)) :
    MvPolynomial.aeval (S.scaledParam M) p ∈ S.valuationRingLiftAdjoinScaledParams M := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C]; exact Algebra.subset_adjoin (Or.inl a.2)
  | add p q hp hq => rw [_root_.map_add]; exact (S.valuationRingLiftAdjoinScaledParams M).add_mem hp hq
  | mul_X p i hp =>
    rw [_root_.map_mul, MvPolynomial.aeval_X]
    exact (S.valuationRingLiftAdjoinScaledParams M).mul_mem hp (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩))

theorem exists_aeval_omega_eq_of_mem_valuationRingLiftAdjoinScaledParams (hS : S.IsStandard) {M : Fin S.dim → ℝ} {x : E} (hx : x ∈ S.valuationRingLiftAdjoinScaledParams M) :
    ∃ p : MvPolynomial (Fin S.dim) (liftedValuationRing hS), MvPolynomial.aeval (S.scaledParam M) p = x := by
  induction hx using Algebra.adjoin_induction with
  | mem x h =>
    rcases h with h | ⟨i, rfl⟩
    · exact ⟨MvPolynomial.C ⟨x, h⟩, by rw [MvPolynomial.aeval_C]; rfl⟩
    · exact ⟨MvPolynomial.X i, MvPolynomial.aeval_X _ _⟩
  | algebraMap r =>
    exact ⟨MvPolynomial.C (algebraMap k (liftedValuationRing hS) r), by rw [MvPolynomial.aeval_C]; rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨p, rfl⟩ := hx; obtain ⟨q, rfl⟩ := hy; exact ⟨p + q, _root_.map_add _ _ _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨p, rfl⟩ := hx; obtain ⟨q, rfl⟩ := hy; exact ⟨p * q, _root_.map_mul _ _ _⟩

theorem valuationRingLiftAdjoinScaledParams_isIntegrallyClosed (hS : S.IsStandard) (hReg : RegularSystemOfParametersAlgebraicIndependent.{u}) {M : Fin S.dim → ℝ}
    (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) : IsIntegrallyClosed (S.valuationRingLiftAdjoinScaledParams M) := by
  have hVR := valuationRing_liftedValuationRing hS
  have hIC : IsIntegrallyClosed (liftedValuationRing hS) := @isIntegrallyClosed_of_valuationRing (liftedValuationRing hS) _ _ hVR
  have hind : Function.Injective (MvPolynomial.aeval (S.scaledParam M) :
      MvPolynomial (Fin S.dim) (liftedValuationRing hS) →ₐ[liftedValuationRing hS] E) := algebraicIndependent_omega_liftedValuationRing hS hReg hM
  let Φ : MvPolynomial (Fin S.dim) (liftedValuationRing hS) →+* S.valuationRingLiftAdjoinScaledParams M :=
    { toFun := fun p => ⟨MvPolynomial.aeval (S.scaledParam M) p, aeval_omega_mem_valuationRingLiftAdjoinScaledParams hS p⟩
      map_one' := Subtype.ext (by simp only [_root_.map_one, Subalgebra.coe_one])
      map_mul' := fun _ _ => Subtype.ext (by simp only [_root_.map_mul, Subalgebra.coe_mul])
      map_zero' := Subtype.ext (by simp only [_root_.map_zero, ZeroMemClass.coe_zero])
      map_add' := fun _ _ => Subtype.ext (by simp only [_root_.map_add, Subalgebra.coe_add]) }
  have hbij : Function.Bijective Φ := by
    refine ⟨fun p q h => hind (congrArg (fun z : S.valuationRingLiftAdjoinScaledParams M => (z : E)) h), fun y => ?_⟩
    obtain ⟨p, hp⟩ := exists_aeval_omega_eq_of_mem_valuationRingLiftAdjoinScaledParams hS y.2
    exact ⟨p, Subtype.ext hp⟩
  haveI := @mvPolynomial_isIntegrallyClosed (liftedValuationRing hS) _ _ hIC S.dim
  exact IsIntegrallyClosed.of_equiv (RingEquiv.ofBijective Φ hbij)

theorem localizationAtPw_valuationRingLiftAdjoinScaledParams_isIntegrallyClosed (hS : S.IsStandard) (hReg : RegularSystemOfParametersAlgebraicIndependent.{u}) {M : Fin S.dim → ℝ}
    (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) :
    IsIntegrallyClosed (localizationAtPw hS (S.valuationRingLiftAdjoinScaledParams M) (adjoin_le_Oc hS (Ov_union_range_omega_subset_Oc hS hM))) := by
  have hIC := valuationRingLiftAdjoinScaledParams_isIntegrallyClosed hS hReg hM
  have hB0' : S.valuationRingLiftAdjoinScaledParams M ≤ S.valuationRingPreimage := adjoin_le_Oc hS (Ov_union_range_omega_subset_Oc hS hM)
  have hle : notPwSubmonoid hS hB0' ≤ nonZeroDivisors (S.valuationRingLiftAdjoinScaledParams M) := by
    intro b hb
    apply mem_nonZeroDivisors_of_ne_zero
    intro h0
    exact ne_zero_of_not_Pw hS hb (congrArg Subtype.val h0)
  exact @isIntegrallyClosed_of_isLocalization (S.valuationRingLiftAdjoinScaledParams M) (localizationAtPw hS (S.valuationRingLiftAdjoinScaledParams M) hB0') _ _
    (toLocalizationAtPw hS hB0').toAlgebra hIC _ (notPwSubmonoid hS hB0') hle (isLocalization_localizationAtPw hS hB0')

theorem valuationRingScaledHenselization_isHenselizationAt (hS : S.IsStandard) (hReg : RegularSystemOfParametersAlgebraicIndependent.{u}) (hEx : ExistsHenselizationOfNormalLocalDomain.{u})
    {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) :
    IsHenselizationAt (S.valuationRingLiftAdjoinScaledParams M) (S.valuationRingScaledHenselization M) S.positiveValuationSet :=
  isHenselizationAt_henselizationIn_adjoin hS hEx (Ov_union_range_omega_subset_Oc hS hM) (localizationAtPw_valuationRingLiftAdjoinScaledParams_isIntegrallyClosed hS hReg hM)

end StrictHenselianSetting

end Foliation.Curves.LocalToGlobal
