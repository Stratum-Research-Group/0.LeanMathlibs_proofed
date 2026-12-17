import Desingularization.FunctorialResolution.JetTubes.JetSetup.FormalPoints
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

def ChartIdealCharacterization (h : MvPolynomial (Fin S.L) k) (φ : MvPolynomial (Fin S.jetData.rank) (S.chartDilatation h) →+*
    Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))) (𝔞 𝔟 : Ideal (MvPolynomial (Fin S.jetData.rank) (S.chartDilatation h))) :
    Prop :=
  ∀ (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] [Algebra k Λ] (ξ : S.ParameterRing →ₐ[k] Λ)
    (hu : IsUnit (ξ (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)))), S.tValue ξ ^ S.innerBound = 0 →
    (S.InFormalFiber (S.uValues ξ) (S.baseMap ξ).toRingHom (S.tValue ξ) ↔
      (𝔞 ≤ RingHom.ker ((IsLocalization.Away.lift _ hu).comp φ) ∧
        Ideal.map ((IsLocalization.Away.lift _ hu).comp φ) 𝔟 = ⊤))

def LocallyInFiber {B : Type u} [CommRing B] [Algebra k B] (χ : S.ParameterRing →ₐ[k] B) : Prop :=
  ∀ (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] [Algebra k Λ] (π : B →ₐ[k] Λ),
    π (χ (MvPolynomial.X none)) ^ S.innerBound = 0 →
    S.InFormalFiber (S.uValues (π.comp χ)) (S.baseMap (π.comp χ)).toRingHom (S.tValue (π.comp χ))

theorem chartIdeal_mem_of_locallyInFiber {h : MvPolynomial (Fin S.L) k}
    {φ : MvPolynomial (Fin S.jetData.rank) (S.chartDilatation h) →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))}
    {𝔞 𝔟 : Ideal (MvPolynomial (Fin S.jetData.rank) (S.chartDilatation h))} (hD : S.ChartIdealCharacterization h φ 𝔞 𝔟)
    {B : Type u} [CommRing B] [Algebra k B] (χ : S.ParameterRing →ₐ[k] B)
    (hχ : IsUnit (χ (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)))) (hFF : S.LocallyInFiber χ)
    {a : MvPolynomial (Fin S.jetData.rank) (S.chartDilatation h)} (ha : a ∈ 𝔞) :
    IsLocalization.Away.lift _ hχ (φ a) ∈ Ideal.span {χ (MvPolynomial.X none) ^ S.innerBound} := by
  classical
  set I : Ideal B := Ideal.span {χ (MvPolynomial.X none) ^ S.innerBound} with hI
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  refine eq_zero_of_localization _ (fun J hJ => ?_)
  have := hJ.isPrime
  let π : B →ₐ[k] Localization.AtPrime J :=
    (IsScalarTower.toAlgHom k (B ⧸ I) (Localization.AtPrime J)).comp (Ideal.Quotient.mkₐ k I)
  have hπx : ∀ y : B, π y = algebraMap (B ⧸ I) (Localization.AtPrime J) (Ideal.Quotient.mk I y) := fun y => rfl
  have hπt : π (χ (MvPolynomial.X none)) ^ S.innerBound = 0 := by
    have h0 : Ideal.Quotient.mk I (χ (MvPolynomial.X none) ^ S.innerBound) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
    rw [← map_pow, hπx, h0, map_zero]
  have hF := hFF (Localization.AtPrime J) π hπt
  have hu : IsUnit ((π.comp χ) (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))) := hχ.map π
  have hmem := ((hD (Localization.AtPrime J) (π.comp χ) hu hπt).mp hF).1 ha
  rw [RingHom.mem_ker, RingHom.comp_apply] at hmem
  have hcomp : (π : B →+* Localization.AtPrime J).comp
      (IsLocalization.Away.lift (S := Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))) _ hχ) =
      IsLocalization.Away.lift (S := Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))) _ hu := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)))
    refine RingHom.ext fun x => ?_
    simp only [RingHom.comp_apply, IsLocalization.Away.lift_eq]
    rfl
  rw [← hπx]
  have := congrArg (fun f => f (φ a)) hcomp
  simp only [RingHom.comp_apply] at this
  rw [← hmem, ← this]
  rfl

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
