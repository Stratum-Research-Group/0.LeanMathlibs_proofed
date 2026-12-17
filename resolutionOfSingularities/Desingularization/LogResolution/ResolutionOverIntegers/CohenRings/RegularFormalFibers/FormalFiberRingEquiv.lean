import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularFormalFibers.FiberLocalizationQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularFormalFibers.FrobeniusFiniteEssFiniteType
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusFiniteRings.FrobeniusFiniteQuasiExcellence
open IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers
namespace FormalFiber

def FormalFiberGeometricallyRegularIffOfRingEquiv : Prop :=
  ∀ (A₁ A₂ : Type u) [CommRing A₁] [IsLocalRing A₁] [IsNoetherianRing A₁] [CommRing A₂] [IsLocalRing A₂]
    (e : A₁ ≃+* A₂) (Q : Ideal A₂) [Q.IsPrime],
    IsGeometricallyRegularFiber A₂ (CohenStructureAndGRings.LocalCompletion A₂) Q ↔ IsGeometricallyRegularFiber A₁ (CohenStructureAndGRings.LocalCompletion A₁) (Q.comap (e : A₁ →+* A₂))

theorem isGeometricallyRegularFiber_localCompletion_of_map_le (hK : FrobeniusFiniteFiniteType.IsQuasiExcellentOfFrobeniusFinite.{u}) (hQ : FormalFiberGeometricallyRegularQuotientIff.{u}) (hI : FormalFiberGeometricallyRegularIffOfRingEquiv.{u}) (p : ℕ) [Fact p.Prime] (O : Type u)
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharP (ResidueField O) p]
    (hF : IsFrobeniusFinite p (ResidueField O)) (B : Type u) [CommRing B] [Algebra O B] [Algebra.FiniteType O B]
    (J : Ideal B) (hJ : (maximalIdeal O).map (algebraMap O B) = J) (P₀ : Ideal (B ⧸ J)) [P₀.IsPrime]
    (Q : Ideal (Localization.AtPrime (P₀.comap (Ideal.Quotient.mk J)))) [Q.IsPrime]
    (hJQ : J ≤ Q.comap (algebraMap B _)) :
    IsGeometricallyRegularFiber _ (CohenStructureAndGRings.LocalCompletion (Localization.AtPrime (P₀.comap (Ideal.Quotient.mk J)))) Q := by
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing O B
  have : IsNoetherianRing (Localization.AtPrime (P₀.comap (Ideal.Quotient.mk J))) :=
    IsLocalization.isNoetherianRing (P₀.comap (Ideal.Quotient.mk J)).primeCompl _ inferInstance
  have : IsNoetherianRing (Localization.AtPrime P₀) :=
    IsLocalization.isNoetherianRing P₀.primeCompl _ inferInstance
  set I := (RingHom.ker (Ideal.Quotient.mk J)).map
    (algebraMap B (Localization.AtPrime (P₀.comap (Ideal.Quotient.mk J)))) with hIdef
  have hIQ : I ≤ Q := Ideal.map_le_iff_le_comap.mpr (by rw [Ideal.mk_ker]; exact hJQ)
  have : Nontrivial (_ ⧸ I) :=
    Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (Ideal.IsPrime.ne_top inferInstance) hIQ)
  have : IsLocalRing (_ ⧸ I) := .of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  let e₀ : _ ⧸ I ≃+* Localization.AtPrime P₀ := localizationQuotientKerEquiv (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective P₀
  set Qb := Q.map (Ideal.Quotient.mk I) with hQb
  have : Qb.IsPrime := Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
  have hQQ : Qb.comap (Ideal.Quotient.mk I) = Q := by
    rw [hQb, Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker, sup_eq_left.mpr hIQ]
  refine isGeometricallyRegularFiber_of_eq hQQ ((hQ _ I Qb).mp ?_)
  rw [hI (Localization.AtPrime P₀) (_ ⧸ I) e₀.symm Qb]
  have hker : ∀ a ∈ maximalIdeal O, algebraMap O (B ⧸ J) a = 0 := by
    intro a ha
    show Ideal.Quotient.mk J (algebraMap O B a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, ← hJ]
    exact Ideal.mem_map_of_mem _ ha
  let φ : ResidueField O →+* B ⧸ J := Ideal.Quotient.lift (maximalIdeal O) (algebraMap O (B ⧸ J)) hker
  let _ : Algebra (ResidueField O) (B ⧸ J) := φ.toAlgebra
  have : IsScalarTower O (ResidueField O) (B ⧸ J) := IsScalarTower.of_algebraMap_eq (fun a => by
    show algebraMap O (B ⧸ J) a = φ (Ideal.Quotient.mk _ a)
    exact (Ideal.Quotient.lift_mk _ _ _).symm)
  have : Algebra.FiniteType O (B ⧸ J) := Algebra.FiniteType.trans (S := B) inferInstance inferInstance
  have : Algebra.FiniteType (ResidueField O) (B ⧸ J) := Algebra.FiniteType.of_restrictScalars_finiteType O _ _
  have : Algebra.EssFiniteType (ResidueField O) (B ⧸ J) := Algebra.EssFiniteType.of_finiteType _ _
  have : Nontrivial (B ⧸ J) := ⟨⟨0, 1, fun h => Ideal.IsPrime.ne_top (inferInstance : P₀.IsPrime)
    ((Ideal.eq_top_iff_one _).mpr (h ▸ P₀.zero_mem))⟩⟩
  have : CharP (B ⧸ J) p := charP_of_injective_algebraMap (algebraMap (ResidueField O) (B ⧸ J)).injective p
  have hfr : (frobenius (B ⧸ J) p).Finite := RegularLocusOpen.frobenius_finite_of_essFiniteType (p := p) (ResidueField O) (B ⧸ J) hF
  have hqe := hK p (B ⧸ J) hfr
  exact (hqe.2.1 P₀).2 (Qb.comap (e₀.symm : Localization.AtPrime P₀ →+* _ ⧸ I))

theorem isGeometricallyRegularFiber_localCompletion_of_comap_eq_bot (hQ : FormalFiberGeometricallyRegularQuotientIff.{u}) (hI : FormalFiberGeometricallyRegularIffOfRingEquiv.{u}) (hG : GeometricallyRegularOfRegularFiberCharZero.{u}) (hJ : FormalFiberRegularOfCharZeroPolynomialDVR.{u}) (p : ℕ)
    [Fact p.Prime] (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    [CharP (ResidueField O) p] (B : Type u) [CommRing B] [Algebra O B] [Algebra.FiniteType O B]
    (P : Ideal B) [P.IsPrime] (Q : Ideal (Localization.AtPrime P)) [Q.IsPrime]
    (h0 : Q.comap ((algebraMap B _).comp (algebraMap O B)) = ⊥) :
    IsGeometricallyRegularFiber _ (CohenStructureAndGRings.LocalCompletion (Localization.AtPrime P)) Q := by
  obtain ⟨n, φ, hφ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp (inferInstance : Algebra.FiniteType O B)
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing O B
  have : IsNoetherianRing (Localization.AtPrime P) := IsLocalization.isNoetherianRing P.primeCompl _ inferInstance
  have : IsNoetherianRing (Localization.AtPrime (P.comap φ.toRingHom)) :=
    IsLocalization.isNoetherianRing (P.comap φ.toRingHom).primeCompl _ inferInstance
  have : Nontrivial (_ ⧸ ((RingHom.ker φ.toRingHom).map (algebraMap (MvPolynomial (Fin n) O) (Localization.AtPrime (P.comap φ.toRingHom))))) := (localizationQuotientKerEquiv φ.toRingHom hφ P).toEquiv.nontrivial
  have : IsLocalRing (_ ⧸ ((RingHom.ker φ.toRingHom).map (algebraMap (MvPolynomial (Fin n) O) (Localization.AtPrime (P.comap φ.toRingHom))))) := .of_surjective' (Ideal.Quotient.mk ((RingHom.ker φ.toRingHom).map (algebraMap (MvPolynomial (Fin n) O) (Localization.AtPrime (P.comap φ.toRingHom))))) Ideal.Quotient.mk_surjective
  rw [hI (_ ⧸ ((RingHom.ker φ.toRingHom).map (algebraMap (MvPolynomial (Fin n) O) (Localization.AtPrime (P.comap φ.toRingHom))))) (Localization.AtPrime P) (localizationQuotientKerEquiv φ.toRingHom hφ P) Q]
  rw [hQ _ ((RingHom.ker φ.toRingHom).map (algebraMap (MvPolynomial (Fin n) O) (Localization.AtPrime (P.comap φ.toRingHom)))) (Q.comap ((localizationQuotientKerEquiv φ.toRingHom hφ P) : _ →+* Localization.AtPrime P))]
  set Qt := (Q.comap ((localizationQuotientKerEquiv φ.toRingHom hφ P) : _ →+* Localization.AtPrime P)).comap (Ideal.Quotient.mk ((RingHom.ker φ.toRingHom).map (algebraMap (MvPolynomial (Fin n) O) (Localization.AtPrime (P.comap φ.toRingHom))))) with hQt
  have hc : CharZero Qt.ResidueField := by
    refine charZero_residueField_of_comap_eq_bot ((algebraMap (MvPolynomial (Fin n) O) _).comp MvPolynomial.C) Qt ?_
    rw [eq_bot_iff]
    intro x hx
    have h1 : algebraMap B (Localization.AtPrime P) (φ.toRingHom (MvPolynomial.C x)) ∈ Q := by
      have hx' : (localizationQuotientKerEquiv φ.toRingHom hφ P) (Ideal.Quotient.mk ((RingHom.ker φ.toRingHom).map (algebraMap (MvPolynomial (Fin n) O) (Localization.AtPrime (P.comap φ.toRingHom)))) (algebraMap (MvPolynomial (Fin n) O) _ (MvPolynomial.C x))) ∈ Q := by
        simpa only [hQt, Ideal.mem_comap, RingHom.comp_apply, RingEquiv.coe_toRingHom] using hx
      have he : (localizationQuotientKerEquiv φ.toRingHom hφ P) (Ideal.Quotient.mk ((RingHom.ker φ.toRingHom).map (algebraMap (MvPolynomial (Fin n) O) (Localization.AtPrime (P.comap φ.toRingHom)))) (algebraMap (MvPolynomial (Fin n) O) _ (MvPolynomial.C x))) =
          algebraMap B (Localization.AtPrime P) (φ.toRingHom (MvPolynomial.C x)) :=
        localizationQuotientKerEquiv_mk φ.toRingHom hφ P _
      rw [he] at hx'; exact hx'
    have h2 : φ.toRingHom (MvPolynomial.C x) = algebraMap O B x := φ.commutes x
    rw [h2] at h1
    have h3 : x ∈ Q.comap ((algebraMap B _).comp (algebraMap O B)) := h1
    rw [h0] at h3
    exact h3
  have : IsNoetherianRing (CohenStructureAndGRings.LocalCompletion (Localization.AtPrime (P.comap φ.toRingHom))) :=
    CohenStructureAndGRings.RegularityUnderCompletion.isNoetherianRing_adicCompletion_maximalIdeal _
  exact hG _ _ Qt hc (hJ p O n (P.comap φ.toRingHom) Qt hc)

theorem quasiExcellentOfFiniteTypeCompleteDVR_of_formalFiberRingEquiv (hK : FrobeniusFiniteFiniteType.IsQuasiExcellentOfFrobeniusFinite.{u}) (hQ : FormalFiberGeometricallyRegularQuotientIff.{u}) (hI : FormalFiberGeometricallyRegularIffOfRingEquiv.{u}) (hG : GeometricallyRegularOfRegularFiberCharZero.{u})
    (hJ : FormalFiberRegularOfCharZeroPolynomialDVR.{u}) (hJ2 : OpenRegularLocusOfFiniteTypeOverCompleteDVR.{u}) : QuasiExcellentOfFiniteTypeCompleteDVR.{u} := by
  intro p _ O _ _ _ _ _ hc hF B _ _ _
  have hB : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing O B
  refine ⟨hB, ?_, ?_⟩
  · intro P _
    have : IsNoetherianRing (Localization.AtPrime P) := IsLocalization.isNoetherianRing P.primeCompl _ inferInstance
    refine ⟨inferInstance, ?_⟩
    intro Q _
    rcases eq_bot_or_maximalIdeal_le (Q.comap ((algebraMap B (Localization.AtPrime P)).comp (algebraMap O B))) with h | h
    · exact isGeometricallyRegularFiber_localCompletion_of_comap_eq_bot hQ hI hG hJ p O B P Q h
    · have hJP : (maximalIdeal O).map (algebraMap O B) ≤ P := by
        rw [Ideal.map_le_iff_le_comap]
        intro x hx
        have h1 : algebraMap B (Localization.AtPrime P) (algebraMap O B x) ∈ Q := h hx
        have h2 := IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top inferInstance) h1
        rw [← Localization.AtPrime.under_maximalIdeal (I := P)]
        exact h2
      obtain ⟨P₀, hP₀, rfl⟩ : ∃ P₀ : Ideal (B ⧸ (maximalIdeal O).map (algebraMap O B)), P₀.IsPrime ∧
          P₀.comap (Ideal.Quotient.mk _) = P :=
        ⟨P.map (Ideal.Quotient.mk _),
          Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker]),
          by rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker, sup_eq_left.mpr hJP]⟩
      exact isGeometricallyRegularFiber_localCompletion_of_map_le hK hQ hI p O hF B _ rfl P₀ Q
        (Ideal.map_le_iff_le_comap.mpr (by rw [Ideal.comap_comap]; exact h))
  · intro C _ _ _
    let _ : Algebra O C := ((algebraMap B C).comp (algebraMap O B)).toAlgebra
    have : IsScalarTower O B C := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have : Algebra.FiniteType O C := Algebra.FiniteType.trans (S := B) inferInstance inferInstance
    exact hJ2 p O hc hF C

end FormalFiber
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers
