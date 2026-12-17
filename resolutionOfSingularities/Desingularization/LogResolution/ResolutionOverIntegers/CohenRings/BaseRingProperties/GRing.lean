import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.BaseRingProperties.RegularFiberOfCompletion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularFormalFibers.FrobeniusPushforward.FrobeniusFiniteQuasiExcellent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.PBasisDerivations.PBasisKaehlerDifferential
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence.GeometricRegularity

open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers.FormalFiber

variable {p : ℕ} [Fact p.Prime] {Λ κ : Type u} [CommRing Λ] [IsLocalRing Λ] [Field κ] [CharP κ p]
  {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}

theorem frobenius_finite (hB : FrobeniusLiftBase Λ p κ red s t φ) (D : Type u) [CommRing D] [CharP D p] [Nontrivial D] [Algebra Λ D]
    [Algebra.FiniteType Λ D] : (frobenius D p).Finite := by
  let f : Λ ⧸ Ideal.span {(p : Λ)} →+* D := Ideal.Quotient.lift _ (algebraMap Λ D) fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    simp
  have : Nontrivial (Λ ⧸ Ideal.span {(p : Λ)}) := f.domain_nontrivial
  have : CharP (Λ ⧸ Ideal.span {(p : Λ)}) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
    rw [← map_natCast (Ideal.Quotient.mk _), Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _)
  have hf : f.FiniteType := by
    refine RingHom.FiniteType.of_comp_finiteType (f := Ideal.Quotient.mk _) ?_
    have : f.comp (Ideal.Quotient.mk _) = algebraMap Λ D := by ext x; rfl
    rw [this]
    exact RingHom.finiteType_algebraMap.2 inferInstance
  exact GeometricallyRegularFibers.KunzTheorem.FrobeniusPushforwardFiniteness.frobenius_finite_of_finiteType f hf (MixedTaylorPresentation.PBasisKaehler.finite_frobenius_of_isPBasisOfRing p _ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.isPBasisPair_append_of_frobeniusLiftBase hB).2.2)

theorem isGeometricallyRegularFiber_of_natCast_mem (hB : FrobeniusLiftBase Λ p κ red s t φ) (B : Type u) [CommRing B] [Algebra Λ B] [Algebra.FiniteType Λ B]
    (J : Ideal B) (hJ : (p : B) ∈ J) (P₀ : Ideal (B ⧸ J)) [P₀.IsPrime]
    (Q : Ideal (Localization.AtPrime (P₀.comap (Ideal.Quotient.mk J)))) [Q.IsPrime]
    (hJQ : J ≤ Q.comap (algebraMap B _)) :
    IsGeometricallyRegularFiber _ (CohenStructureAndGRings.LocalCompletion (Localization.AtPrime (P₀.comap (Ideal.Quotient.mk J)))) Q := by
  have := hB.noeth
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing Λ B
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
  let e₀ : _ ⧸ I ≃+* Localization.AtPrime P₀ :=
    localizationQuotientKerEquiv (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective P₀
  set Qb := Q.map (Ideal.Quotient.mk I) with hQb
  have : Qb.IsPrime :=
    Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
  have hQQ : Qb.comap (Ideal.Quotient.mk I) = Q := by
    rw [hQb, Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
      sup_eq_left.mpr hIQ]
  refine isGeometricallyRegularFiber_of_eq hQQ ((GeometricallyRegularFibers.formalFiberGeometricallyRegularQuotientIff _ I Qb).mp ?_)
  rw [GeometricallyRegularFibers.FormalFiber.formalFiberGeometricallyRegularIffOfRingEquiv (Localization.AtPrime P₀) (_ ⧸ I) e₀.symm Qb]
  have : Algebra.FiniteType Λ (B ⧸ J) := Algebra.FiniteType.trans (S := B) inferInstance inferInstance
  have : Nontrivial (B ⧸ J) := ⟨⟨0, 1, fun h => Ideal.IsPrime.ne_top (inferInstance : P₀.IsPrime)
    ((Ideal.eq_top_iff_one _).mpr (h ▸ P₀.zero_mem))⟩⟩
  have : CharP (B ⧸ J) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
    rw [← map_natCast (Ideal.Quotient.mk J), Ideal.Quotient.eq_zero_iff_mem]
    exact hJ)
  have hqe := GeometricallyRegularFibers.isQuasiExcellentOfFrobeniusFinite p (B ⧸ J) (frobenius_finite hB _)
  exact (hqe.2.1 P₀).2 (Qb.comap (e₀.symm : Localization.AtPrime P₀ →+* _ ⧸ I))

theorem isGeometricallyRegularFiber_of_natCast_notMem (hB : FrobeniusLiftBase Λ p κ red s t φ) (B : Type u) [CommRing B] [Algebra Λ B] [Algebra.FiniteType Λ B]
    (P : Ideal B) [P.IsPrime] (Q : Ideal (Localization.AtPrime P)) [Q.IsPrime]
    (h0 : (p : Localization.AtPrime P) ∉ Q) :
    IsGeometricallyRegularFiber _ (CohenStructureAndGRings.LocalCompletion (Localization.AtPrime P)) Q := by
  have := hB.noeth
  obtain ⟨n, ψ, hψ⟩ :=
    Algebra.FiniteType.iff_quotient_mvPolynomial''.mp (inferInstance : Algebra.FiniteType Λ B)
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing Λ B
  have : IsNoetherianRing (Localization.AtPrime P) :=
    IsLocalization.isNoetherianRing P.primeCompl _ inferInstance
  have : IsNoetherianRing (Localization.AtPrime (P.comap ψ.toRingHom)) :=
    IsLocalization.isNoetherianRing (P.comap ψ.toRingHom).primeCompl _ inferInstance
  have : Nontrivial (_ ⧸ ((RingHom.ker ψ.toRingHom).map (algebraMap (MvPolynomial (Fin n) Λ)
      (Localization.AtPrime (P.comap ψ.toRingHom))))) :=
    (localizationQuotientKerEquiv ψ.toRingHom hψ P).toEquiv.nontrivial
  have : IsLocalRing (_ ⧸ ((RingHom.ker ψ.toRingHom).map (algebraMap (MvPolynomial (Fin n) Λ)
      (Localization.AtPrime (P.comap ψ.toRingHom))))) :=
    .of_surjective' (Ideal.Quotient.mk ((RingHom.ker ψ.toRingHom).map (algebraMap
      (MvPolynomial (Fin n) Λ) (Localization.AtPrime (P.comap ψ.toRingHom)))))
      Ideal.Quotient.mk_surjective
  rw [GeometricallyRegularFibers.FormalFiber.formalFiberGeometricallyRegularIffOfRingEquiv (_ ⧸ ((RingHom.ker ψ.toRingHom).map (algebraMap (MvPolynomial (Fin n) Λ)
    (Localization.AtPrime (P.comap ψ.toRingHom))))) (Localization.AtPrime P)
    (localizationQuotientKerEquiv ψ.toRingHom hψ P) Q]
  rw [GeometricallyRegularFibers.formalFiberGeometricallyRegularQuotientIff _ ((RingHom.ker ψ.toRingHom).map (algebraMap (MvPolynomial (Fin n) Λ)
    (Localization.AtPrime (P.comap ψ.toRingHom))))
    (Q.comap ((localizationQuotientKerEquiv ψ.toRingHom hψ P) : _ →+* Localization.AtPrime P))]
  set Qt := (Q.comap ((localizationQuotientKerEquiv ψ.toRingHom hψ P) : _ →+* Localization.AtPrime P)).comap
    (Ideal.Quotient.mk ((RingHom.ker ψ.toRingHom).map (algebraMap (MvPolynomial (Fin n) Λ)
      (Localization.AtPrime (P.comap ψ.toRingHom))))) with hQt
  have hp : (p : Localization.AtPrime (P.comap ψ.toRingHom)) ∉ Qt := fun hx => h0 (by
    simpa only [hQt, Ideal.mem_comap, map_natCast] using hx)
  have hc : CharZero Qt.ResidueField := by
    refine FlatnessAndRegularity.OpenRegularLocus.charZero_of_natCast_ne_zero hB _ fun h => hp ?_
    rw [← map_natCast (algebraMap (Localization.AtPrime (P.comap ψ.toRingHom)) Qt.ResidueField),
      Ideal.algebraMap_residueField_eq_zero] at h
    exact h
  have : IsNoetherianRing (CohenStructureAndGRings.LocalCompletion (Localization.AtPrime (P.comap ψ.toRingHom))) :=
    CohenStructureAndGRings.RegularityUnderCompletion.isNoetherianRing_adicCompletion_maximalIdeal _
  exact GeometricallyRegularFibers.geometricallyRegularOfRegularFiberCharZero _ _ Qt hc (isRegularFiber_localCompletion_of_not_mem hB n (P.comap ψ.toRingHom) Qt hp)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence.GeometricRegularity

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence

theorem isGRing_of_finiteType {p : ℕ} [Fact p.Prime] {Λ κ : Type u} [CommRing Λ] [IsLocalRing Λ] [Field κ] [CharP κ p]
    {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ} (hB : FrobeniusLiftBase Λ p κ red s t φ)
    (B : Type u) [CommRing B] [Algebra Λ B] [Algebra.FiniteType Λ B] : CohenStructureAndGRings.IsGRing B := by
  have := hB.noeth
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing Λ B
  intro P _
  have : IsNoetherianRing (Localization.AtPrime P) :=
    IsLocalization.isNoetherianRing P.primeCompl _ inferInstance
  refine ⟨inferInstance, ?_⟩
  intro Q _
  by_cases h : (p : Localization.AtPrime P) ∈ Q
  · have hJQ : Ideal.span {(p : B)} ≤ Q.comap (algebraMap B _) := by
      rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_natCast]
      exact h
    have hJP : Ideal.span {(p : B)} ≤ P := by
      intro x hx
      have h2 := IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top (inferInstance : Q.IsPrime)) (hJQ hx)
      rw [← Localization.AtPrime.under_maximalIdeal (I := P)]
      exact h2
    obtain ⟨P₀, hP₀, rfl⟩ : ∃ P₀ : Ideal (B ⧸ Ideal.span {(p : B)}), P₀.IsPrime ∧
        P₀.comap (Ideal.Quotient.mk _) = P :=
      ⟨P.map (Ideal.Quotient.mk _),
        Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker]),
        by rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
          sup_eq_left.mpr hJP]⟩
    exact GeometricRegularity.isGeometricallyRegularFiber_of_natCast_mem hB B _ (Ideal.mem_span_singleton_self _) P₀ Q hJQ
  · exact GeometricRegularity.isGeometricallyRegularFiber_of_natCast_notMem hB B P Q h

theorem finiteTypeQuasiExcellent_of_frobeniusLiftBase {p : ℕ} [Fact p.Prime] {Λ κ : Type u} [CommRing Λ] [IsLocalRing Λ] [Field κ] [CharP κ p]
    {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ} (hB : FrobeniusLiftBase Λ p κ red s t φ) :
    FiniteTypeQuasiExcellent Λ := by
  intro B _ _ _
  have := hB.noeth
  refine ⟨Algebra.FiniteType.isNoetherianRing Λ B, isGRing_of_finiteType hB B, fun C _ _ _ => ?_⟩
  let _ : Algebra Λ C := ((algebraMap B C).comp (algebraMap Λ B)).toAlgebra
  have : IsScalarTower Λ B C := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.FiniteType Λ C := Algebra.FiniteType.trans (S := B) inferInstance inferInstance
  exact FlatnessAndRegularity.regularLocusOpenOfBase p Λ κ red e m s t φ hB C

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence
