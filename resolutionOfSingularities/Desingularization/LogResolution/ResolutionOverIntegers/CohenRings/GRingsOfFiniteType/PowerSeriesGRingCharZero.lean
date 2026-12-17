import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.BaseRingProperties.GRing
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CharZeroCompleteIntersection.WeakJacobianLinearCriterion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CharZeroCompleteIntersection.ResolutionCharZero
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.CotangentImage
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CharZeroCompleteIntersection.WeakJacobianPolynomialOverPowerSeries
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CharZeroCompleteIntersection.RegularPolynomialRings
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GRingsOfFiniteType.GRingsOfFiniteType
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GRingBaseChange.LocalCompletionFibers

open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.WeakJacobianCondition Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GeometricallyRegularFibers.FormalFiber

theorem exists_jacobianDet_not_mem (κ : Type u) [Field κ] [CharZero κ] (m n : ℕ) (J : Ideal (MvPolynomialOverPowerSeries κ m n)) [J.IsPrime] :
    ∃ (h : ℕ) (y : Fin h → MvPolynomialOverPowerSeries κ m n) (d : Fin h → IntDerivation (MvPolynomialOverPowerSeries κ m n)), (∀ j, y j ∈ J) ∧
      (Ideal.span (Set.range y)).map (algebraMap _ (Localization.AtPrime J)) =
        J.map (algebraMap _ (Localization.AtPrime J)) ∧ jacobianDet d y ∉ J := by
  have : IsNoetherianRing (MvPolynomialOverPowerSeries κ m n) := (RegularPolynomialPowerSeriesRings.isNoetherianAndRegularPolynomialRings κ m n).1
  obtain ⟨h, y, hy, hsp, hind⟩ := DoubleChartCorrespondence.GeometricRegularity.exists_generators_localization_linearIndependent_mod_sq J
  rcases exists_det_not_mem_or_exists_relation_mem J h (fun i k => (pderivOverPowerSeries κ m n k).1 (y i)) with ⟨s, hs⟩ | ⟨a, ⟨j, hj⟩, ha⟩
  · exact ⟨h, y, pderivOverPowerSeries κ m n ∘ s, hy, hsp, hs⟩
  · exfalso
    set z := ∑ i, a i * y i with hz
    have hzq : z ∈ J := J.sum_mem fun i _ => J.mul_mem_left _ (hy i)
    have hdz : ∀ k, (pderivOverPowerSeries κ m n k).1 z ∈ J := fun k => by
      rw [hz, map_sum]
      have hsplit : ∑ i, (pderivOverPowerSeries κ m n k).1 (a i * y i) =
          ∑ i, a i * (pderivOverPowerSeries κ m n k).1 (y i) + ∑ i, y i * (pderivOverPowerSeries κ m n k).1 (a i) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => (pderivOverPowerSeries κ m n k).2 _ _
      rw [hsplit]
      exact J.add_mem (ha k) (J.sum_mem fun i _ => J.mul_mem_right _ (hy i))
    obtain ⟨t, ht, htz⟩ := (weakJacobianCondition_iff_forall_weakJacobianConditionAt _).1 (weakJacobianOverPowerSeriesPolyCharZero κ m n) J inferInstance z hzq hdz
    exact hj (hind a t ht htz j)

theorem isRegularFiber_localCompletion (κ : Type u) [Field κ] [CharZero κ] (m n : ℕ) (P : Ideal (MvPolynomialOverPowerSeries κ m n)) [P.IsPrime]
    (J : Ideal (Localization.AtPrime P)) [J.IsPrime] :
    IsRegularFiber (Localization.AtPrime P) (CohenStructureAndGRings.LocalCompletion (Localization.AtPrime P)) J := by
  have : IsNoetherianRing (MvPolynomialOverPowerSeries κ m n) := (RegularPolynomialPowerSeriesRings.isNoetherianAndRegularPolynomialRings κ m n).1
  have : IsRegularLocalRing (Localization.AtPrime P) :=
    (RegularPolynomialPowerSeriesRings.isNoetherianAndRegularPolynomialRings κ m n).2.1 P
      (fun h1 => (inferInstance : P.IsPrime).ne_top ((Ideal.eq_top_iff_one _).2 h1))
  have : IsRegularLocalRing (CohenStructureAndGRings.LocalCompletion (Localization.AtPrime P)) := GeometricallyRegularFibers.DerivationExtension.isRegularLocalRing_localCompletion _
  apply GeometricallyRegularFibers.regularFiberOfRegularLocalizationQuotients
  intro Q' _ hQ'
  have : IsRegularLocalRing (Localization.AtPrime Q') := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.RegularLocalization.localizationAtPrimeIsRegular _ Q'
  set J₀ : Ideal (MvPolynomialOverPowerSeries κ m n) := J.comap (algebraMap _ (Localization.AtPrime P)) with hJ₀
  obtain ⟨h, y, d, hy, hspan, hdet⟩ := exists_jacobianDet_not_mem κ m n J₀
  let ι : MvPolynomialOverPowerSeries κ m n →+* CohenStructureAndGRings.LocalCompletion (Localization.AtPrime P) :=
    (algebraMap (Localization.AtPrime P) (CohenStructureAndGRings.LocalCompletion (Localization.AtPrime P))).comp (algebraMap _ _)
  have hι : Q'.comap ι = J₀ := by
    rw [hJ₀, ← hQ', Ideal.comap_comap]
  have hDA : ∀ k : Fin h, ∃ d' : IntDerivation (Localization.AtPrime P), ∀ r,
      d'.1 (algebraMap _ (Localization.AtPrime P) r) =
        algebraMap _ (Localization.AtPrime P) ((d k).1 r) := fun k =>
    GeometricallyRegularFibers.DerivationExtension.exists_intDerivation_localization_extends P.primeCompl (Localization.AtPrime P) (d k)
  choose dA hdA using hDA
  choose dC hdC using fun k => GeometricallyRegularFibers.DerivationExtension.exists_intDerivation_localCompletion_extends (dA k)
  have hdι : ∀ k r, (dC k).1 (ι r) = ι ((d k).1 r) := by
    intro k r
    simp only [ι, RingHom.comp_apply]
    rw [hdC, hdA]
  have hFQ : ∀ j, ι (y j) ∈ Q' := fun j => by
    have hmem : y j ∈ Q'.comap ι := by rw [hι]; exact hy j
    exact hmem
  have hjac : jacobianDet dC (fun j => ι (y j)) = ι (jacobianDet d y) := by
    unfold jacobianDet
    rw [RingHom.map_det]
    congr 1
    ext a b
    simp [hdι]
  have hj : jacobianDet dC (fun j => ι (y j)) ∉ Q' := by
    rw [hjac]
    intro hm
    apply hdet
    have hmem : jacobianDet d y ∈ Q'.comap ι := hm
    rwa [hι] at hmem
  let f : Fin h → maximalIdeal (Localization.AtPrime Q') := fun j =>
    ⟨algebraMap _ _ (ι (y j)), (IsLocalization.AtPrime.to_map_mem_maximal_iff _ Q' _).2 (hFQ j)⟩
  have hl := JacobianCriterion.linearIndependent_toCotangent_of_jacobianDet_not_mem Q' (fun j => ι (y j)) dC hFQ hj f (fun j => rfl)
  have hreg := JacobianCriterion.isRegularLocalRing_quotient_span_of_linearIndependent f hl
  let ρ : MvPolynomialOverPowerSeries κ m n →+* Localization.AtPrime Q' := (algebraMap _ (Localization.AtPrime Q')).comp ι
  have hI : J.map ((algebraMap (CohenStructureAndGRings.LocalCompletion (Localization.AtPrime P)) (Localization.AtPrime Q')).comp
      (algebraMap (Localization.AtPrime P) _)) =
        Ideal.span (Set.range fun j => (f j : Localization.AtPrime Q')) := by
    have hJm : J = J₀.map (algebraMap _ (Localization.AtPrime P)) :=
      (IsLocalization.map_under P.primeCompl _ J).symm
    rw [hJm, Ideal.map_map]
    change J₀.map ρ = _
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro g hg
      have hg' : algebraMap _ (Localization.AtPrime J₀) g ∈
          (Ideal.span (Set.range y)).map (algebraMap _ (Localization.AtPrime J₀)) := by
        rw [hspan]; exact Ideal.mem_map_of_mem _ hg
      obtain ⟨t, ht, htg⟩ :=
        (IsLocalization.algebraMap_mem_map_algebraMap_iff J₀.primeCompl _ _ _).1 hg'
      have htQ : ι t ∈ Q'.primeCompl := show ι t ∉ Q' from fun hm => ht (show t ∈ J₀ by
        rw [← hι]; exact hm)
      have hu : IsUnit (ρ t) :=
        IsLocalization.map_units (Localization.AtPrime Q') (⟨ι t, htQ⟩ : Q'.primeCompl)
      have h2 : ρ (t * g) ∈ Ideal.span (Set.range fun j => (f j : Localization.AtPrime Q')) := by
        have hmm := Ideal.mem_map_of_mem ρ htg
        rw [Ideal.map_span, ← Set.range_comp] at hmm
        exact hmm
      rw [map_mul] at h2
      exact (Ideal.unit_mul_mem_iff_mem _ hu).1 h2
    · rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact Ideal.mem_map_of_mem ρ (hy j)
  rw [hI]
  exact hreg

theorem charZero_of_ringHom {κ K : Type u} [Field κ] [CharZero κ] [CommRing K] [Nontrivial K]
    (f : κ →+* K) : CharZero K :=
  ⟨fun a b hab => Nat.cast_injective (R := κ)
    (f.injective (by rw [map_natCast, map_natCast]; exact hab))⟩

theorem isGeometricallyRegularFiber_localCompletion (κ : Type u) [Field κ] [CharZero κ] (m : ℕ) (B : Type u) [CommRing B]
    [Algebra (FormalPowerSeriesRing κ m) B] [Algebra.FiniteType (FormalPowerSeriesRing κ m) B]
    (P : Ideal B) [P.IsPrime] (Q : Ideal (Localization.AtPrime P)) [Q.IsPrime] :
    IsGeometricallyRegularFiber _ (CohenStructureAndGRings.LocalCompletion (Localization.AtPrime P)) Q := by
  obtain ⟨n, ψ, hψ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType (FormalPowerSeriesRing κ m) B)
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing (FormalPowerSeriesRing κ m) B
  have : IsNoetherianRing (Localization.AtPrime P) :=
    IsLocalization.isNoetherianRing P.primeCompl _ inferInstance
  have : IsNoetherianRing (MvPolynomialOverPowerSeries κ m n) := (RegularPolynomialPowerSeriesRings.isNoetherianAndRegularPolynomialRings κ m n).1
  have : IsNoetherianRing (Localization.AtPrime (P.comap ψ.toRingHom)) :=
    IsLocalization.isNoetherianRing (P.comap ψ.toRingHom).primeCompl _ inferInstance
  have : Nontrivial (_ ⧸ ((RingHom.ker ψ.toRingHom).map
      (algebraMap (MvPolynomial (Fin n) (FormalPowerSeriesRing κ m)) (Localization.AtPrime (P.comap ψ.toRingHom))))) :=
    (localizationQuotientKerEquiv ψ.toRingHom hψ P).toEquiv.nontrivial
  have : IsLocalRing (_ ⧸ ((RingHom.ker ψ.toRingHom).map
      (algebraMap (MvPolynomial (Fin n) (FormalPowerSeriesRing κ m)) (Localization.AtPrime (P.comap ψ.toRingHom))))) :=
    .of_surjective' (Ideal.Quotient.mk ((RingHom.ker ψ.toRingHom).map
      (algebraMap (MvPolynomial (Fin n) (FormalPowerSeriesRing κ m)) (Localization.AtPrime (P.comap ψ.toRingHom)))))
      Ideal.Quotient.mk_surjective
  rw [GeometricallyRegularFibers.FormalFiber.formalFiberGeometricallyRegularIffOfRingEquiv (_ ⧸ ((RingHom.ker ψ.toRingHom).map
    (algebraMap (MvPolynomial (Fin n) (FormalPowerSeriesRing κ m)) (Localization.AtPrime (P.comap ψ.toRingHom)))))
    (Localization.AtPrime P) (localizationQuotientKerEquiv ψ.toRingHom hψ P) Q]
  rw [GeometricallyRegularFibers.formalFiberGeometricallyRegularQuotientIff _ ((RingHom.ker ψ.toRingHom).map
    (algebraMap (MvPolynomial (Fin n) (FormalPowerSeriesRing κ m)) (Localization.AtPrime (P.comap ψ.toRingHom))))
    (Q.comap ((localizationQuotientKerEquiv ψ.toRingHom hψ P) : _ →+* Localization.AtPrime P))]
  set Qt := (Q.comap ((localizationQuotientKerEquiv ψ.toRingHom hψ P) : _ →+* Localization.AtPrime P)).comap
    (Ideal.Quotient.mk ((RingHom.ker ψ.toRingHom).map
      (algebraMap (MvPolynomial (Fin n) (FormalPowerSeriesRing κ m)) (Localization.AtPrime (P.comap ψ.toRingHom)))))
    with hQt
  have hc : CharZero Qt.ResidueField := charZero_of_ringHom
    ((algebraMap (Localization.AtPrime (P.comap ψ.toRingHom)) Qt.ResidueField).comp
      ((algebraMap (MvPolynomialOverPowerSeries κ m n) (Localization.AtPrime (P.comap ψ.toRingHom))).comp
        ((algebraMap (FormalPowerSeriesRing κ m) (MvPolynomialOverPowerSeries κ m n)).comp (algebraMap κ (FormalPowerSeriesRing κ m)))))
  have : IsNoetherianRing (CohenStructureAndGRings.LocalCompletion (Localization.AtPrime (P.comap ψ.toRingHom))) :=
    CohenStructureAndGRings.RegularityUnderCompletion.isNoetherianRing_adicCompletion_maximalIdeal _
  exact GeometricallyRegularFibers.geometricallyRegularOfRegularFiberCharZero _ _ Qt hc (isRegularFiber_localCompletion κ m n (P.comap ψ.toRingHom) Qt)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GRingBaseChange.LocalCompletionFibers

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GRingBaseChange

theorem finiteTypeOverPowerSeriesIsGRingCharZero : FiniteTypeOverPowerSeriesIsGRingCharZero.{u} := by
  intro κ _ _ m B _ _ _
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing (MvPowerSeries (Fin m) κ) B
  intro P _
  have : IsNoetherianRing (Localization.AtPrime P) :=
    IsLocalization.isNoetherianRing P.primeCompl _ inferInstance
  refine ⟨inferInstance, ?_⟩
  intro Q _
  exact LocalCompletionFibers.isGeometricallyRegularFiber_localCompletion κ m B P Q

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GRingBaseChange
