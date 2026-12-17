import Foliation.Curves.GaloisCharts.SmoothChartOverLcLocus
import Foliation.Curves.GaloisCharts.CoarseSpaceDominationTransfer
import Foliation.Curves.GaloisCharts.ResolutionIsoOverSmoothLocusProof

namespace Foliation.Curves.GaloisCharts

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Statement.CompleteModels GlobalStep GaloisCharts

universe u

set_option linter.style.haveILetI false

section Gen
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem subalgebra_dominates_trans {a b c : Subalgebra k K} (h1 : Dominates a b) (h2 : Dominates b c) : Dominates a c :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem subalgebra_dominates_refl (a : Subalgebra k K) : Dominates a a := ⟨le_refl a, subset_refl _⟩

theorem not_mem_prime_of_inv_mem_localizationSet {A : Subalgebra k K} {P : Ideal A} (hP : P.IsPrime) (a : A)
    (hi : (a : K)⁻¹ ∈ localizationSet k A P) (h0 : (a : K) ≠ 0) : a ∉ P := by
  intro ha
  apply (Localizations.mem_iff_not_isUnitIn_localizationAt hP a).1 ha
  rw [localizationSet_eq_localizationAt hP] at hi
  exact ⟨le_localizationAt A P a.2, h0, hi⟩

end Gen

section Res
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
  [IsScalarTower k K L]

theorem isUnitIn_comap_iff_algebraMap (O : Subalgebra k L) (x : K) : IsUnitIn (comapBaseField k K O) x ↔ IsUnitIn O (algebraMap K L x) := by
  unfold IsUnitIn
  rw [mem_comapBaseField', mem_comapBaseField', map_inv₀, ne_eq, ne_eq, map_eq_zero_iff _ (algebraMap K L).injective]

theorem isLocalSubalgebra_comap {O : Subalgebra k L} (hO : IsLocalSubalgebra O) : IsLocalSubalgebra (comapBaseField k K O) := by
  intro x hx
  rcases hO _ (mem_comapBaseField'.1 hx) with h | h
  · exact Or.inl ((isUnitIn_comap_iff_algebraMap O x).2 h)
  · right
    rw [isUnitIn_comap_iff_algebraMap, map_sub, map_one]
    exact h

theorem comap_localizationAt_integralClosureIn_mem_spec [CharZero k] [FiniteDimensional K L] [IsGalois K L] {A : Subalgebra k K}
    (hfg : A.FG) (hfr : HasFractionField k A) (hic : IsIntegrallyClosed A) (Q : Ideal (integralClosureIn k A L)) (hQ : Q.IsPrime) :
    comapBaseField k K (localizationAt (integralClosureIn k A L) Q) ∈ spec A := by
  obtain ⟨-, -, -, hGal, hres⟩ := integralClosureGaloisProperties k K L A hfg hfr hic
  have h : IsLocalRingOfPiece k (comapBaseField k K (integralClosureIn k A L)) (comapBaseField k K (localizationAt (integralClosureIn k A L) Q)) := by
    refine ⟨Q.comap (comapBaseFieldToSubalgebra (integralClosureIn k A L)), Ideal.comap_isPrime _ _, ?_⟩
    ext x
    rw [SetLike.mem_coe, mem_comapBaseField', ← SetLike.mem_coe, ← localizationSet_eq_localizationAt hQ]
    exact algebraMap_mem_localizationSet_iff_comapBaseField (integralClosureIn k A L) hGal Q hQ x
  rw [hres] at h
  exact (isLocalRingOfPiece_iff_mem_spec' A _).1 h

end Res

variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
  [IsScalarTower k K L]

theorem isLocalRingOfPiece_piece_of_resolutionMember_dominates_lcLocus [CharZero k] {D : Derivation k K K} (_hD : D ≠ 0) {sX sW : ℕ} {AX : Fin sX → Subalgebra k K}
    {AW : Fin sW → Subalgebra k K} {m : ℕ} (hW : IsPartialResolutionSetup k D AW AX m) {A : Subalgebra k K} {G l : K}
    (hA : IsDeltaEquationPiece k D AW AX m A G l) {g ζ : L} (hch : IsGaloisChart k A m G g ζ (integralClosureIn k A L))
    {R : Hironaka.ResolutionRule.{u}} (hR : IsFunctorialEquivariantResolutionRule R) (hDt : (integralClosureIn k A L).FG)
    {O : Subalgebra k L} (hO : O ∈ resolutionLocalRings R k (integralClosureIn k A L) hDt)
    {OX : Subalgebra k K} (hOX : IsLocalRingOfModel k AX OX) (hlc : InLogCanonicalLocus k D OX)
    (hdom : RingDominates (OX : Set K) (comapBaseField k K O : Set K)) : IsLocalRingOfPiece k A OX := by
  haveI := hch.1
  obtain ⟨hF, hI⟩ := integralClosureIn_hasFractionField_integrallyClosed (L := L) A hA.1 hA.2.1 hA.2.2.1
  have hb := subalgebraSpectrumProperties k
  have hDO := resolutionLocalRingsContainBase R hR k L (integralClosureIn k A L) hDt hF hI O hO
  haveI : IsLocalRing O := (resolutionLocalRingsRegular R hR k L (integralClosureIn k A L) hDt hF hI O hO).toIsLocalRing
  have hOloc : IsLocalSubalgebra O := hb.loc_iff.2 inferInstance
  have hSloc : IsLocalSubalgebra (comapBaseField k K O) := isLocalSubalgebra_comap hOloc
  have hAS : A ≤ comapBaseField k K O := fun a ha => mem_comapBaseField'.2 (hDO (algebraMap_mem_integralClosureIn A ⟨a, ha⟩))
  obtain ⟨Rr, ⟨hRr, hdRr⟩, -⟩ := hb.centre hSloc hAS
  have hRrA : IsLocalRingOfPiece k A Rr := (isLocalRingOfPiece_iff_mem_spec' A Rr).2 hRr
  have hRrW : IsLocalRingOfModel k AW Rr := hA.2.2.2.1 Rr hRrA
  obtain ⟨OX', hOX', hd'⟩ := hW.2.2.2.2.1 Rr hRrW
  obtain ⟨V, hV, hVd⟩ := hb.val_ex hSloc
  let V' : ValuationSubring K := valuationSubringOfSubalgebra V hV
  have hV' : IsValuationRingOver k V' := fun c => V.algebraMap_mem c
  have d1 : RingDominates (OX : Set K) (V' : Set K) :=
    ringDominates_iff_dominates.2 (subalgebra_dominates_trans hVd (ringDominates_iff_dominates.1 hdom))
  have d2 : RingDominates (OX' : Set K) (V' : Set K) :=
    ringDominates_iff_dominates.2 (subalgebra_dominates_trans (subalgebra_dominates_trans hVd hdRr) (ringDominates_iff_dominates.1 hd'))
  have he : OX = OX' := hW.1.2.1 V' hV' OX OX' hOX hOX' d1 d2
  subst he
  have hRX : Rr = OX := hW.2.2.2.2.2.1.2 Rr OX hRrW hOX hlc hd'
  rw [← hRX]; exact hRrA

theorem resolutionMember_eq_localization_of_dominates_lcLocus [CharZero k] {D : Derivation k K K} (hD : D ≠ 0) {sX sW : ℕ} {AX : Fin sX → Subalgebra k K}
    {AW : Fin sW → Subalgebra k K} {m : ℕ} (hW : IsPartialResolutionSetup k D AW AX m) (hXs : ∀ j, Algebra.Smooth k (AX j))
    {A : Subalgebra k K} {G l : K}
    (hA : IsDeltaEquationPiece k D AW AX m A G l) {g ζ : L} (hch : IsGaloisChart k A m G g ζ (integralClosureIn k A L))
    {R : Hironaka.ResolutionRule.{u}} (hR : IsFunctorialEquivariantResolutionRule R) (hDt : (integralClosureIn k A L).FG)
    {O : Subalgebra k L} (hO : O ∈ resolutionLocalRings R k (integralClosureIn k A L) hDt)
    {OX : Subalgebra k K} (hOX : IsLocalRingOfModel k AX OX) (hlc : InLogCanonicalLocus k D OX)
    (hdom : RingDominates (OX : Set K) (comapBaseField k K O : Set K)) :
    ∃ Q : Ideal (integralClosureIn k A L), Q.IsPrime ∧ (O : Set L) = localizationSet k (integralClosureIn k A L) Q ∧ comapBaseField k K O = OX := by
  have hOA := isLocalRingOfPiece_piece_of_resolutionMember_dominates_lcLocus hD hW hA hch hR hDt hO hOX hlc hdom
  obtain ⟨h, hhA, hh0, hhi, hsm⟩ := exists_smooth_awaySubalgebra_integralClosureIn_of_lcLocus hD hW hXs hA hch hOX hlc hOA
  haveI := hch.1
  haveI := hch.2.1
  obtain ⟨hF, hI⟩ := integralClosureIn_hasFractionField_integrallyClosed (L := L) A hA.1 hA.2.1 hA.2.2.1
  have hb := subalgebraSpectrumProperties k
  have hDO := resolutionLocalRingsContainBase R hR k L (integralClosureIn k A L) hDt hF hI O hO
  haveI : IsLocalRing O := (resolutionLocalRingsRegular R hR k L (integralClosureIn k A L) hDt hF hI O hO).toIsLocalRing
  have hOloc : IsLocalSubalgebra O := hb.loc_iff.2 inferInstance
  obtain ⟨R', ⟨hR', hdR'⟩, -⟩ := hb.centre hOloc hDO
  obtain ⟨Q, hQ, rfl⟩ := hR'
  have hhDt : algebraMap K L h ∈ integralClosureIn k A L := algebraMap_mem_integralClosureIn A ⟨h, hhA⟩
  have hhQ : (⟨algebraMap K L h, hhDt⟩ : integralClosureIn k A L) ∉ Q := by
    intro hq
    have hn := (Localizations.mem_iff_not_isUnitIn_localizationAt hQ _).1 hq
    have hnu : algebraMap K L h ∈ nonUnits (localizationAt (integralClosureIn k A L) Q) := ⟨le_localizationAt _ Q hhDt, hn⟩
    apply (hdR'.2 hnu).2
    refine ⟨hDO hhDt, (map_ne_zero _).2 hh0, ?_⟩
    rw [← map_inv₀]; exact mem_comapBaseField'.1 (hdom.1 hhi)
  obtain ⟨-, huniq⟩ := resolutionIsoOverSmoothLocus R hR k L (integralClosureIn k A L) hDt hF hI Q hQ ⟨⟨_, hhDt⟩, hhQ, hsm⟩
    (localizationAt (integralClosureIn k A L) Q) (localizationSet_eq_localizationAt hQ).symm
  have hOeq : O = localizationAt (integralClosureIn k A L) Q := huniq O hO (ringDominates_iff_dominates.2 hdR')
  subst hOeq
  refine ⟨Q, hQ, (localizationSet_eq_localizationAt hQ).symm, ?_⟩
  have hS := comap_localizationAt_integralClosureIn_mem_spec (L := L) hA.1 hA.2.1 hA.2.2.1 Q hQ
  have hSloc : IsLocalSubalgebra (comapBaseField k K (localizationAt (integralClosureIn k A L) Q)) := isLocalSubalgebra_comap hOloc
  have hAS : A ≤ comapBaseField k K (localizationAt (integralClosureIn k A L) Q) := Localizations.le_of_mem_spec hS
  obtain ⟨C, -, hC⟩ := hb.centre hSloc hAS
  have e1 := hC _ ⟨hS, subalgebra_dominates_refl _⟩
  have e2 := hC OX ⟨(isLocalRingOfPiece_iff_mem_spec' A OX).1 hOA, ringDominates_iff_dominates.1 hdom⟩
  exact e1.trans e2.symm

theorem exists_resolutionMember_comap_eq_of_lcLocus [CharZero k] {D : Derivation k K K} (hD : D ≠ 0) {sX sW : ℕ} {AX : Fin sX → Subalgebra k K}
    {AW : Fin sW → Subalgebra k K} {m : ℕ} (hW : IsPartialResolutionSetup k D AW AX m) (hXs : ∀ j, Algebra.Smooth k (AX j))
    {A : Subalgebra k K} {G l : K}
    (hA : IsDeltaEquationPiece k D AW AX m A G l) {g ζ : L} (hch : IsGaloisChart k A m G g ζ (integralClosureIn k A L))
    {R : Hironaka.ResolutionRule.{u}} (hR : IsFunctorialEquivariantResolutionRule R) (hDt : (integralClosureIn k A L).FG)
    {OX : Subalgebra k K} (hOX : IsLocalRingOfModel k AX OX) (hlc : InLogCanonicalLocus k D OX)
    (hOA : IsLocalRingOfPiece k A OX) :
    ∃ O ∈ resolutionLocalRings R k (integralClosureIn k A L) hDt, comapBaseField k K O = OX := by
  obtain ⟨h, hhA, hh0, hhi, hsm⟩ := exists_smooth_awaySubalgebra_integralClosureIn_of_lcLocus hD hW hXs hA hch hOX hlc hOA
  haveI := hch.1
  haveI := hch.2.1
  obtain ⟨hF, hI⟩ := integralClosureIn_hasFractionField_integrallyClosed (L := L) A hA.1 hA.2.1 hA.2.2.1
  have hb := subalgebraSpectrumProperties k
  obtain ⟨P, hP, hOXP⟩ := hOA

  let φ : A →+* integralClosureIn k A L :=
    ((algebraMap K L).comp A.val.toRingHom).codRestrict (integralClosureIn k A L) (fun a => algebraMap_mem_integralClosureIn A a)
  letI : Algebra A (integralClosureIn k A L) := φ.toAlgebra
  let ι : integralClosureIn k A L →ₐ[A] L := { (integralClosureIn k A L).val.toRingHom with commutes' := fun _ => rfl }
  haveI : Algebra.IsIntegral A (integralClosureIn k A L) :=
    ⟨fun d => (isIntegral_algHom_iff ι Subtype.val_injective).1 d.2⟩
  have hIP : (⊥ : Ideal (integralClosureIn k A L)).comap (algebraMap A (integralClosureIn k A L)) ≤ P := by
    intro a ha
    rw [Ideal.mem_comap, Ideal.mem_bot] at ha
    have h1 : algebraMap K L (a : K) = 0 := congrArg Subtype.val ha
    have h2 : a = 0 := Subtype.ext ((map_eq_zero_iff _ (algebraMap K L).injective).1 h1)
    rw [h2]; exact P.zero_mem
  obtain ⟨Q, -, hQ, hQc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P ⊥ hIP
  have hmemQ : ∀ a : A, φ a ∈ Q ↔ a ∈ P := fun a => by
    rw [← hQc]; exact Iff.rfl
  have hhQ : (⟨algebraMap K L h, algebraMap_mem_integralClosureIn A ⟨h, hhA⟩⟩ : integralClosureIn k A L) ∉ Q := by
    intro hq
    have : (⟨h, hhA⟩ : A) ∈ P := (hmemQ _).1 hq
    exact not_mem_prime_of_inv_mem_localizationSet hP ⟨h, hhA⟩ (hOXP ▸ hhi) hh0 this
  obtain ⟨hmem, -⟩ := resolutionIsoOverSmoothLocus R hR k L (integralClosureIn k A L) hDt hF hI Q hQ ⟨_, hhQ, hsm⟩
    (localizationAt (integralClosureIn k A L) Q) (localizationSet_eq_localizationAt hQ).symm
  refine ⟨_, hmem, ?_⟩
  have hS := comap_localizationAt_integralClosureIn_mem_spec (L := L) hA.1 hA.2.1 hA.2.2.1 Q hQ
  have hAS : A ≤ comapBaseField k K (localizationAt (integralClosureIn k A L) Q) := Localizations.le_of_mem_spec hS
  obtain ⟨p, hp, hpc, hSeq, -⟩ := hb.atPrime hAS hS
  have hpP : p = P := by
    ext a
    rw [hpc a, isUnitIn_comap_iff_algebraMap]
    exact (Localizations.mem_iff_not_isUnitIn_localizationAt hQ (φ a)).symm.trans (hmemQ a)
  rw [hSeq, hpP]
  exact SetLike.coe_injective ((localizationSet_eq_localizationAt hP).symm.trans hOXP.symm)

end Foliation.Curves.GaloisCharts
