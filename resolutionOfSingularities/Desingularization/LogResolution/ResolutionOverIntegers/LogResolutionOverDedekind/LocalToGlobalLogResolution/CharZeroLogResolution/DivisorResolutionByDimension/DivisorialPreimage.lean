import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.DivisorResolutionPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.SncBoundaryPrincipalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.SncOfNormalCrossingsPosition
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.NormalCrossingsPositionOfSnc
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.StrictTransformPrincipal
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.PrincipalTransformExistence
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.PrincipalTransformUniqueness
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.AdmissibleSequenceSmooth
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.AdmissibleSequenceCartier
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.SncComponentList
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.IrreducibleComponentList
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.IrreducibleComponentCartier
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.BoundarySupportTransform
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.DivisorResolutionByDimension.AdmissibleSequenceReindex
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalStrictNormalCrossings.NormalCrossingsOverMaximalIdeal
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.LocallyPrincipalBlowup.StrictLogResolution

namespace PrimeDivisorPreimage

theorem disjoint_primeCompl_of_le {A : Type u} [CommRing A] (p J : Ideal A) [p.IsPrime] (h : J ≤ p) : Disjoint (p.primeCompl : Set A) (J : Set A) := by
  rw [Set.disjoint_left]
  intro a ha haJ
  exact ha (h haJ)

theorem comap_map_eq_of_isPrime_le {A : Type u} (R : Type u) [CommRing A] [CommRing R] [Algebra A R] (p : Ideal A) [p.IsPrime]
    [IsLocalization.AtPrime R p] (J : Ideal A) (hJ : J.IsPrime) (h : J ≤ p) :
    (J.map (algebraMap A R)).comap (algebraMap A R) = J :=
  IsLocalization.under_map_of_isPrime_disjoint p.primeCompl R hJ (disjoint_primeCompl_of_le p J h)

theorem map_comap_eq {A : Type u} (R : Type u) [CommRing A] [CommRing R] [Algebra A R] (p : Ideal A) [p.IsPrime]
    [IsLocalization.AtPrime R p] (K : Ideal R) : (K.comap (algebraMap A R)).map (algebraMap A R) = K :=
  IsLocalization.map_under p.primeCompl R K

theorem map_eq_bot_of_map_eq_bot_of_le {A R S : Type u} [CommRing A] [CommRing R] [CommRing S] [Algebra A R] [Algebra A S] (p q : Ideal A) [p.IsPrime]
    [q.IsPrime] [IsLocalization.AtPrime R p] [IsLocalization.AtPrime S q] [IsDomain S] (J : Ideal A) (hJ : J.IsPrime)
    (hp : J ≤ p) (hq : J ≤ q) (h : J.map (algebraMap A R) = ⊥) : J.map (algebraMap A S) = ⊥ := by
  have hQ : ((⊥ : Ideal S).comap (algebraMap A S)).IsPrime := Ideal.comap_isPrime _ _
  have hQJ : (⊥ : Ideal S).comap (algebraMap A S) ≤ J := by
    have h1 : (⊥ : Ideal S).comap (algebraMap A S) ≤ (J.map (algebraMap A S)).comap (algebraMap A S) :=
      Ideal.comap_mono bot_le
    rwa [comap_map_eq_of_isPrime_le S q J hJ hq] at h1
  have h2 : ((⊥ : Ideal S).comap (algebraMap A S)).map (algebraMap A R) = ⊥ := by
    rw [eq_bot_iff, ← h]
    exact Ideal.map_mono hQJ
  have h3 := comap_map_eq_of_isPrime_le R p _ hQ (hQJ.trans hp)
  have h4 := comap_map_eq_of_isPrime_le R p J hJ hp
  rw [h2] at h3
  rw [h] at h4
  rw [← h4, h3]
  exact map_comap_eq S q ⊥

theorem eq_bot_or_eq_span_singleton_of_isPrime_le {S : Type u} [CommRing S] [IsLocalRing S] [IsNoetherianRing S] (z : S) (hz : ¬ IsUnit z)
    (Q : Ideal S) (hQ : Q.IsPrime) (hle : Q ≤ Ideal.span {z}) : Q = ⊥ ∨ Q = Ideal.span {z} := by
  by_cases hzQ : z ∈ Q
  · exact Or.inr (le_antisymm hle ((Ideal.span_singleton_le_iff_mem _).2 hzQ))
  · left
    refine Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (Ideal.span {z}) Q (IsNoetherian.noetherian Q) ?_ ?_
    · intro a ha
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 (hle ha)
      have hb : b ∈ Q := (hQ.mem_or_mem ha).resolve_right hzQ
      rw [mul_comm, smul_eq_mul]
      exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self z) hb
    · rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top, Ideal.span_singleton_le_iff_mem]
      exact (mem_maximalIdeal z).2 hz

theorem exists_map_eq_span_singleton_of_uniqueFactorizationMonoid {A R S : Type u} [CommRing A] [CommRing R] [CommRing S] [Algebra A R] [Algebra A S] (p q : Ideal A) [p.IsPrime]
    [q.IsPrime] [IsLocalization.AtPrime R p] [IsLocalization.AtPrime S q] [IsDomain R] [UniqueFactorizationMonoid R]
    [IsDomain S] [IsNoetherianRing S] (I : Ideal A) (hI : I.IsPrime) (hp : I ≤ p) (hq : I ≤ q) (z : S) (hz : z ≠ 0)
    (hIz : I.map (algebraMap A S) = Ideal.span {z}) : ∃ π : R, π ≠ 0 ∧ I.map (algebraMap A R) = Ideal.span {π} := by
  have hloc : IsLocalRing S := IsLocalization.AtPrime.isLocalRing S q
  have hPS : (I.map (algebraMap A S)).IsPrime := IsLocalization.isPrime_of_isPrime_disjoint q.primeCompl S I hI (disjoint_primeCompl_of_le q I hq)
  have hPR : (I.map (algebraMap A R)).IsPrime := IsLocalization.isPrime_of_isPrime_disjoint p.primeCompl R I hI (disjoint_primeCompl_of_le p I hp)
  have hzu : ¬ IsUnit z := by
    intro hu
    apply hPS.ne_top
    rw [hIz]
    exact Ideal.span_singleton_eq_top.2 hu
  have hne : I.map (algebraMap A R) ≠ ⊥ := by
    intro h0
    have h1 := map_eq_bot_of_map_eq_bot_of_le (R := R) (S := S) p q I hI hp hq h0
    rw [hIz, Ideal.span_singleton_eq_bot] at h1
    exact hz h1
  obtain ⟨π, hπP, hπ⟩ := Ideal.IsPrime.exists_mem_prime_of_ne_bot hPR hne
  have hQpr : (Ideal.span {π}).IsPrime := (Ideal.span_singleton_prime hπ.ne_zero).2 hπ
  have hQ : ((Ideal.span {π}).comap (algebraMap A R)).IsPrime := Ideal.comap_isPrime _ _
  have hQI : (Ideal.span {π}).comap (algebraMap A R) ≤ I := by
    have h1 : (Ideal.span {π}).comap (algebraMap A R) ≤ (I.map (algebraMap A R)).comap (algebraMap A R) :=
      Ideal.comap_mono ((Ideal.span_singleton_le_iff_mem _).2 hπP)
    rwa [comap_map_eq_of_isPrime_le R p I hI hp] at h1
  have hQR : ((Ideal.span {π}).comap (algebraMap A R)).map (algebraMap A R) = Ideal.span {π} :=
    map_comap_eq R p _
  have hQS : (((Ideal.span {π}).comap (algebraMap A R)).map (algebraMap A S)).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint q.primeCompl S _ hQ (disjoint_primeCompl_of_le q _ (hQI.trans hq))
  have hle : ((Ideal.span {π}).comap (algebraMap A R)).map (algebraMap A S) ≤ Ideal.span {z} := by
    rw [← hIz]
    exact Ideal.map_mono hQI
  refine ⟨π, hπ.ne_zero, ?_⟩
  rcases eq_bot_or_eq_span_singleton_of_isPrime_le z hzu _ hQS hle with h0 | h1
  · exfalso
    have h2 := map_eq_bot_of_map_eq_bot_of_le (R := S) (S := R) q p _ hQ (hQI.trans hq) (hQI.trans hp) h0
    rw [hQR, Ideal.span_singleton_eq_bot] at h2
    exact hπ.ne_zero h2
  · have h3 := comap_map_eq_of_isPrime_le S q _ hQ (hQI.trans hq)
    have h4 := comap_map_eq_of_isPrime_le S q I hI hq
    rw [h1, ← hIz, h4] at h3
    rw [h3, hQR]

theorem vanishingIdeal_ideal_isPrime_of_isIrreducible {X : Scheme.{u}} (T : TopologicalSpace.Closeds X) (hT : IsIrreducible (T : Set X)) (U : X.affineOpens) (x : X)
    (hxU : x ∈ U.1) (hxT : x ∈ T) : ((Scheme.IdealSheafData.vanishingIdeal T).ideal U).IsPrime := by
  rw [Scheme.IdealSheafData.vanishingIdeal_ideal]
  have hne : ((T : Set X) ∩ Set.range U.2.fromSpec).Nonempty := by
    rw [U.2.range_fromSpec]
    exact ⟨x, hxT, hxU⟩
  have hoi : IsOpenImmersion U.2.fromSpec := U.2.isOpenImmersion_fromSpec
  exact PrimeSpectrum.isIrreducible_iff_vanishingIdeal_isPrime.1 (hT.preimage U.2.fromSpec.isOpenEmbedding hne)

theorem vanishingIdeal_ideal_le_primeIdealOf {X : Scheme.{u}} (T : TopologicalSpace.Closeds X) (U : X.affineOpens) (x : X) (hxU : x ∈ U.1) (hxT : x ∈ T) :
    (Scheme.IdealSheafData.vanishingIdeal T).ideal U ≤ (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal := by
  rw [Scheme.IdealSheafData.vanishingIdeal_ideal]
  intro a ha
  refine (PrimeSpectrum.mem_vanishingIdeal _ _).1 ha _ ?_
  show U.2.fromSpec (U.2.primeIdealOf ⟨x, hxU⟩) ∈ (T : Set X)
  rw [U.2.fromSpec_primeIdealOf ⟨x, hxU⟩]
  exact hxT

theorem isRegularLocalRing_stalk_of_smooth {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p] (x : X) :
    IsRegularLocalRing (X.presheaf.stalk x) := by
  have hk : IsRegularLocalRing ((Spec (CommRingCat.of k)).presheaf.stalk (p x)) :=
    IsRegularLocalRing.of_ringEquiv (Spec.stalkIso (CommRingCat.of k) (p x)).commRingCatIsoToRingEquiv.symm
  exact Desingularization.LogResolution.ExistenceOfResolution.SmoothIsRegular.isRegularLocalRing_stalk_of_mem_smoothLocus p x (by rw [p.smoothLocus_eq_top]; trivial) hk

theorem vanishingIdeal_isLocallyGeneratedByNonZeroDivisor_of_not_subset {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p] [LocallyOfFiniteType p]
    (Bd N : Set X) (hN : IsClosed N) (hs : ∀ x, x ∉ N → IsSimpleNormalCrossingsAt X Bd x) {q : ℕ} (V : Fin q → TopologicalSpace.Closeds X)
    (hV : IsIrreducibleComponentList Bd V) (j : Fin q) (hj : ¬ (V j : Set X) ⊆ N) :
    Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (Scheme.IdealSheafData.vanishingIdeal (V j)) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  refine (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.isInvertibleAt_iff_isEffectiveCartier X _).1 fun x => ?_
  by_cases hxV : x ∈ V j
  · obtain ⟨_, ⟨U0, hU0, rfl⟩, hxU, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    let U : X.affineOpens := ⟨U0, hU0⟩
    obtain ⟨y0, hy0V, hy0N⟩ := Set.not_subset.1 hj
    obtain ⟨y, hyV, hyU, hyN⟩ := (hV.1 j).2 (U0 : Set X) Nᶜ U0.isOpen hN.isOpen_compl ⟨x, hxV, hxU⟩ ⟨y0, hy0V, hy0N⟩
    obtain ⟨hregy, m, z, S, hspan, hdim, hD⟩ := hs y hyN
    have hz : Desingularization.LogResolution.CharZeroEmbeddedResolution.IsRegularParameterSystem (X.presheaf.stalk y) m z := ⟨hspan, hdim.symm⟩
    obtain ⟨kk, hkk⟩ := StalkVanishingIdeal.exists_stalkVanishingIdeal_eq_span_parameter hV hz hD j hyV
    have hzk : z kk ≠ 0 := (GlobalToLocalStrictNormalCrossings.prime_of_isRegularParameterSystem z hz kk).ne_zero
    have hreg : IsRegularLocalRing (X.presheaf.stalk x) := isRegularLocalRing_stalk_of_smooth p x
    obtain ⟨hdom, hufd⟩ := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.FiberSaturatedLogResolution.UniqueFactorizationRegularLocal.isDomain_and_uniqueFactorizationMonoid_of_isRegularLocalRing (X.presheaf.stalk x)
    obtain ⟨hdomy, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.FiberSaturatedLogResolution.UniqueFactorizationRegularLocal.isDomain_and_uniqueFactorizationMonoid_of_isRegularLocalRing (X.presheaf.stalk y)
    let _ : Algebra Γ(X, U.1) (X.presheaf.stalk x) := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x, hxU⟩
    let _ : Algebra Γ(X, U.1) (X.presheaf.stalk y) := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨y, hyU⟩
    have hlocx : IsLocalization.AtPrime (X.presheaf.stalk x) (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal :=
      U.2.isLocalization_stalk ⟨x, hxU⟩
    have hlocy : IsLocalization.AtPrime (X.presheaf.stalk y) (U.2.primeIdealOf ⟨y, hyU⟩).asIdeal :=
      U.2.isLocalization_stalk ⟨y, hyU⟩
    have hJ : ((Scheme.IdealSheafData.vanishingIdeal (V j)).ideal U).map (algebraMap Γ(X, U.1) (X.presheaf.stalk y)) =
        Ideal.span {z kk} := by
      rw [← hkk]
      show _ = stalkIdeal (Scheme.IdealSheafData.vanishingIdeal (V j)) y
      rw [Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.InvertibleIdealPullback.stalkIdeal_eq_map_germ _ y U hyU]
      rfl
    obtain ⟨π, hπ, hIπ⟩ := exists_map_eq_span_singleton_of_uniqueFactorizationMonoid (R := X.presheaf.stalk x) (S := X.presheaf.stalk y) (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal
      (U.2.primeIdealOf ⟨y, hyU⟩).asIdeal _ (vanishingIdeal_ideal_isPrime_of_isIrreducible (V j) (hV.1 j) U x hxU hxV) (vanishingIdeal_ideal_le_primeIdealOf (V j) U x hxU hxV)
      (vanishingIdeal_ideal_le_primeIdealOf (V j) U y hyU hyV) (z kk) hzk hJ
    refine ⟨π, mem_nonZeroDivisors_of_ne_zero hπ, ?_⟩
    rw [Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.InvertibleIdealPullback.stalkIdeal_eq_map_germ _ x U hxU]
    exact hIπ
  · obtain ⟨_, ⟨U0, hU0, rfl⟩, hxU, hUV⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (show x ∈ (V j : Set X)ᶜ from hxV) (V j).isClosed.isOpen_compl
    let U : X.affineOpens := ⟨U0, hU0⟩
    refine ⟨1, one_mem _, ?_⟩
    rw [Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.InvertibleIdealPullback.stalkIdeal_eq_map_germ _ x U hxU]
    have htop := ComponentCartierDivisor.vanishingIdeal_ideal_eq_top_of_subset_compl (V j) U hUV
    rw [htop, Ideal.map_top, Ideal.span_singleton_one]

theorem boundarySupport_union_preimage_eq_of_isReachable {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) (Z S : Set X) {ι : Type}
    (s t : BlowupSequenceState X ι) (hs : boundarySupport s.M s.Ex ∪ s.π.base ⁻¹' Z = s.π.base ⁻¹' (S ∪ Z)) (h : IsReachableByAdmissibleBlowups p Z s t) :
    boundarySupport t.M t.Ex ∪ t.π.base ⁻¹' Z = t.π.base ⁻¹' (S ∪ Z) := by
  induction h with
  | refl => exact hs
  | @tail b c _ hbc ih =>
    obtain ⟨C, f, -, -, hC, hπ, hM, Ex', hE, hEx⟩ := hbc
    rw [hEx, BoundarySupportPreimage.boundarySupport_append_comap_eq_preimage_union f C b.M c.M b.Ex Ex' hM hE, hπ]
    have hcomp : ∀ x', (f ≫ b.π).base x' = b.π.base (f.base x') := fun x' => by simp
    ext x'
    have ihx := Set.ext_iff.1 ih (f.base x')
    simp only [Set.mem_union, Set.mem_preimage, hcomp] at ihx ⊢
    constructor
    · rintro ((h | h) | h)
      · exact ihx.1 (Or.inl h)
      · exact ihx.1 (Or.inr (hC h))
      · exact ihx.1 (Or.inr h)
    · intro h
      rcases ihx.2 h with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h

theorem isLocallyGeneratedByNonZeroDivisor_mul {W : Scheme.{u}} [IsLocallyNoetherian W] {A B : W.IdealSheafData} (hA : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor A)
    (hB : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor B) : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (A * B) := by
  refine (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.isInvertibleAt_iff_isEffectiveCartier W _).1 fun w => ?_
  obtain ⟨a, ha, hAa⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.isInvertibleAt_iff_isEffectiveCartier W A).2 hA w
  obtain ⟨b, hb, hBb⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.isInvertibleAt_iff_isEffectiveCartier W B).2 hB w
  refine ⟨a * b, mul_mem ha hb, ?_⟩
  rw [ElkikReduction.InvertibleStalkIdeal.stalkIdeal_mul, hAa, hBb, Ideal.span_singleton_mul_span_singleton]

theorem exists_isLocallyGeneratedByNonZeroDivisor_support_eq_union {W : Scheme.{u}} [IsLocallyNoetherian W] (L : List W.IdealSheafData)
    (hL : ∀ D ∈ L, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor D) :
    ∃ D : W.IdealSheafData, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor D ∧
      ∀ w, w ∈ (D.support : Set W) ↔ ∃ D' ∈ L, w ∈ (D'.support : Set W) := by
  induction L with
  | nil => exact ⟨⊤, Desingularization.Blowup.isLocallyGeneratedByNonZeroDivisor_top W, fun w => by simp⟩
  | cons A L ih =>
    obtain ⟨D, hD, hs⟩ := ih (fun D' h => hL D' (List.mem_cons_of_mem _ h))
    refine ⟨A * D, isLocallyGeneratedByNonZeroDivisor_mul (hL A List.mem_cons_self) hD, fun w => ?_⟩
    rw [Scheme.IdealSheafData.support_mul, TopologicalSpace.Closeds.coe_sup, Set.mem_union, hs w]
    simp only [List.mem_cons, exists_eq_or_imp]

theorem isSimpleNormalCrossingsBoundaryAt_of_isEmpty {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) [Smooth p]
    (E : PEmpty.{1} → X.IdealSheafData) (x : X) : IsSimpleNormalCrossingsBoundaryAt E [] x := by
  have hreg : IsRegularLocalRing (X.presheaf.stalk x) := isRegularLocalRing_stalk_of_smooth p x
  obtain ⟨n, z, hz⟩ := MaximalIrreducibleSubsets.exists_isRegularParameterSystem (X.presheaf.stalk x)
  have htop : stalkIdeal (⊤ : X.IdealSheafData) x = ⊤ := by
    by_contra hne
    have h1 : x ∈ ((⊤ : X.IdealSheafData).support : Set X) := (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.memSupportIffStalkIdealNeTop X ⊤ x).2 hne
    rw [Scheme.IdealSheafData.support_top] at h1
    exact h1
  have hemp : ∀ j : PEmpty.{1} ⊕ Fin ([] : List X.IdealSheafData).length, False := by
    rintro (e | e)
    · exact e.elim
    · exact Fin.elim0 e
  refine ⟨hreg, n, z, fun _ => 0, fun j => (hemp j).elim, hz, ?_, fun j => (hemp j).elim, fun j => (hemp j).elim,
    fun j => (hemp j).elim, fun j => (hemp j).elim⟩
  rw [htop]
  simp

end PrimeDivisorPreimage

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction.PrimeDivisorPreimage in
theorem divisorialPreimage : DivisorialPreimage.{u} := by
  classical
  intro k _ _ X p _ _ _ Bd N hBd hint hN hNB hs
  have hXl : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have hXc : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  have hXn : IsNoetherian X := by constructor
  obtain ⟨q, V, hV⟩ := existsIrreducibleComponentList X Bd hBd
  let F : Fin q → X.IdealSheafData := fun j =>
    if (V j : Set X) ⊆ N then ⊤ else Scheme.IdealSheafData.vanishingIdeal (V j)
  have hF : ∀ j, Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (F j) := by
    intro j
    by_cases hj : (V j : Set X) ⊆ N
    · simp only [F, if_pos hj]
      exact Desingularization.Blowup.isLocallyGeneratedByNonZeroDivisor_top X
    · simp only [F, if_neg hj]
      exact vanishingIdeal_isLocallyGeneratedByNonZeroDivisor_of_not_subset p Bd N hN hs V hV j hj
  let I : X.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal ⟨N, hN⟩
  have hI : (I.support : Set X) = N := Scheme.IdealSheafData.coe_support_vanishingIdeal _
  have hIint : interior (I.support : Set X) = ∅ := by
    rw [hI, ← Set.subset_empty_iff, ← hint]
    exact interior_mono hNB
  obtain ⟨t, ht, -, -, hpre, -⟩ := principalizationWithSncBoundary_of_principalTransform snc_of_isSimpleNormalCrossingsPosition isSimpleNormalCrossingsPositionOfSnc strictTransform_isPrincipalTransform existsPrincipalTransform principalTransformUnique admissibleSequenceSmooth k X p I hIint PEmpty.{1}
    (fun e => PEmpty.elim e) (fun e => PEmpty.elim e) (isSimpleNormalCrossingsBoundaryAt_of_isEmpty p _) (Fin q) F hF
  rw [hI] at ht hpre
  obtain ⟨hsm, hlf, hqc, -⟩ := admissibleSequenceSmooth k X p N _ _ _ t ht
  have hWl : IsLocallyNoetherian t.W := LocallyOfFiniteType.isLocallyNoetherian (t.π ≫ p)
  obtain ⟨hcM, hcE⟩ := admissibleSequenceIsEffectiveCartier_of_smooth admissibleSequenceSmooth k X p N _ _ _ t ht
    (by rintro (e | j); exacts [e.elim, hF j]) (by intro D hD; simp at hD)
  have hS : boundarySupport (Sum.elim (fun e : PEmpty.{1} => PEmpty.elim e) F) [] ∪ N = Bd := by
    ext x
    rw [Set.mem_union, BoundarySupportPreimage.mem_boundarySupport_iff]
    constructor
    · rintro ((⟨e | j, hx⟩ | ⟨D, hD, -⟩) | hx)
      · exact e.elim
      · rw [← hV.2.1]
        by_cases hj : (V j : Set X) ⊆ N
        · simp [F, if_pos hj] at hx
        · simp only [Sum.elim_inr, F, if_neg hj, Scheme.IdealSheafData.coe_support_vanishingIdeal] at hx
          exact Set.mem_iUnion.2 ⟨j, hx⟩
      · simp at hD
      · exact hNB hx
    · intro hx
      rw [← hV.2.1] at hx
      obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hx
      by_cases hjN : (V j : Set X) ⊆ N
      · exact Or.inr (hjN hj)
      · refine Or.inl (Or.inl ⟨Sum.inr j, ?_⟩)
        simp only [Sum.elim_inr, F, if_neg hjN, Scheme.IdealSheafData.coe_support_vanishingIdeal]
        exact hj
  have h1 := boundarySupport_union_preimage_eq_of_isReachable p N (boundarySupport (Sum.elim (fun e : PEmpty.{1} => PEmpty.elim e) F) []) _ t
    (by simp only [BlowupSequenceState.initial, Scheme.Hom.id_base]; rfl) ht
  rw [hS] at h1
  have h2 : t.π.base ⁻¹' N ⊆ boundarySupport t.M t.Ex := by
    rw [hpre]
    exact Set.subset_union_right
  rw [Set.union_eq_left.2 h2] at h1
  obtain ⟨D, hD, hDs⟩ := exists_isLocallyGeneratedByNonZeroDivisor_support_eq_union (List.ofFn (fun j : Fin q => t.M (Sum.inr j)) ++ t.Ex) (by
    intro D' hD'
    rcases List.mem_append.1 hD' with h | h
    · obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 h
      exact hcM _
    · exact hcE D' h)
  refine ⟨⟨t.W, t.π, fun e => PEmpty.elim e, t.Ex⟩, ?_, D, hD, ?_⟩
  · have h3 := admissibleSequenceReindex k X p N _ PEmpty.{1} (fun e => PEmpty.elim e) _ _ t ht
    have e1 : (Sum.elim (fun e : PEmpty.{1} => PEmpty.elim e) F) ∘ (fun e : PEmpty.{1} => PEmpty.elim e) =
        (fun e : PEmpty.{1} => PEmpty.elim e) := funext fun e => e.elim
    have e2 : t.M ∘ (fun e : PEmpty.{1} => PEmpty.elim e) = (fun e : PEmpty.{1} => PEmpty.elim e) := funext fun e => e.elim
    rw [e1, e2] at h3
    exact h3
  · show (D.support : Set t.W) = t.π.base ⁻¹' Bd
    rw [← h1]
    ext w
    rw [hDs w, BoundarySupportPreimage.mem_boundarySupport_iff]
    constructor
    · rintro ⟨D', hD', hw⟩
      rcases List.mem_append.1 hD' with h | h
      · obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 h
        exact Or.inl ⟨_, hw⟩
      · exact Or.inr ⟨D', h, hw⟩
    · rintro (⟨e | j, hw⟩ | ⟨D', h, hw⟩)
      · exact e.elim
      · exact ⟨_, List.mem_append_left _ ((List.mem_ofFn' _ _).2 ⟨j, rfl⟩), hw⟩
      · exact ⟨D', List.mem_append_right _ h, hw⟩

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction
