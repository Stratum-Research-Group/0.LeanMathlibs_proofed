import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.NormalCrossingsBlowupDefs
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.StrictNormalCrossingsSpreading.UnitMulMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.DerivativeIdeal.IdealSheafOrder
open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution

namespace GlobalToLocalStrictNormalCrossings

theorem stalkIdeal_eq_stalkIdeal {X : Scheme.{u}} (I : X.IdealSheafData) (x : X) :
    stalkIdeal I x = Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal I x := by
  unfold stalkIdeal Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal
  exact iSup_subtype'

theorem prime_of_isRegularParameterSystem {R : Type*} [CommRing R] [IsRegularLocalRing R] {n : ℕ} (r : Fin n → R)
    (h : Desingularization.LogResolution.CharZeroEmbeddedResolution.IsRegularParameterSystem R n r) (k : Fin n) : Prime (r k) := by
  have hm : r k ∈ IsLocalRing.maximalIdeal R := h.1 ▸ Ideal.subset_span ⟨k, rfl⟩
  refine Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.PrimeCoordinateFactorization.prime_of_mem_maximalIdeal_of_notMem_sq hm ?_
  intro hsq
  have hI := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.OpennessOfStrictNormalCrossingsLocus.linearIndependentCotangent_of_isRegularParameterSystem r h
  have h1 := hI.2 (Pi.single k 1) (by
    rw [Finset.sum_eq_single k]
    · simpa using hsq
    · intro b _ hb
      simp [hb]
    · simp) k
  simp at h1

theorem map_isPrime_and_comap_map_eq_of_le {A R : Type*} [CommRing A] [CommRing R] [Algebra A R] (p : Ideal A) [p.IsPrime]
    [IsLocalization.AtPrime R p] {P : Ideal A} (hP : P.IsPrime) (hPp : P ≤ p) :
    (Ideal.map (algebraMap A R) P).IsPrime ∧
      (Ideal.map (algebraMap A R) P).comap (algebraMap A R) = P := by
  have hd : Disjoint (p.primeCompl : Set A) P :=
    Set.disjoint_left.mpr fun a ha hP' => ha (hPp hP')
  exact ⟨IsLocalization.isPrime_of_isPrime_disjoint p.primeCompl R P hP hd,
    IsLocalization.under_map_of_isPrime_disjoint p.primeCompl R hP hd⟩

theorem exists_superset_maximal_isIrreducible_subset {Y : Type*} [TopologicalSpace Y] {B S : Set Y} (hS : IsIrreducible S)
    (hSB : S ⊆ B) : ∃ C, S ⊆ C ∧ Maximal (fun C' : Set Y => IsIrreducible C' ∧ C' ⊆ B) C := by
  obtain ⟨m, hsm, hm⟩ := zorn_subset_nonempty {t : Set Y | IsPreirreducible t ∧ t ⊆ B}
    (fun c hc hcc _ => ⟨⋃₀ c, ⟨fun u v hu hv ⟨y, hy, hyu⟩ ⟨z, hz, hzv⟩ => by
        obtain ⟨p, hpc, hyp⟩ := Set.mem_sUnion.1 hy
        obtain ⟨q, hqc, hzq⟩ := Set.mem_sUnion.1 hz
        rcases hcc.total hpc hqc with hpq | hqp
        · obtain ⟨w, hwq, hwuv⟩ := (hc hqc).1 u v hu hv ⟨y, hpq hyp, hyu⟩ ⟨z, hzq, hzv⟩
          exact ⟨w, Set.mem_sUnion_of_mem hwq hqc, hwuv⟩
        · obtain ⟨w, hwp, hwuv⟩ := (hc hpc).1 u v hu hv ⟨y, hyp, hyu⟩ ⟨z, hqp hzq, hzv⟩
          exact ⟨w, Set.mem_sUnion_of_mem hwp hpc, hwuv⟩,
      Set.sUnion_subset fun t ht => (hc ht).2⟩, fun t ht => Set.subset_sUnion_of_mem ht⟩)
    S ⟨hS.2, hSB⟩
  exact ⟨m, hsm, ⟨⟨hS.1.mono hsm, hm.1.1⟩, hm.1.2⟩, fun y hy hmy => hm.2 ⟨hy.1.2, hy.2⟩ hmy⟩

theorem fromSpec_primeIdealOf {X : Scheme.{u}} (U : X.affineOpens) {z : X} (hz : z ∈ U.1) :
    U.2.fromSpec (U.2.primeIdealOf ⟨z, hz⟩) = z :=
  U.2.fromSpec_primeIdealOf ⟨z, hz⟩

open Scheme.IdealSheafData in
theorem vanishingIdeal_fromSpec_preimage_isPrime_le_of_isIrreducible {X : Scheme.{u}} (U : X.affineOpens) (x : X) (hxU : x ∈ U.1) (Z : Closeds X)
    (hZ : IsIrreducible (Z : Set X)) (hx : x ∈ Z) :
    (PrimeSpectrum.vanishingIdeal (U.2.fromSpec ⁻¹' (Z : Set X))).IsPrime ∧
      PrimeSpectrum.vanishingIdeal (U.2.fromSpec ⁻¹' (Z : Set X)) ≤ (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal ∧
      (∀ s : PrimeSpectrum Γ(X, U.1), U.2.fromSpec s ∈ (Z : Set X) ↔
        PrimeSpectrum.vanishingIdeal (U.2.fromSpec ⁻¹' (Z : Set X)) ≤ s.asIdeal) ∧
      (Z : Set X) ⊆ closure ((Z : Set X) ∩ U.1) := by
  have hpx : U.2.primeIdealOf ⟨x, hxU⟩ ∈ U.2.fromSpec ⁻¹' (Z : Set X) := by
    change U.2.fromSpec (U.2.primeIdealOf ⟨x, hxU⟩) ∈ (Z : Set X)
    rw [fromSpec_primeIdealOf U hxU]
    exact hx
  haveI := U.2.isOpenImmersion_fromSpec
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply PrimeSpectrum.isIrreducible_iff_vanishingIdeal_isPrime.mp
    exact hZ.preimage U.2.fromSpec.isOpenEmbedding ⟨_, hpx, ⟨_, rfl⟩⟩
  · intro a ha
    exact (PrimeSpectrum.mem_vanishingIdeal _ _).mp ha _ hpx
  · intro s
    constructor
    · intro hs a ha
      exact (PrimeSpectrum.mem_vanishingIdeal _ _).mp ha s hs
    · intro hs
      have hcl : IsClosed (U.2.fromSpec ⁻¹' (Z : Set X)) := Z.2.preimage U.2.fromSpec.continuous
      have hcl' : @IsClosed (PrimeSpectrum Γ(X, U.1)) _ (U.2.fromSpec ⁻¹' (Z : Set X)) := hcl
      have h0 := PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure (U.2.fromSpec ⁻¹' (Z : Set X))
      rw [hcl'.closure_eq] at h0
      have hsz : s ∈ PrimeSpectrum.zeroLocus
          (PrimeSpectrum.vanishingIdeal (U.2.fromSpec ⁻¹' (Z : Set X)) : Set Γ(X, U.1)) :=
        (PrimeSpectrum.mem_zeroLocus _ _).mpr hs
      rw [h0] at hsz
      exact hsz
  · exact subset_closure_inter_of_isPreirreducible_of_isOpen hZ.2 U.1.isOpen ⟨x, hx, hxU⟩

end GlobalToLocalStrictNormalCrossings

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.GlobalToLocalStrictNormalCrossings

open Scheme.IdealSheafData in
theorem normalCrossingsFamilyAtOfNormalCrossingsAt : NormalCrossingsFamilyAtOfNormalCrossingsAt.{u} := by
  intro X _ B q L hirr hnest hsub x hsnc hcomp
  obtain ⟨hreg, U, hxU, n, f, J, hrsop, hBU⟩ := hsnc
  refine ⟨hreg, ?_⟩
  letI : Algebra Γ(X, U.1) (X.presheaf.stalk x) := X.presheaf.algebra_section_stalk ⟨x, hxU⟩
  haveI : IsLocalization.AtPrime (X.presheaf.stalk x) (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal :=
    U.2.isLocalization_stalk ⟨x, hxU⟩
  have hstalk : ∀ Z : Closeds X, stalkIdeal (vanishingIdeal Z) x =
      Ideal.map (algebraMap Γ(X, U.1) (X.presheaf.stalk x))
        (PrimeSpectrum.vanishingIdeal (U.2.fromSpec ⁻¹' (Z : Set X))) := by
    intro Z
    rw [stalkIdeal_eq_stalkIdeal, Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal_eq_map_germ _ x U hxU, vanishingIdeal_ideal]
    rfl
  have hmax : ∀ i, x ∈ L i →
      Maximal (fun C' : Set X => IsIrreducible C' ∧ C' ⊆ (B : Set X)) (L i : Set X) := by
    intro i hx
    obtain ⟨C, hLC, hC⟩ := exists_superset_maximal_isIrreducible_subset (hirr i) (hsub i)
    obtain ⟨j, hj⟩ := hcomp C hC (hLC hx)
    have hij : i = j := hnest i j (by rw [hj]; exact hLC)
    subst hij
    rw [hj]
    exact hC
  have key : ∀ i, x ∈ L i → ∃ k ∈ J, stalkIdeal (vanishingIdeal (L i)) x =
      Ideal.span {X.presheaf.germ U.1 x hxU (f k)} := by
    intro i hx
    obtain ⟨hPi, hPp, hzl, hdense⟩ := vanishingIdeal_fromSpec_preimage_isPrime_le_of_isIrreducible U x hxU (L i) (hirr i) hx
    obtain ⟨hQ, hcQ⟩ := map_isPrime_and_comap_map_eq_of_le (R := X.presheaf.stalk x) _ hPi hPp
    have hg : (∏ k ∈ J, f k) ∈ PrimeSpectrum.vanishingIdeal (U.2.fromSpec ⁻¹' (L i : Set X)) := by
      have h1 : (∏ k ∈ J, f k) ∈ (vanishingIdeal B).ideal U := by
        rw [hBU]
        exact Ideal.subset_span rfl
      rw [vanishingIdeal_ideal] at h1
      exact PrimeSpectrum.vanishingIdeal_anti_mono (Set.preimage_mono (hsub i)) h1
    have hgQ : ∏ k ∈ J, algebraMap Γ(X, U.1) (X.presheaf.stalk x) (f k) ∈
        Ideal.map (algebraMap Γ(X, U.1) (X.presheaf.stalk x))
          (PrimeSpectrum.vanishingIdeal (U.2.fromSpec ⁻¹' (L i : Set X))) := by
      rw [← map_prod]
      exact Ideal.mem_map_of_mem _ hg
    obtain ⟨k, hkJ, hkQ⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hQ)).mp hgQ
    refine ⟨k, hkJ, ?_⟩
    haveI := hreg
    have hr : X.presheaf.germ U.1 x hxU (f k) = algebraMap Γ(X, U.1) (X.presheaf.stalk x) (f k) := rfl
    have hpr := prime_of_isRegularParameterSystem _ hrsop k
    simp only [hr] at hpr
    have hQ' : (Ideal.span {algebraMap Γ(X, U.1) (X.presheaf.stalk x) (f k)}).IsPrime :=
      (Ideal.span_singleton_prime hpr.ne_zero).mpr hpr
    rw [hr]
    set Q' := Ideal.span {algebraMap Γ(X, U.1) (X.presheaf.stalk x) (f k)} with hQ'def
    set P' := Q'.comap (algebraMap Γ(X, U.1) (X.presheaf.stalk x)) with hP'def
    have hP' : P'.IsPrime := Ideal.comap_isPrime _ _
    have hP'le : P' ≤ PrimeSpectrum.vanishingIdeal (U.2.fromSpec ⁻¹' (L i : Set X)) := by
      rw [← hcQ]
      exact Ideal.comap_mono ((Ideal.span_singleton_le_iff_mem _).mpr hkQ)
    have hfk : f k ∈ P' := Ideal.mem_comap.mpr (Ideal.subset_span rfl)
    have hgP' : (∏ k ∈ J, f k) ∈ P' := by
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem f hkJ
      rw [hc]
      exact P'.mul_mem_right c hfk
    let y0 : PrimeSpectrum Γ(X, U.1) := ⟨P', hP'⟩
    have hy0B : U.2.fromSpec y0 ∈ (B : Set X) := by
      have hT : IsClosed (U.2.fromSpec ⁻¹' (B : Set X)) := B.2.preimage U.2.fromSpec.continuous
      have hy : y0 ∈ PrimeSpectrum.zeroLocus
          (PrimeSpectrum.vanishingIdeal (U.2.fromSpec ⁻¹' (B : Set X)) : Set Γ(X, U.1)) := by
        intro a ha
        have ha' : a ∈ (vanishingIdeal B).ideal U := by
          rw [vanishingIdeal_ideal]
          exact ha
        rw [hBU, Ideal.mem_span_singleton] at ha'
        obtain ⟨c, rfl⟩ := ha'
        exact P'.mul_mem_right c hgP'
      have hT' : @IsClosed (PrimeSpectrum Γ(X, U.1)) _ (U.2.fromSpec ⁻¹' (B : Set X)) := hT
      rw [PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, hT'.closure_eq] at hy
      exact hy
    have hCirr : IsIrreducible (closure ({U.2.fromSpec y0} : Set X)) := isIrreducible_singleton.closure
    have hCB : closure ({U.2.fromSpec y0} : Set X) ⊆ B :=
      closure_minimal (Set.singleton_subset_iff.mpr hy0B) B.2
    have hLC : (L i : Set X) ⊆ closure ({U.2.fromSpec y0} : Set X) := by
      refine hdense.trans (closure_minimal ?_ isClosed_closure)
      rintro z ⟨hzL, hzU⟩
      have hs := (hzl (U.2.primeIdealOf ⟨z, hzU⟩)).mp (by rw [fromSpec_primeIdealOf U hzU]; exact hzL)
      have hle' : y0 ≤ U.2.primeIdealOf ⟨z, hzU⟩ := fun a ha => hs (hP'le ha)
      have hm := specializes_iff_mem_closure.mp
        (((PrimeSpectrum.le_iff_specializes _ _).mp hle').map U.2.fromSpec.continuous)
      convert hm using 1
      exact (fromSpec_primeIdealOf U hzU).symm
    have hCL : closure ({U.2.fromSpec y0} : Set X) ⊆ L i := (hmax i hx).2 ⟨hCirr, hCB⟩ hLC
    have hVanishingLe : PrimeSpectrum.vanishingIdeal (U.2.fromSpec ⁻¹' (L i : Set X)) ≤ P' :=
      (hzl y0).mp (hCL (subset_closure rfl))
    rw [hstalk, le_antisymm hVanishingLe hP'le]
    exact IsLocalization.map_under (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl _ Q'
  have inj : ∀ i j, x ∈ L i → x ∈ L j →
      stalkIdeal (vanishingIdeal (L i)) x = stalkIdeal (vanishingIdeal (L j)) x → i = j := by
    intro i j hi hj h
    obtain ⟨hPi, hPpi, hzli, hdi⟩ := vanishingIdeal_fromSpec_preimage_isPrime_le_of_isIrreducible U x hxU (L i) (hirr i) hi
    obtain ⟨hPj, hPpj, hzlj, -⟩ := vanishingIdeal_fromSpec_preimage_isPrime_le_of_isIrreducible U x hxU (L j) (hirr j) hj
    rw [hstalk, hstalk] at h
    have hPe : PrimeSpectrum.vanishingIdeal (U.2.fromSpec ⁻¹' (L i : Set X)) =
        PrimeSpectrum.vanishingIdeal (U.2.fromSpec ⁻¹' (L j : Set X)) := by
      rw [← (map_isPrime_and_comap_map_eq_of_le (R := X.presheaf.stalk x) _ hPi hPpi).2, h,
        (map_isPrime_and_comap_map_eq_of_le (R := X.presheaf.stalk x) _ hPj hPpj).2]
    apply hnest i j
    refine hdi.trans (closure_minimal ?_ (L j).2)
    rintro z ⟨hzL, hzU⟩
    have hs := (hzli (U.2.primeIdealOf ⟨z, hzU⟩)).mp (by rw [fromSpec_primeIdealOf U hzU]; exact hzL)
    rw [hPe] at hs
    have ht := (hzlj (U.2.primeIdealOf ⟨z, hzU⟩)).mpr hs
    rwa [fromSpec_primeIdealOf U hzU] at ht
  choose! k hkJ hk using key
  refine ⟨n, fun m => X.presheaf.germ U.1 x hxU (f m), ⟨fun i => k i.1 i.2, ?_⟩, hrsop, fun i => hk i.1 i.2⟩
  intro a b hab
  apply Subtype.ext
  apply inj a.1 b.1 a.2 b.2
  simp only at hab
  rw [hk a.1 a.2, hk b.1 b.2, hab]

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution
