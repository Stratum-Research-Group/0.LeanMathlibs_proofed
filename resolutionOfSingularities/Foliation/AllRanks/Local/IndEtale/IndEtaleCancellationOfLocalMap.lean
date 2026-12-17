import Foliation.AllRanks.Local.IndEtale.IndEtaleCancellationStatement
import Foliation.Compat.Families.IntegralElementsEtale
import Foliation.Algebra.EssentiallyEtaleBasic

universe u

namespace Foliation.AllRanks.Local.IndEtale

open Algebra IsLocalRing
open scoped TensorProduct

section Core

variable {A E B : Type*} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [CommRing E] [Algebra A E]
  [Algebra.Etale A E] [CommRing B] [IsDomain B] [Algebra A B]

theorem exists_idem_of_etale (hinj : Function.Injective (algebraMap A B)) (χ : E →ₐ[A] B) :
    ∃ e : E, χ e = 1 ∧ ∀ y : E, χ y = 0 → e * y = 0 := by
  classical
  let K := FractionRing A
  let L := FractionRing B
  have hBL : Function.Injective (algebraMap B L) := IsFractionRing.injective B L
  have hAL : Function.Injective (algebraMap A L) := by
    rw [IsScalarTower.algebraMap_eq A B L]; exact hBL.comp hinj
  let φ : K →ₐ[A] L := IsFractionRing.liftAlgHom (g := Algebra.ofId A L) hAL
  let ψ : E →ₐ[A] L := (IsScalarTower.toAlgHom A B L).comp χ
  let χT : K ⊗[A] E →ₐ[A] L := Algebra.TensorProduct.lift φ ψ (fun _ _ => Commute.all _ _)
  have hχT : ∀ y : E, χT (1 ⊗ₜ y) = algebraMap B L (χ y) := by
    intro y; simp [χT, ψ]
  have : IsReduced (K ⊗[A] E) := Algebra.FormallyUnramified.isReduced_of_field K (K ⊗[A] E)
  have : Module.Finite K (K ⊗[A] E) := Algebra.FormallyUnramified.finite_of_free K (K ⊗[A] E)
  have : IsArtinianRing (K ⊗[A] E) := isArtinian_of_tower K inferInstance
  set I := RingHom.ker χT.toRingHom with hI
  have : I.IsPrime := RingHom.ker_isPrime _
  have hmax : I.IsMaximal := IsArtinianRing.isMaximal_of_isPrime I
  let Φ := IsArtinianRing.equivPi (K ⊗[A] E)
  let m : MaximalSpectrum (K ⊗[A] E) := ⟨I, hmax⟩
  let ε := Φ.symm (Pi.single m 1)
  have hΦε : Φ ε = Pi.single m 1 := by simp [ε]
  have hε1 : χT ε = 1 := by
    have h := congrFun hΦε m
    rw [IsArtinianRing.equivPi_apply, Pi.single_eq_same] at h
    have : ε - 1 ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, _root_.map_one]
      exact sub_eq_zero.mpr h
    rw [hI, RingHom.mem_ker] at this
    simpa [sub_eq_zero] using this
  have hε0 : ∀ u ∈ I, ε * u = 0 := by
    intro u hu
    apply Φ.injective
    rw [_root_.map_mul, map_zero, hΦε]
    funext n
    by_cases hn : n = m
    · subst hn
      simp only [Pi.mul_apply, Pi.single_eq_same, one_mul, Pi.zero_apply]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hu
    · simp [Pi.single_eq_of_ne hn]
  have hεε : ε * ε = ε := by
    apply Φ.injective
    rw [_root_.map_mul, hΦε]
    funext n
    by_cases hn : n = m
    · subst hn; simp only [Pi.mul_apply, Pi.single_eq_same, mul_one]
    · simp [Pi.single_eq_of_ne hn]
  have : Nontrivial E := χ.toRingHom.domain_nontrivial
  let iR : E →+* K ⊗[A] E := (Algebra.TensorProduct.includeRight : E →ₐ[A] K ⊗[A] E).toRingHom
  have hint : iR.IsIntegralElem ε := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.X, ?_, ?_⟩
    · exact Polynomial.monic_X_pow_sub (by rw [Polynomial.degree_X]; exact_mod_cast Nat.one_lt_two)
    · simp [Polynomial.eval₂_sub, pow_two, hεε]
  obtain ⟨e, he⟩ := Desingularization.SemistableReduction.BallFamilies.UnramifiedOverMonoidAlgebraGood.exists_eq_tmul_of_isIntegral_of_smooth (P := A) (B := E) ε hint

  have hincl : ∀ y : E, (1 : K) ⊗ₜ[A] y = 0 → y = 0 := by
    intro y hy
    have hr := Module.Flat.rTensor_preserves_injective_linearMap (M := E) (Algebra.linearMap A K)
      (IsFractionRing.injective A K)
    have h1 : (LinearMap.rTensor E (Algebra.linearMap A K)) ((1 : A) ⊗ₜ[A] y) = 0 := by
      simpa using hy
    have h2 : (1 : A) ⊗ₜ[A] y = 0 := hr (by rw [h1, map_zero])
    have := congrArg (TensorProduct.lid A E) h2
    simpa using this
  refine ⟨e, ?_, ?_⟩
  · apply hBL
    rw [← hχT, ← he, hε1, _root_.map_one]
  · intro y hy
    apply hincl
    have hyI : (1 : K) ⊗ₜ[A] y ∈ I := by
      rw [hI, RingHom.mem_ker]
      change χT (1 ⊗ₜ y) = 0
      rw [hχT, hy, map_zero]
    have h := hε0 _ hyI
    rw [he, Algebra.TensorProduct.tmul_mul_tmul, one_mul] at h
    exact h

end Core

section Loc

variable {A E B : Type*} [CommRing A] [CommRing E] [CommRing B] [Algebra A E] [Algebra A B]
  [IsLocalRing B]

abbrev comapMaxIdeal (χ : E →ₐ[A] B) : Ideal E := (maximalIdeal B).comap χ

lemma isUnit_of_mem_primeCompl_comapMaxIdeal (χ : E →ₐ[A] B) (s : (comapMaxIdeal χ).primeCompl) : IsUnit (χ s) :=
  notMem_maximalIdeal.mp s.2

noncomputable def localizationComapHom (χ : E →ₐ[A] B) : Localization.AtPrime (comapMaxIdeal χ) →ₐ[A] B :=
  IsLocalization.liftAlgHom (M := (comapMaxIdeal χ).primeCompl) (f := χ) (isUnit_of_mem_primeCompl_comapMaxIdeal χ)

lemma localizationComapHom_algebraMap (χ : E →ₐ[A] B) (x : E) :
    localizationComapHom χ (algebraMap E (Localization.AtPrime (comapMaxIdeal χ)) x) = χ x := by
  change (IsLocalization.lift (M := (comapMaxIdeal χ).primeCompl) (g := χ.toRingHom) (isUnit_of_mem_primeCompl_comapMaxIdeal χ))
    (algebraMap E _ x) = χ x
  rw [IsLocalization.lift_eq]
  rfl

lemma localizationComapHom_mk' (χ : E →ₐ[A] B) (x : E) (s : (comapMaxIdeal χ).primeCompl) :
    localizationComapHom χ (IsLocalization.mk' _ x s) * χ s = χ x := by
  have h := congrArg (localizationComapHom χ) (IsLocalization.mk'_spec (Localization.AtPrime (comapMaxIdeal χ)) x s)
  rwa [_root_.map_mul, localizationComapHom_algebraMap, localizationComapHom_algebraMap] at h

lemma mem_range_localizationComapHom (χ : E →ₐ[A] B) (x : E) : χ x ∈ (localizationComapHom χ).range :=
  (AlgHom.mem_range _).2 ⟨_, localizationComapHom_algebraMap χ x⟩

lemma localizationComapHom_injective (χ : E →ₐ[A] B) (he : ∃ e : E, χ e = 1 ∧ ∀ y : E, χ y = 0 → e * y = 0) :
    Function.Injective (localizationComapHom χ) := by
  obtain ⟨e, he1, he0⟩ := he
  have hep : e ∈ (comapMaxIdeal χ).primeCompl := by
    change e ∉ comapMaxIdeal χ
    rw [Ideal.mem_comap, he1]
    exact notMem_maximalIdeal.mpr isUnit_one
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  obtain ⟨⟨x, s⟩, hz'⟩ := IsLocalization.mk'_surjective (comapMaxIdeal χ).primeCompl z
  simp only at hz'
  subst hz'
  have h := localizationComapHom_mk' χ x s
  rw [hz, zero_mul] at h
  rw [IsLocalization.mk'_eq_zero_iff]
  exact ⟨⟨e, hep⟩, he0 x h.symm⟩

def IsClosedUnderUnitInverse (C : Subalgebra A B) : Prop := ∀ c ∈ C, IsUnit c → ∃ d ∈ C, c * d = 1

lemma isLocalHom_val_of_isClosedUnderUnitInverse {C : Subalgebra A B} (hC : IsClosedUnderUnitInverse C) : IsLocalHom C.val := by
  refine ⟨fun c hc => ?_⟩
  obtain ⟨d, hdC, hcd⟩ := hC c c.2 hc
  exact ⟨⟨c, ⟨d, hdC⟩, Subtype.ext hcd, Subtype.ext (by rw [mul_comm]; exact hcd)⟩, rfl⟩

lemma isClosedUnderUnitInverse_range_localizationComapHom (χ : E →ₐ[A] B) : IsClosedUnderUnitInverse (localizationComapHom χ).range := by
  intro c hc0 hc
  obtain ⟨z, rfl⟩ := (AlgHom.mem_range _).1 hc0
  obtain ⟨⟨x, s⟩, hz'⟩ := IsLocalization.mk'_surjective (comapMaxIdeal χ).primeCompl z
  simp only at hz'
  subst hz'
  have h := localizationComapHom_mk' χ x s
  have hx : IsUnit (χ x) := by
    rw [← h]; exact hc.mul (isUnit_of_mem_primeCompl_comapMaxIdeal χ s)
  have hxp : x ∈ (comapMaxIdeal χ).primeCompl := by
    change x ∉ comapMaxIdeal χ
    rw [Ideal.mem_comap]; exact notMem_maximalIdeal.mpr hx
  refine ⟨localizationComapHom χ (IsLocalization.mk' _ (s : E) ⟨x, hxp⟩), ⟨_, rfl⟩, ?_⟩
  rw [← _root_.map_mul, IsLocalization.mk'_mul_mk'_eq_one' _ _ hxp, _root_.map_one]

lemma range_localizationComapHom_le (χ : E →ₐ[A] B) {T : Subalgebra A B} (hT : IsClosedUnderUnitInverse T)
    (hχ : ∀ x : E, χ x ∈ T) : (localizationComapHom χ).range ≤ T := by
  intro c hc0
  obtain ⟨z, rfl⟩ := (AlgHom.mem_range _).1 hc0
  obtain ⟨⟨x, s⟩, hz'⟩ := IsLocalization.mk'_surjective (comapMaxIdeal χ).primeCompl z
  simp only at hz'
  subst hz'
  obtain ⟨d, hdT, hsd⟩ := hT _ (hχ s) (isUnit_of_mem_primeCompl_comapMaxIdeal χ s)
  have h := localizationComapHom_mk' χ x s
  have : localizationComapHom χ (IsLocalization.mk' _ x s) = χ x * d := by
    rw [← h, mul_assoc, hsd, mul_one]
  rw [this]
  exact T.mul_mem (hχ x) hdT

end Loc

lemma isLocalRing_of_localIndEtale {P R : Type*} [CommRing P] [CommRing R] [Algebra P R]
    (h : LocalIndEtale P R) : IsLocalRing R := by
  classical
  obtain ⟨-, ι, Rα, hdir, hcov, hα⟩ := h
  have hloc : ∀ i, IsLocalRing (Rα i) := by
    intro i
    obtain ⟨E, _, _, _, q, _, ⟨g⟩⟩ := (hα i).2
    have : Nontrivial (Rα i) := g.injective.nontrivial
    exact IsLocalRing.of_surjective' g.toRingEquiv.toRingHom g.surjective
  obtain ⟨i, -⟩ := hcov 0
  have := hloc i
  have : Nontrivial R := by
    refine ⟨⟨0, 1, fun h01 => ?_⟩⟩
    have : (0 : Rα i) = 1 := Subtype.ext h01
    exact zero_ne_one this
  refine IsLocalRing.of_nonunits_add fun a b ha hb => ?_
  obtain ⟨j, hj⟩ := exists_forall_mem_of_directed_subalgebras Rα hdir hcov {a, b}
  have haj : a ∈ Rα j := hj a (by simp)
  have hbj : b ∈ Rα j := hj b (by simp)
  have := (hα j).1
  intro hab
  have hu : IsUnit ((⟨a, haj⟩ : Rα j) + ⟨b, hbj⟩) :=
    (IsLocalHom.map_nonunit (f := (Rα j).val) _ hab)
  rcases (hloc j).isUnit_or_isUnit_of_isUnit_add hu with hu' | hu'
  · exact ha (hu'.map (Rα j).val)
  · exact hb (hu'.map (Rα j).val)

lemma exists_subalgebra_of_essentiallyEtale_member {P A B : Type u} [CommRing P] [CommRing A] [CommRing B] [Algebra P A] [Algebra P B]
    [Algebra A B] [IsScalarTower P A B] [IsDomain A] [IsIntegrallyClosed A] [IsDomain B] [IsLocalRing B]
    (hinj : Function.Injective (algebraMap A B)) (S : Subalgebra P B) (hS : EssentiallyEtale P S) :
    ∃ C : Subalgebra A B, EssentiallyEtale A C ∧ (∀ x ∈ S, x ∈ C) ∧ IsClosedUnderUnitInverse C ∧
      ∀ T : Subalgebra A B, (∀ x ∈ S, x ∈ T) → IsClosedUnderUnitInverse T → C ≤ T := by
  obtain ⟨E, _, _, hE, q, _, ⟨g⟩⟩ := hS
  let ψ : E →ₐ[P] B := S.val.comp (g.toAlgHom.comp (IsScalarTower.toAlgHom P E (Localization.AtPrime q)))
  have hψS : ∀ y : E, ψ y ∈ S := fun y => (g (algebraMap E _ y)).2
  let χ : A ⊗[P] E →ₐ[A] B := Algebra.TensorProduct.lift (Algebra.ofId A B) ψ (fun _ _ => Commute.all _ _)
  have hχ1 : ∀ y : E, χ (1 ⊗ₜ y) = ψ y := by intro y; simp [χ]
  have hinjC : Function.Injective (localizationComapHom χ) := localizationComapHom_injective χ (exists_idem_of_etale hinj χ)

  have hSC : ∀ x ∈ S, x ∈ (localizationComapHom χ).range := by
    intro x hx
    obtain ⟨⟨y, t⟩, hyt⟩ := IsLocalization.mk'_surjective q.primeCompl (g.symm ⟨x, hx⟩)
    have hspec := IsLocalization.mk'_spec (Localization.AtPrime q) y t
    simp only at hyt
    rw [hyt] at hspec
    have h1 : x * ψ t = ψ y := by
      have := congrArg (fun w => ((g w : S) : B)) hspec
      simpa [ψ] using this
    have htu : IsUnit (ψ t) := by
      have hu : IsUnit (algebraMap E (Localization.AtPrime q) t) := IsLocalization.map_units _ t
      exact (hu.map g).map S.val
    obtain ⟨d, hdC, htd⟩ := isClosedUnderUnitInverse_range_localizationComapHom χ (ψ t) (by rw [← hχ1]; exact mem_range_localizationComapHom χ _) htu
    have : x = ψ y * d := by rw [← h1, mul_assoc, htd, mul_one]
    rw [this]
    exact (localizationComapHom χ).range.mul_mem (by rw [← hχ1]; exact mem_range_localizationComapHom χ _) hdC
  refine ⟨(localizationComapHom χ).range, ⟨A ⊗[P] E, inferInstance, inferInstance, inferInstance, comapMaxIdeal χ, inferInstance,
    ⟨AlgEquiv.ofInjective _ hinjC⟩⟩, hSC, isClosedUnderUnitInverse_range_localizationComapHom χ, fun T hST hT => ?_⟩
  refine range_localizationComapHom_le χ hT fun z => ?_
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact T.zero_mem
  | tmul a y =>
    have : χ (a ⊗ₜ y) = algebraMap A B a * ψ y := by simp [χ]
    rw [this]
    exact T.mul_mem (T.algebraMap_mem a) (hST _ (hψS y))
  | add z w hz hw => rw [map_add]; exact T.add_mem hz hw

theorem indEtale_cancellation_general {P A B : Type u} [CommRing P] [CommRing A] [CommRing B] [Algebra P A] [Algebra P B]
    [Algebra A B] [IsScalarTower P A B] [IsDomain A] [IsIntegrallyClosed A] [IsDomain B]
    (hinj : Function.Injective (algebraMap A B)) (hB : LocalIndEtale P B)
    (hloc : IsLocalHom (algebraMap A B)) : LocalIndEtale A B := by
  have hBloc : IsLocalRing B := isLocalRing_of_localIndEtale hB
  obtain ⟨-, ι, Bα, hdir, hcov, hα⟩ := hB
  choose C hCe hSC hCinv hCmin using fun i => exists_subalgebra_of_essentiallyEtale_member (A := A) hinj (Bα i) (hα i).2
  refine ⟨hloc, ι, C, ?_, ?_, fun i => ⟨isLocalHom_val_of_isClosedUnderUnitInverse (hCinv i), hCe i⟩⟩
  · intro i j
    obtain ⟨k, hik, hjk⟩ := hdir i j
    exact ⟨k, hCmin i (C k) (fun x hx => hSC k x (hik hx)) (hCinv k),
      hCmin j (C k) (fun x hx => hSC k x (hjk hx)) (hCinv k)⟩
  · intro r
    obtain ⟨i, hi⟩ := hcov r
    exact ⟨i, hSC i r hi⟩

theorem indEtaleCancellationLocal : IndEtaleCancellationLocal.{u} := by
  intro P A B _ _ _ _ _ _ _ _ _ _ _ hinj _hA hB hloc
  exact indEtale_cancellation_general hinj hB hloc

theorem indEtale_cancellation_subalgebra {k E : Type u} [CommRing k] [CommRing E] [IsDomain E] [Algebra k E] {P S T : Subalgebra k E}
    (hPS : P ≤ S) (hST : S ≤ T) [IsIntegrallyClosed S]
    (hT : letI := (Subalgebra.inclusion (hPS.trans hST)).toRingHom.toAlgebra; LocalIndEtale P T)
    (hloc : letI := (Subalgebra.inclusion hST).toRingHom.toAlgebra; IsLocalHom (algebraMap S T)) :
    letI := (Subalgebra.inclusion hST).toRingHom.toAlgebra; LocalIndEtale S T := by
  letI : Algebra P S := (Subalgebra.inclusion hPS).toRingHom.toAlgebra
  letI : Algebra P T := (Subalgebra.inclusion (hPS.trans hST)).toRingHom.toAlgebra
  letI : Algebra S T := (Subalgebra.inclusion hST).toRingHom.toAlgebra
  have : IsScalarTower P S T := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact indEtale_cancellation_general (Subalgebra.inclusion_injective hST) hT hloc

end Foliation.AllRanks.Local.IndEtale
