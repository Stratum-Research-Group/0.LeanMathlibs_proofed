import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.AdmissibleSequencePropositions
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.InvertibleIdealStalks.InvertibleAtComap
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalStrictNormalCrossings.NonNormalCrossingsLocusFiniteness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentFields.QuasiExcellentField
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.LocallyPrincipalBlowup.StrictLogResolution

namespace SncLocusOpen

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.OpennessOfStrictNormalCrossingsLocus Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction

theorem isRegularLocalRing_and_exists_generators_of_isSncIdealFamily {O : Type u} [CommRing O] [IsLocalRing O] {J : Type} (H : J → Ideal O) (hs : IsSncIdealFamily O ⊤ H) :
    IsRegularLocalRing O ∧ ∃ f0 : J → O, (∀ j, H j = Ideal.span {f0 j}) ∧
      ∀ T : Finset J, (∀ j ∈ T, ¬ IsUnit (f0 j)) → LinearIndependentCotangent (fun i : Fin T.card => f0 (T.equivFin.symm i)) := by
  classical
  obtain ⟨hreg, n, z, b, a, hz, hP, hH, h1, h2, h3⟩ := hs
  have := hreg
  have hzm : ∀ k, z k ∈ maximalIdeal O := fun k => by
    rw [← hz.1]; exact Ideal.subset_span ⟨k, rfl⟩
  have hb : ∀ k, b k = 0 := by
    intro k
    by_contra hk
    have hu : IsUnit (∏ k, z k ^ b k) := Ideal.span_singleton_eq_top.mp hP.symm
    have h4 : IsUnit (z k ^ b k) :=
      isUnit_of_dvd_unit (Finset.dvd_prod_of_mem (fun k => z k ^ b k) (Finset.mem_univ k)) hu
    exact (mem_maximalIdeal _).mp (hzm k) ((isUnit_pow_iff hk).mp h4)
  refine ⟨hreg, fun j => ∏ k, z k ^ a j k, hH, fun T hT => ?_⟩
  have hex : ∀ i : Fin T.card, ∃ k, a (T.equivFin.symm i) k ≠ 0 := by
    intro i
    by_contra hc
    push Not at hc
    exact hT _ (T.equivFin.symm i).2 (by simp [hc])
  choose κ hκ using hex
  have hval : ∀ i : Fin T.card, ∏ k, z k ^ a (T.equivFin.symm i) k = z (κ i) := by
    intro i
    rw [Finset.prod_eq_single (κ i)]
    · have : a (T.equivFin.symm i) (κ i) = 1 :=
        le_antisymm (h1 _ _ (hb _)) (Nat.one_le_iff_ne_zero.mpr (hκ i))
      rw [this, pow_one]
    · intro k _ hk
      have : a (T.equivFin.symm i) k = 0 := by
        by_contra hne
        exact hk (h2 _ _ _ (hb _) (hb _) hne (hκ i))
      rw [this, pow_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hinj : Function.Injective κ := by
    intro i i' hii
    have := h3 _ _ (κ i) (hb _) (hκ i) (hii ▸ hκ i')
    exact T.equivFin.symm.injective (Subtype.ext this)
  have := linearIndependentCotangent_comp_injective z (linearIndependentCotangent_of_isRegularParameterSystem z hz) κ hinj
  simpa only [hval] using this

theorem isSncIdealFamily_span_of_linearIndependentCotangent {O : Type u} [CommRing O] [IsLocalRing O] (hreg : IsRegularLocalRing O) {J : Type} (S : Finset J)
    (h : J → O) (hu : ∀ j, j ∉ S → IsUnit (h j)) (hind : LinearIndependentCotangent (fun i : Fin S.card => h (S.equivFin.symm i))) :
    IsSncIdealFamily O ⊤ (fun j => Ideal.span {h j}) := by
  classical
  have := hreg
  obtain ⟨l, y, hrs⟩ := exists_isRegularParameterSystem_append _ hind
  refine ⟨hreg, S.card + l, _, fun _ => 0,
    fun j k => if hj : j ∈ S then (if Fin.castAdd l (S.equivFin ⟨j, hj⟩) = k then 1 else 0) else 0,
    hrs, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · intro j
    by_cases hj : j ∈ S
    · simp only [hj, dite_true]
      rw [Finset.prod_pow_boole]
      simp
    · simp only [hj, dite_false, pow_zero, Finset.prod_const_one]
      rw [Ideal.span_singleton_one]
      exact Ideal.span_singleton_eq_top.mpr (hu j hj)
  · intro j k _
    by_cases hj : j ∈ S
    · simp only [hj, dite_true]; split_ifs <;> omega
    · simp [hj]
  · intro j k k' _ _ hk hk'
    by_cases hj : j ∈ S
    · simp only [hj, dite_true, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hk hk'
      exact hk.symm.trans hk'
    · simp [hj] at hk
  · intro j j' k _ hk hk'
    by_cases hj : j ∈ S
    · by_cases hj' : j' ∈ S
      · simp only [hj, hj', dite_true, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hk hk'
        have := Fin.castAdd_injective _ _ (hk.trans hk'.symm)
        exact congrArg Subtype.val (S.equivFin.injective this)
      · simp [hj'] at hk'
    · simp [hj] at hk

theorem exists_section_stalkIdeal_eq_span_on_basicOpen {X : Scheme.{u}} [IsLocallyNoetherian X] (a : X.IdealSheafData) (U : X.affineOpens) (x : X) (hx : x ∈ U.1)
    (f0 : X.presheaf.stalk x) (h : stalkIdeal a x = Ideal.span {f0}) :
    ∃ (g t : Γ(X, U.1)) (u : X.presheaf.stalk x), IsUnit u ∧ X.presheaf.germ U.1 x hx g = f0 * u ∧
      t ∉ (U.2.primeIdealOf ⟨x, hx⟩).asIdeal ∧ ∀ (y : X) (hy : y ∈ U.1), t ∉ (U.2.primeIdealOf ⟨y, hy⟩).asIdeal →
        stalkIdeal a y = Ideal.span {X.presheaf.germ U.1 y hy g} := by
  have : IsNoetherianRing Γ(X, U.1) := IsLocallyNoetherian.component_noetherian U
  let _ : Algebra Γ(X, U.1) (X.presheaf.stalk x) := (X.presheaf.germ U.1 x hx).hom.toAlgebra
  have hloc : IsLocalization (U.2.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl (X.presheaf.stalk x) :=
    U.2.isLocalization_stalk ⟨x, hx⟩
  set M := (U.2.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl with hMdef
  set I := a.ideal U with hIdef
  have hIx : Ideal.map (algebraMap Γ(X, U.1) (X.presheaf.stalk x)) I = Ideal.span {f0} := by
    rw [← h]; exact (InvertibleIdealPullback.stalkIdeal_eq_map_germ a x U hx).symm
  have hf0m : f0 ∈ Ideal.map (algebraMap Γ(X, U.1) (X.presheaf.stalk x)) I :=
    hIx ▸ Ideal.mem_span_singleton_self f0
  rw [IsLocalization.mem_map_algebraMap_iff M] at hf0m
  obtain ⟨⟨⟨g, hgI⟩, s⟩, hgs⟩ := hf0m
  simp only at hgs
  have hsu : IsUnit (algebraMap Γ(X, U.1) (X.presheaf.stalk x) (s : Γ(X, U.1))) :=
    IsLocalization.map_units _ s
  obtain ⟨t, htM, ht⟩ := InvertibleIdealPullback.exists_mem_mul_mem_of_map_le M hloc I (Ideal.span {g})
    (IsNoetherian.noetherian _) (le_of_eq (by
      rw [hIx, Ideal.map_span, Set.image_singleton, ← hgs, Ideal.span_singleton_mul_right_unit hsu]))
  refine ⟨g, t, _, hsu, hgs.symm, htM, fun y hy hty => ?_⟩
  rw [InvertibleIdealPullback.stalkIdeal_eq_map_germ a y U hy]
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro i hi
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (ht i hi)
    rw [Ideal.mem_comap]
    have htu : IsUnit (X.presheaf.germ U.1 y hy t) := (isUnit_germ_iff_notMem_primeIdealOf U.2 y hy t).mpr hty
    have e : X.presheaf.germ U.1 y hy t * X.presheaf.germ U.1 y hy i =
        X.presheaf.germ U.1 y hy c * X.presheaf.germ U.1 y hy g := by
      rw [← map_mul, ← map_mul, hc]
    refine (Ideal.unit_mul_mem_iff_mem _ htu).mp ?_
    rw [e]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_map_of_mem _ hgI

theorem stalkIdeal_top {X : Scheme.{u}} (y : X) : stalkIdeal (⊤ : X.IdealSheafData) y = ⊤ := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hyV, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
  rw [InvertibleIdealPullback.stalkIdeal_eq_map_germ _ y ⟨V, hV⟩ hyV, Scheme.IdealSheafData.ideal_top, Pi.top_apply, Ideal.map_top]

theorem isOpen_setOf_isSncAt (k : Type u) [Field k] (hJ : CohenRingPBasis.CohenStructureAndGRings.HasOpenRegularLocusOfFiniteType k) {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType p] {J : Type} [Finite J] (dd : J → X.IdealSheafData) : IsOpen {x : X | IsSncAt ⊤ dd x} := by
  classical
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have := Fintype.ofFinite J
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨_, ⟨V, hV, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let U : X.affineOpens := ⟨V, hV⟩
  change x ∈ U.1 at hxU
  let φ : k →+* Γ(X, U.1) :=
    (p.appLE ⊤ U.1 (by simp)).hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
  let _ : Algebra k Γ(X, U.1) := φ.toAlgebra
  have hA : Algebra.FiniteType k Γ(X, U.1) := by
    have H := HasRingHomProperty.appLE (P := @LocallyOfFiniteType) p inferInstance
      ⟨⊤, isAffineOpen_top _⟩ ⟨U.1, U.2⟩ (by simp)
    have H2 : φ.FiniteType := RingHom.FiniteType.comp H (RingHom.FiniteType.of_surjective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k)).inv).2)
    exact H2
  set P := (U.2.primeIdealOf ⟨x, hxU⟩).asIdeal
  have hx' : IsSncIdealFamily (X.presheaf.stalk x) ⊤ (fun j => stalkIdeal (dd j) x) := by
    have h0 : IsSncIdealFamily (X.presheaf.stalk x) (stalkIdeal ⊤ x) (fun j => stalkIdeal (dd j) x) := hx
    rwa [stalkIdeal_top] at h0
  obtain ⟨hreg, f0, hf0, hind⟩ := isRegularLocalRing_and_exists_generators_of_isSncIdealFamily _ hx'
  have hregP := (isRegularLocalRing_stalk_iff U.2 x hxU).mp hreg
  choose g t u hu hgu htP hsp using fun j => exists_section_stalkIdeal_eq_span_on_basicOpen (dd j) U x hxU (f0 j) (hf0 j)
  set T : Finset J := Finset.univ.filter (fun j => g j ∈ P)
  have hTn : ∀ j ∈ T, ¬ IsUnit (f0 j) := by
    intro j hj hj'
    have h1 : g j ∈ P := (Finset.mem_filter.mp hj).2
    refine (isUnit_germ_iff_notMem_primeIdealOf U.2 x hxU (g j)).mp ?_ h1
    rw [hgu]
    exact hj'.mul (hu j)
  have key : ∀ T' : Finset J, ∃ sT ∉ P, T' ⊆ T → ∀ (p' : Ideal Γ(X, U.1)) [p'.IsPrime], sT ∉ p' →
      (∀ i : Fin T'.card, g (T'.equivFin.symm i) ∈ p') →
      IsRegularLocalRing (Localization.AtPrime p') ∧
        LinearIndependentCotangent (fun i : Fin T'.card => algebraMap _ (Localization.AtPrime p') (g (T'.equivFin.symm i))) := by
    intro T'
    by_cases hT' : T' ⊆ T
    · obtain ⟨s, hs, h⟩ := StrictNormalCrossingsLocusOpen.exists_nhd_isRegularLocalRing_linearIndependentCotangent k hJ _ P hregP
        (fun i : Fin T'.card => g (T'.equivFin.symm i)) (by
          apply (linearIndependentCotangent_germ_iff U.2 x hxU _).mp
          exact linearIndependentCotangent_of_mul_units _ _ (fun i => u (T'.equivFin.symm i)) (fun i => hu _) (fun i => hgu _)
            (hind T' (fun j hj => hTn j (hT' hj))))
      exact ⟨s, hs, fun _ => h⟩
    · exact ⟨1, (Ideal.ne_top_iff_one P).mp Ideal.IsPrime.ne_top', fun h => absurd h hT'⟩
  choose sT hsT hsT' using key
  set S : Γ(X, U.1) := (∏ j, t j) * (∏ j ∈ Tᶜ, g j) * ∏ T' ∈ T.powerset, sT T'
  have hSP : S ∈ P.primeCompl := by
    refine mul_mem (mul_mem (prod_mem fun j _ => htP j) (prod_mem fun j hj => ?_)) (prod_mem fun T' _ => hsT T')
    intro h1
    exact (Finset.mem_compl.mp hj) (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1⟩)
  refine ⟨X.basicOpen S, fun y hyS => ?_, (X.basicOpen S).isOpen,
    (Scheme.mem_basicOpen _ _ _ hxU).mpr ((isUnit_germ_iff_notMem_primeIdealOf U.2 x hxU S).mpr hSP)⟩
  have hyU : y ∈ U.1 := X.basicOpen_le S hyS
  have hSy : S ∉ (U.2.primeIdealOf ⟨y, hyU⟩).asIdeal :=
    (isUnit_germ_iff_notMem_primeIdealOf U.2 y hyU S).mp ((Scheme.mem_basicOpen _ _ _ hyU).mp hyS)
  have hdv : ∀ c, c ∣ S → c ∉ (U.2.primeIdealOf ⟨y, hyU⟩).asIdeal := by
    rintro c ⟨d, hd⟩ h
    exact hSy (hd ▸ Ideal.mul_mem_right _ _ h)
  set T' := T.filter (fun j => g j ∈ (U.2.primeIdealOf ⟨y, hyU⟩).asIdeal)
  have hT'T : T' ⊆ T := Finset.filter_subset _ _
  have hsTy : sT T' ∉ (U.2.primeIdealOf ⟨y, hyU⟩).asIdeal :=
    hdv _ (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem sT (Finset.mem_powerset.mpr hT'T)) _)
  have hf : ∀ i : Fin T'.card, g (T'.equivFin.symm i) ∈ (U.2.primeIdealOf ⟨y, hyU⟩).asIdeal :=
    fun i => (Finset.mem_filter.mp (T'.equivFin.symm i).2).2
  obtain ⟨hr, hi⟩ := hsT' T' hT'T _ hsTy hf
  have hfin := isSncIdealFamily_span_of_linearIndependentCotangent ((isRegularLocalRing_stalk_iff U.2 y hyU).mpr hr) T' (fun j => X.presheaf.germ U.1 y hyU (g j)) (by
      intro j hj
      refine (isUnit_germ_iff_notMem_primeIdealOf U.2 y hyU (g j)).mpr ?_
      by_cases hjT : j ∈ T
      · exact fun h => hj (Finset.mem_filter.mpr ⟨hjT, h⟩)
      · exact hdv _ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
          (Finset.dvd_prod_of_mem g (Finset.mem_compl.mpr hjT)) _) _))
    ((linearIndependentCotangent_germ_iff U.2 y hyU _).mpr hi)
  have hE : (fun j => stalkIdeal (dd j) y) = fun j => Ideal.span {X.presheaf.germ U.1 y hyU (g j)} := by
    funext j
    exact hsp j y hyU (hdv _ (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (Finset.dvd_prod_of_mem t (Finset.mem_univ j)) _) _))
  change IsSncIdealFamily (X.presheaf.stalk y) (stalkIdeal ⊤ y) (fun j => stalkIdeal (dd j) y)
  rw [stalkIdeal_top, hE]
  exact hfin

end SncLocusOpen

theorem isOpenSncBoundaryLocus : IsOpenSncBoundaryLocus.{u} := by
  intro k _ _ X p _ _ _ ι _ M Ex _ _
  exact SncLocusOpen.isOpen_setOf_isSncAt k (CohenRingPBasis.GenericRegularityOfFields.hasOpenRegularLocusOfFiniteType_of_hasGenericRegularity k (CohenRingPBasis.GenericRegularityOfFields.hasGenericRegularity_of_perfectField k)) p _

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction
