import Mathlib
import Desingularization.Statements
import Desingularization.KummerCovers.MultiplicityBounds.RegularSystemOfParameters
import Desingularization.Theorems.SingularLocus
import Together.Embedded.ELeaves
import Together.Embedded.XSide.Parts
import Together.Embedded.FinalCall
import Together.Embedded.PLeaves.IdealAt
import Together.Embedded.ThirdBlowup.Stalks

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace Together.Embedded.XSide

open Desingularization Together.Embedded

private theorem division_rsop_map {R S : Type u} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]
    (e : R ≃+* S) {n : ℕ} {x : Fin n → R} (hx : IsRegularSystemOfParameters R n x) :
    IsRegularSystemOfParameters S n (fun i => e (x i)) := by
  refine ⟨?_, ?_⟩
  · have hr : Set.range (fun i => e (x i)) = (e : R →+* S) '' Set.range x := by
      ext; simp
    rw [hr, ← Ideal.map_span, hx.1]
    exact IsLocalRing.map_maximalIdeal_of_surjective (e : R →+* S) e.surjective
  · rw [hx.2, ringKrullDim_eq_of_ringEquiv e]

private theorem division_isRegularLocalRing {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {n : ℕ} {x : Fin n → R} (hx : IsRegularSystemOfParameters R n x) : IsRegularLocalRing R := by
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [← hx.1, ← hx.2]
  have h1 := Submodule.spanFinrank_span_le_ncard_of_finite (R := R) (Set.finite_range x)
  have h2 : (Set.range x).ncard ≤ n := by
    calc (Set.range x).ncard = (x '' Set.univ).ncard := by rw [Set.image_univ]
      _ ≤ (Set.univ : Set (Fin n)).ncard := Set.ncard_image_le Set.finite_univ
      _ = n := by rw [Set.ncard_univ, Nat.card_fin]
  exact_mod_cast h1.trans h2

private theorem division_exponent_eq {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [IsDomain R]
    {n : ℕ} {x : Fin n → R} (hx : IsRegularSystemOfParameters R n x) (a : Fin n → ℕ) (e : Rˣ) (i : Fin n)
    (m : ℕ) (h1 : x i ^ m ∣ (e : R) * ∏ j, x j ^ a j) (h2 : ¬ x i ^ (m + 1) ∣ (e : R) * ∏ j, x j ^ a j) :
    a i = m := by
  classical
  have hp : Prime (x i) :=
    Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.prime_of_isRegularSystemOfParameters hx i
  set w : R := (e : R) * ∏ j ∈ Finset.univ.erase i, x j ^ a j with hw
  have hsplit : (e : R) * ∏ j, x j ^ a j = x i ^ a i * w := by
    rw [hw, ← Finset.mul_prod_erase Finset.univ (fun j => x j ^ a j) (Finset.mem_univ i)]
    ring
  have hndvd : ¬ x i ∣ w := by
    intro hd
    rcases hp.dvd_or_dvd hd with he | hprod
    · exact hp.not_isUnit (isUnit_of_dvd_unit he e.isUnit)
    · obtain ⟨j, hj, hdj⟩ := (Prime.dvd_finsetProd_iff hp _).mp hprod
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      have hdj' : x i ∣ x j := hp.dvd_of_dvd_pow hdj
      exact Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.not_mem_span_singleton_of_isRegularSystemOfParameters
        hx hji (Ideal.mem_span_singleton.mpr hdj')
  rw [hsplit] at h1 h2
  have hx0 : x i ≠ 0 := hp.ne_zero
  rcases lt_trichotomy (a i) m with hlt | heq | hgt
  · exfalso
    have h3 : x i ^ (a i + 1) ∣ x i ^ a i * w := (pow_dvd_pow (x i) (Nat.succ_le_of_lt hlt)).trans h1
    rw [pow_succ] at h3
    exact hndvd ((mul_dvd_mul_iff_left (pow_ne_zero _ hx0)).mp h3)
  · exact heq
  · exfalso
    exact h2 ((pow_dvd_pow (x i) (Nat.succ_le_of_lt hgt)).trans (dvd_mul_right _ _))

private theorem division_idealAt_eq_top {Y : Scheme.{u}} (I : Y.IdealSheafData) (y : Y)
    (hy : y ∉ (I.support : Set Y)) : idealAt I y = ⊤ := by
  obtain ⟨U, hyU⟩ := Exponent.exists_affineOpen_mem y
  by_contra hne
  apply hy
  rw [SetLike.mem_coe, Scheme.IdealSheafData.mem_support_iff_of_mem hyU, Scheme.mem_zeroLocus_iff]
  intro f hf hyf
  apply hne
  refine Ideal.eq_top_of_isUnit_mem _ ?_ ((Y.mem_basicOpen f y hyU).mp hyf)
  exact Ideal.mem_iSup_of_mem U (Ideal.mem_iSup_of_mem hyU (Ideal.mem_map_of_mem _ hf))

private theorem division_ideal_prod {Y : Scheme.{u}} {ι : Type*} (s : Finset ι) (F : ι → Y.IdealSheafData)
    (U : Y.affineOpens) : (∏ i ∈ s, F i).ideal U = ∏ i ∈ s, (F i).ideal U := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, Ideal.one_eq_top]
    rfl
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, ih]

private theorem division_idealAt_prod_pow {Y : Scheme.{u}} {r : ℕ} (F : Fin r → Y.IdealSheafData) (m : Fin r → ℕ)
    (y : Y) : idealAt (∏ s, F s ^ m s) y = ∏ s, idealAt (F s) y ^ m s := by
  obtain ⟨U, hyU⟩ := Exponent.exists_affineOpen_mem y
  rw [idealAt_eq_map_germ _ U y hyU, division_ideal_prod]
  simp only [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply, idealAt_eq_map_germ _ U y hyU]
  rw [← Ideal.mapHom_apply, map_prod]
  simp only [map_pow, Ideal.mapHom_apply]

private theorem division_restrict_nonZeroDivisors {Y : Scheme.{u}} (U : Y.affineOpens) (f h : Γ(Y, U.1))
    (W : Y.affineOpens) (hWU : W ≤ U) (hW : W.1 = Y.basicOpen f) (hh : h ∈ nonZeroDivisors Γ(Y, U.1)) :
    (Y.presheaf.map (homOfLE hWU).op).hom h ∈ nonZeroDivisors Γ(Y, W.1) := by
  let _ : Algebra Γ(Y, U.1) Γ(Y, W.1) := (Y.presheaf.map (homOfLE hWU).op).hom.toAlgebra
  have : IsLocalization.Away f Γ(Y, W.1) := U.2.isLocalization_of_eq_basicOpen f (homOfLE hWU) hW
  exact IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers f) Γ(Y, W.1) hh

private theorem division_ideal_restrict_span {Y : Scheme.{u}} (I : Y.IdealSheafData) (U W : Y.affineOpens)
    (hWU : W ≤ U) (a : Γ(Y, U.1)) (hI : I.ideal U = Ideal.span {a}) :
    I.ideal W = Ideal.span {(Y.presheaf.map (homOfLE hWU).op).hom a} := by
  rw [← I.map_ideal hWU, hI, Ideal.map_span, Set.image_singleton]

private theorem division_isEffectiveCartier_mul {Y : Scheme.{u}} {A B : Y.IdealSheafData}
    (hA : IsEffectiveCartier A) (hB : IsEffectiveCartier B) : IsEffectiveCartier (A * B) := by
  intro x
  obtain ⟨UA, a, hxA, ha, hAU⟩ := hA x
  obtain ⟨UB, b, hxB, hb, hBU⟩ := hB x
  obtain ⟨f', g', hfg, hxf⟩ := exists_basicOpen_le_affine_inter UA.2 UB.2 x ⟨hxA, hxB⟩
  let W : Y.affineOpens := Y.affineBasicOpen f'
  have hWA : W ≤ UA := Y.affineBasicOpen_le f'
  have hWB : W ≤ UB := by
    change Y.basicOpen f' ≤ UB.1
    rw [hfg]
    exact Y.basicOpen_le g'
  refine ⟨W, (Y.presheaf.map (homOfLE hWA).op).hom a * (Y.presheaf.map (homOfLE hWB).op).hom b, hxf, ?_, ?_⟩
  · exact Submonoid.mul_mem _ (division_restrict_nonZeroDivisors UA f' a W hWA rfl ha)
      (division_restrict_nonZeroDivisors UB g' b W hWB (show W.1 = Y.basicOpen g' from hfg) hb)
  · rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, division_ideal_restrict_span A UA W hWA a hAU,
      division_ideal_restrict_span B UB W hWB b hBU, Ideal.span_singleton_mul_span_singleton]
    rfl

private theorem division_isEffectiveCartier_one {Y : Scheme.{u}} : IsEffectiveCartier (1 : Y.IdealSheafData) := by
  intro x
  obtain ⟨U, hxU⟩ := Exponent.exists_affineOpen_mem x
  refine ⟨U, 1, hxU, Submonoid.one_mem _, ?_⟩
  rw [Ideal.span_singleton_one]
  rfl

private theorem division_isEffectiveCartier_prod_pow {Y : Scheme.{u}} {r : ℕ} (F : Fin r → Y.IdealSheafData)
    (m : Fin r → ℕ) (hF : ∀ s, IsEffectiveCartier (F s)) : IsEffectiveCartier (∏ s, F s ^ m s) := by
  have hpow : ∀ (A : Y.IdealSheafData) (k : ℕ), IsEffectiveCartier A → IsEffectiveCartier (A ^ k) := by
    intro A k hA
    induction k with
    | zero => rw [pow_zero]; exact division_isEffectiveCartier_one
    | succ k ih => rw [pow_succ]; exact division_isEffectiveCartier_mul ih hA
  exact Finset.prod_induction _ IsEffectiveCartier (fun _ _ h1 h2 => division_isEffectiveCartier_mul h1 h2)
    division_isEffectiveCartier_one (fun s _ => hpow _ _ (hF s))

private theorem division_ideal_eq_of_idealAt {Y : Scheme.{u}} (I J : Y.IdealSheafData) (U : Y.affineOpens)
    (h : ∀ y ∈ U.1, idealAt I y = idealAt J y) : I.ideal U = J.ideal U := by
  apply Ideal.eq_of_localization_maximal
  intro P hP
  let p : PrimeSpectrum Γ(Y, U.1) := ⟨P, hP.isPrime⟩
  set y := U.2.fromSpec.base p with hydef
  have hyU : y ∈ U.1 := by
    have : y ∈ Set.range U.2.fromSpec.base := ⟨p, rfl⟩
    rwa [U.2.range_fromSpec] at this
  have := U.2.isOpenImmersion_fromSpec
  have hp : U.2.primeIdealOf ⟨y, hyU⟩ = p :=
    U.2.fromSpec.isOpenEmbedding.injective (U.2.fromSpec_primeIdealOf ⟨y, hyU⟩)
  let _ : Algebra Γ(Y, U.1) (Y.presheaf.stalk y) := TopCat.Presheaf.algebra_section_stalk Y.presheaf ⟨y, hyU⟩
  have hloc : IsLocalization.AtPrime (Y.presheaf.stalk y) P := by
    have := U.2.isLocalization_stalk ⟨y, hyU⟩
    rwa [hp] at this
  let e := IsLocalization.algEquiv P.primeCompl (Y.presheaf.stalk y) (Localization.AtPrime P)
  have hmap : ∀ K : Ideal Γ(Y, U.1), K.map (algebraMap Γ(Y, U.1) (Localization.AtPrime P)) =
      (K.map (algebraMap Γ(Y, U.1) (Y.presheaf.stalk y))).map (e : Y.presheaf.stalk y →+* Localization.AtPrime P) := by
    intro K
    rw [Ideal.map_map]
    congr 1
    ext z
    simp [e]
  have hy := h y hyU
  rw [idealAt_eq_map_germ _ U y hyU, idealAt_eq_map_germ _ U y hyU] at hy
  rw [hmap, hmap]
  change ((I.ideal U).map (Y.presheaf.germ U.1 y hyU).hom).map _ = ((J.ideal U).map (Y.presheaf.germ U.1 y hyU).hom).map _
  rw [hy]

open Desingularization.SemistableModelConstruction.ToricModels.KummerCovers
  (eq_unit_mul_prod_pow_of_prod_mem_radical not_mem_span_singleton_of_isRegularSystemOfParameters
    isDomain_of_isRegularLocalRing ne_zero_of_isRegularSystemOfParameters)

set_option backward.isDefEq.respectTransparency.types false in
private theorem division_isIso_stalkMap {X Y : Scheme.{u}} (f : X ⟶ Y) (V : Y.Opens) [IsIso (f ∣_ V)]
    (x : X) (hx : f.base x ∈ V) : IsIso (f.stalkMap x) := by
  have : IsOpenImmersion (f ∣_ V) := inferInstance
  exact ((MorphismProperty.isomorphisms CommRingCat).arrow_mk_iso_iff
    (morphismRestrictStalkMap f V ⟨x, hx⟩)).mp (inferInstanceAs (IsIso ((f ∣_ V).stalkMap ⟨x, hx⟩)))

private theorem division_homeo_apply {X Y : Scheme.{u}} (f : X ⟶ Y) (V : Y.Opens) [IsIso (f ∣_ V)]
    (z : X) (hz : f.base z ∈ V) :
    Scheme.homeoOfIso (asIso (f ∣_ V)) ⟨z, hz⟩ = ⟨f.base z, hz⟩ :=
  Subtype.ext (morphismRestrict_base_coe f V ⟨z, hz⟩)

private theorem division_specializes_lift {X Y : Scheme.{u}} (f : X ⟶ Y) (V : Y.Opens) [IsIso (f ∣_ V)]
    {a b : X} (ha : f.base a ∈ V) (hb : f.base b ∈ V) (h : f.base a ⤳ f.base b) : a ⤳ b := by
  have h1 : (⟨f.base a, ha⟩ : V) ⤳ ⟨f.base b, hb⟩ := (subtype_specializes_iff _ _).mpr h
  rw [← division_homeo_apply f V a ha, ← division_homeo_apply f V b hb] at h1
  have h2 := h1.map (Scheme.homeoOfIso (asIso (f ∣_ V))).symm.continuous
  erw [Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply] at h2
  exact h2.map continuous_subtype_val

private theorem division_exists_preimage {X Y : Scheme.{u}} (f : X ⟶ Y) (V : Y.Opens) [IsIso (f ∣_ V)]
    (ξ : Y) (hξ : ξ ∈ V) : ∃ η : X, f.base η ∈ V ∧ f.base η = ξ := by
  obtain ⟨⟨η, hη⟩, he⟩ := (Scheme.homeoOfIso (asIso (f ∣_ V))).surjective ⟨ξ, hξ⟩
  refine ⟨η, hη, ?_⟩
  have h := division_homeo_apply f V η hη
  rw [he] at h
  exact (congrArg Subtype.val h).symm

private theorem division_idealAt_closure {X Y : Scheme.{u}} (f : X ⟶ Y) (D : Closeds Y) (η y : X)
    (hgen : IsGenericPoint (f.base η) (D : Set Y)) (hy : η ⤳ y)
    [IsIso (f.stalkMap η)] [IsIso (f.stalkMap y)] :
    idealAt (Scheme.IdealSheafData.vanishingIdeal (⟨closure {η}, isClosed_closure⟩ : Closeds X)) y =
      idealAt ((Scheme.IdealSheafData.vanishingIdeal D).comap f) y := by
  have hgenX : IsGenericPoint η ((⟨closure {η}, isClosed_closure⟩ : Closeds X) : Set X) :=
    isGenericPoint_closure
  have hyD : y ∈ ((⟨closure {η}, isClosed_closure⟩ : Closeds X) : Set X) :=
    specializes_iff_mem_closure.mp hy
  have hfyD : f.base y ∈ (D : Set Y) := by
    rw [← hgen.def]
    exact specializes_iff_mem_closure.mp (hy.map f.base.hom.continuous)
  rw [Exponent.idealAt_vanishingIdeal_eq_comap _ hgenX hyD, ThirdBlowup.idealAt_comap,
    Exponent.idealAt_vanishingIdeal_eq_comap D hgen hfyD]
  have hsurj : Function.Surjective (f.stalkMap y).hom := fun w =>
    ⟨(asIso (f.stalkMap y)).commRingCatIsoToRingEquiv.symm w,
      (asIso (f.stalkMap y)).commRingCatIsoToRingEquiv.apply_symm_apply w⟩
  have key : Ideal.comap (f.stalkMap y).hom (Ideal.comap (X.presheaf.stalkSpecializes (hgenX.specializes hyD)).hom
        (IsLocalRing.maximalIdeal (X.presheaf.stalk η))) =
      Ideal.comap (Y.presheaf.stalkSpecializes (hgen.specializes hfyD)).hom
        (IsLocalRing.maximalIdeal (Y.presheaf.stalk (f.base η))) := by
    rw [Ideal.comap_comap, ← CommRingCat.hom_comp, ← Scheme.Hom.stalkSpecializes_stalkMap f η y hy,
      CommRingCat.hom_comp, ← Ideal.comap_comap, IsLocalRing.maximalIdeal_comap]
  rw [← key, Ideal.map_comap_of_surjective _ hsurj]

private theorem division_idealAt_comap_span {X T : Scheme.{u}} (g : T ⟶ X) (y : T) (U : X.affineOpens)
    (hx : g.base y ∈ U.1) (I : X.IdealSheafData) (a : Γ(X, U.1)) (hI : I.ideal U = Ideal.span {a}) :
    idealAt (I.comap g) y = Ideal.span {(g.stalkMap y).hom (X.presheaf.germ U.1 _ hx a)} := by
  rw [ThirdBlowup.idealAt_comap, idealAt_eq_map_germ _ U _ hx, hI, Ideal.map_span, Set.image_singleton,
    Ideal.map_span, Set.image_singleton]

private theorem division_mem_of_ideal_eq {Y : Scheme.{u}} (A B : Closeds Y) (U : Y.affineOpens)
    (h : (Scheme.IdealSheafData.vanishingIdeal A).ideal U = (Scheme.IdealSheafData.vanishingIdeal B).ideal U)
    (w : Y) (hw : w ∈ U.1) (hwA : w ∈ (A : Set Y)) : w ∈ (B : Set Y) := by
  rw [← Scheme.IdealSheafData.coe_support_vanishingIdeal] at hwA ⊢
  rw [SetLike.mem_coe, Scheme.IdealSheafData.mem_support_iff_of_mem hw] at hwA ⊢
  rwa [← h]

private theorem division_mem_support_comap {X Y : Scheme.{u}} (I : Y.IdealSheafData) (f : X ⟶ Y) (x : X) :
    x ∈ ((I.comap f).support : Set X) ↔ f.base x ∈ (I.support : Set Y) := by
  rw [Scheme.IdealSheafData.support_comap]
  rfl

theorem divisionOfFactor : DivisionOfFactor.{u} := by
  intro _hSLR _hBE _hBC hBP M E X Z hset Θ r D hF Ψ T g hΨ hg K hKsupp hKinv
  obtain ⟨hFΘ, hFD, hFchart, hFcart, hFsep⟩ := hF
  have hNM : IsNoetherian M := hset.1.1
  have : IsLocallyNoetherian (reducedSubscheme X) :=
    LocallyOfFiniteType.isLocallyNoetherian (reducedSubschemeι X)
  have : CompactSpace (reducedSubscheme X) :=
    QuasiCompact.compactSpace_of_compactSpace (reducedSubschemeι X)
  have : IsNoetherian (reducedSubscheme X) := {}
  have : IsProper g := hBP _ _ g _ hg
  have : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian g
  let V : (reducedSubscheme X).Opens := complOpens (preimageCloseds (reducedSubschemeι X) Z)
  have hgV : ∀ y : T, (g ≫ reducedSubschemeι X).base y ∉ (Z : Set M) ↔ g.base y ∈ V := fun y => Iff.rfl
  have : IsIso (g ∣_ V) := by
    refine isIso_morphismRestrict_of_isBlowup hg V fun x hx hmem => ?_
    simp only [Scheme.IdealSheafData.support_mul, ← SetLike.mem_coe, TopologicalSpace.Closeds.coe_sup,
      Set.mem_union] at hmem
    rcases hmem with (h | h) | h
    · exact hx (hΨ h)
    · exact hx (hFΘ h)
    · rw [division_mem_support_comap, Scheme.IdealSheafData.coe_support_vanishingIdeal] at h
      exact hx h
  have hst : ∀ y : T, g.base y ∈ V → IsIso (g.stalkMap y) := fun y hy => division_isIso_stalkMap g V y hy

  have hgenD : ∀ t, ∃ η : T, g.base η ∈ V ∧ IsGenericPoint (g.base η) (D t : Set (reducedSubscheme X)) := by
    intro t
    have hgen := (hFD t).1.isGenericPoint_genericPoint (D t).2
    have hξV : (hFD t).1.genericPoint ∈ V := by
      intro hξ
      apply (hFD t).2.1
      rw [← hgen.def]
      exact closure_minimal (Set.singleton_subset_iff.mpr hξ) (preimageCloseds (reducedSubschemeι X) Z).2
    obtain ⟨η, hηV, hηξ⟩ := division_exists_preimage g V _ hξV
    exact ⟨η, hηV, hηξ ▸ hgen⟩
  choose η hηV hηgen using hgenD
  have hmemDT : ∀ t (y : T), g.base y ∈ V → (y ∈ closure {η t} ↔ g.base y ∈ (D t : Set _)) := by
    intro t y hy
    constructor
    · intro h
      rw [← (hηgen t).def]
      exact specializes_iff_mem_closure.mp ((specializes_iff_mem_closure.mpr h).map g.base.hom.continuous)
    · intro h
      rw [← (hηgen t).def] at h
      exact specializes_iff_mem_closure.mp
        (division_specializes_lift g V (hηV t) hy (specializes_iff_mem_closure.mpr h))
  have hDTideal : ∀ t (y : T), g.base y ∈ V → y ∈ closure {η t} →
      idealAt (Scheme.IdealSheafData.vanishingIdeal (⟨closure {η t}, isClosed_closure⟩ : Closeds T)) y =
        idealAt ((Scheme.IdealSheafData.vanishingIdeal (D t)).comap g) y := by
    intro t y hy hyD
    have := hst (η t) (hηV t)
    have := hst y hy
    exact division_idealAt_closure g (D t) (η t) y (hηgen t) (specializes_iff_mem_closure.mpr hyD)

  have hlocal : ∀ y : T, g.base y ∈ V → ∃ (n : ℕ) (z : Fin n → T.presheaf.stalk y) (S : Finset (Fin n)),
      IsRegularSystemOfParameters (T.presheaf.stalk y) n z ∧
      (∀ i ∈ S, ∃ t, g.base y ∈ (D t : Set _) ∧
        idealAt ((Scheme.IdealSheafData.vanishingIdeal (D t)).comap g) y = Ideal.span {z i}) ∧
      (∀ t, g.base y ∈ (D t : Set _) → ∃ i ∈ S,
        idealAt ((Scheme.IdealSheafData.vanishingIdeal (D t)).comap g) y = Ideal.span {z i}) ∧
      (∀ t t', g.base y ∈ (D t : Set _) → g.base y ∈ (D t' : Set _) →
        idealAt ((Scheme.IdealSheafData.vanishingIdeal (D t)).comap g) y =
          idealAt ((Scheme.IdealSheafData.vanishingIdeal (D t')).comap g) y → t = t') ∧
      (∀ t, g.base y ∉ (D t : Set _) →
        idealAt ((Scheme.IdealSheafData.vanishingIdeal (D t)).comap g) y = ⊤) ∧
      ∏ i ∈ S, z i ∈ (idealAt K y).radical := by
    intro y hy
    have : IsIso (g.stalkMap y) := hst y hy
    obtain ⟨U, hxU, n, f, S, hrsop, hE, hSt, htS⟩ := hFchart (g.base y) hy
    set z : Fin n → T.presheaf.stalk y :=
      fun i => (g.stalkMap y).hom ((reducedSubscheme X).presheaf.germ U.1 _ hxU (f i)) with hz
    have hzr : IsRegularSystemOfParameters (T.presheaf.stalk y) n z :=
      division_rsop_map (asIso (g.stalkMap y)).commRingCatIsoToRingEquiv hrsop
    have hPf : ∀ t i, (Scheme.IdealSheafData.vanishingIdeal (D t)).ideal U = Ideal.span {f i} →
        idealAt ((Scheme.IdealSheafData.vanishingIdeal (D t)).comap g) y = Ideal.span {z i} :=
      fun t i h => division_idealAt_comap_span g y U hxU _ (f i) h
    have hmaxne : ∀ i, Ideal.span {z i} ≠ ⊤ := by
      intro i h
      have hm : z i ∈ IsLocalRing.maximalIdeal (T.presheaf.stalk y) := by
        rw [← hzr.1]
        exact Ideal.subset_span ⟨i, rfl⟩
      exact (IsLocalRing.maximalIdeal.isMaximal _).ne_top
        (Ideal.eq_top_of_isUnit_mem _ hm (Ideal.span_singleton_eq_top.mp h))
    have hnotD : ∀ t, g.base y ∉ (D t : Set _) →
        idealAt ((Scheme.IdealSheafData.vanishingIdeal (D t)).comap g) y = ⊤ := by
      intro t ht
      rw [ThirdBlowup.idealAt_comap, division_idealAt_eq_top _ _
        (by rwa [Scheme.IdealSheafData.coe_support_vanishingIdeal]), Ideal.map_top]
    have hinD : ∀ t i, (Scheme.IdealSheafData.vanishingIdeal (D t)).ideal U = Ideal.span {f i} →
        g.base y ∈ (D t : Set _) := by
      intro t i h
      by_contra hn
      exact hmaxne i ((hPf t i h).symm.trans (hnotD t hn))
    refine ⟨n, z, S, hzr, ?_, ?_, ?_, hnotD, ?_⟩
    · intro i hi
      obtain ⟨t, ht⟩ := hSt i hi
      exact ⟨t, hinD t i ht, hPf t i ht⟩
    · intro t ht
      obtain ⟨i, hi, hti⟩ := htS t ht
      exact ⟨i, hi, hPf t i hti⟩
    · intro t t' ht ht' heq
      obtain ⟨i, hi, hti⟩ := htS t ht
      obtain ⟨i', hi', hti'⟩ := htS t' ht'
      have hii : i = i' := by
        by_contra hne
        have h1 : Ideal.span {z i} = Ideal.span {z i'} := by rw [← hPf t i hti, ← hPf t' i' hti', heq]
        exact not_mem_span_singleton_of_isRegularSystemOfParameters hzr hne
          (h1 ▸ Ideal.mem_span_singleton_self (z i))
      subst hii
      have hUeq : (Scheme.IdealSheafData.vanishingIdeal (D t)).ideal U =
          (Scheme.IdealSheafData.vanishingIdeal (D t')).ideal U := hti.trans hti'.symm
      by_contra hne
      have hsub : (D t' : Set (reducedSubscheme X)) ⊆ D t := by
        have hgen' := (hFD t').1.isGenericPoint_genericPoint (D t').2
        have hξU : (hFD t').1.genericPoint ∈ U.1 := (hgen'.specializes ht').mem_open U.1.isOpen hxU
        have hξt : (hFD t').1.genericPoint ∈ (D t : Set _) :=
          division_mem_of_ideal_eq _ _ U hUeq.symm _ hξU hgen'.mem
        rw [← hgen'.def]
        exact closure_minimal (Set.singleton_subset_iff.mpr hξt) (D t).2
      have hxE : (reducedSubschemeι X).base (g.base y) ∈ (E : Set M) := (hFD t).2.2 ht
      classical
      let F : reducedSubscheme X → (E : Set M) := fun w =>
        if h : (reducedSubschemeι X).base w ∈ (E : Set M) then ⟨_, h⟩ else ⟨_, hxE⟩
      have hFcont : ContinuousOn F (D t : Set _) := by
        rw [continuousOn_iff_continuous_domRestrict]
        have hres : (D t : Set (reducedSubscheme X)).domRestrict F =
            fun w => ⟨(reducedSubschemeι X).base w.1, (hFD t).2.2 w.2⟩ := by
          funext w
          exact dif_pos ((hFD t).2.2 w.2)
        rw [hres]
        exact Continuous.subtype_mk ((reducedSubschemeι X).base.hom.continuous.comp continuous_subtype_val) _
      obtain ⟨C, hC, hFC⟩ :=
        exists_mem_irreducibleComponents_subset_of_isIrreducible _ ((hFD t).1.image F hFcont)
      have hDC : (reducedSubschemeι X).base '' (D t : Set (reducedSubscheme X)) ⊆ C := by
        rintro _ ⟨w, hw, rfl⟩
        exact ⟨F w, hFC ⟨w, hw, rfl⟩, by
          simp only [F]
          rw [dif_pos (show (reducedSubschemeι X).base w ∈ (E : Set M) from (hFD t).2.2 hw)]⟩
      exact hy ((hFsep C hC t t' hne hDC ((Set.image_mono hsub).trans hDC)).1 ⟨ht, ht'⟩)
    · rw [Ideal.radical_eq_sInf]
      refine Ideal.mem_sInf.mpr ?_
      rintro Q ⟨hKQ, hQ⟩
      have h1 : (T.fromSpecStalk y).base ⟨Q, hQ⟩ ∈ (K.support : Set T) :=
        (ThirdBlowup.fromSpecStalk_mem_support_iff K y ⟨Q, hQ⟩).mpr hKQ
      have h2 := hKsupp h1
      have h3 : (g ≫ reducedSubschemeι X).base ((T.fromSpecStalk y).base ⟨Q, hQ⟩) ∉ (Z : Set M) := by
        intro hpZ
        have h4 : (T.fromSpecStalk y).base ⟨Q, hQ⟩ ∈
            (((Scheme.IdealSheafData.vanishingIdeal Z).comap (g ≫ reducedSubschemeι X)).support : Set T) := by
          rw [division_mem_support_comap, Scheme.IdealSheafData.coe_support_vanishingIdeal]
          exact hpZ
        rw [ThirdBlowup.fromSpecStalk_mem_support_iff, division_idealAt_eq_top] at h4
        · exact hQ.ne_top (top_le_iff.mp h4)
        · rw [division_mem_support_comap, Scheme.IdealSheafData.coe_support_vanishingIdeal]
          exact (hgV y).mpr hy
      have hpE : (g ≫ reducedSubschemeι X).base ((T.fromSpecStalk y).base ⟨Q, hQ⟩) ∈ (E : Set M) :=
        h2.resolve_left h3
      have h5 : (T.fromSpecStalk y).base ⟨Q, hQ⟩ ∈ (((Scheme.IdealSheafData.vanishingIdeal
          (preimageCloseds (reducedSubschemeι X) E)).comap g).support : Set T) := by
        rw [division_mem_support_comap, Scheme.IdealSheafData.coe_support_vanishingIdeal]
        exact hpE
      rw [ThirdBlowup.fromSpecStalk_mem_support_iff, division_idealAt_comap_span g y U hxU _ _ hE,
        Ideal.span_singleton_le_iff_mem, map_prod, map_prod] at h5
      exact h5

  have hexp : ∀ t, ∃ m : ℕ, ∀ y ∈ ((⟨closure {η t}, isClosed_closure⟩ : Closeds T) : Set T),
      y ∉ ((preimageCloseds (g ≫ reducedSubschemeι X) Z : Closeds T) : Set T) → ∀ d k : T.presheaf.stalk y,
      idealAt (Scheme.IdealSheafData.vanishingIdeal (⟨closure {η t}, isClosed_closure⟩ : Closeds T)) y =
        Ideal.span {d} → idealAt K y = Ideal.span {k} → d ^ m ∣ k ∧ ¬ d ^ (m + 1) ∣ k := by
    intro t
    refine constantExponentAlongDivisor T (preimageCloseds (g ≫ reducedSubschemeι X) Z)
      ⟨closure {η t}, isClosed_closure⟩ K isIrreducible_singleton.closure ?_ ?_ hKinv
    · intro hsub
      exact (hgV (η t)).mpr (hηV t) (hsub (subset_closure rfl))
    · intro y hyD hyC
      have hy : g.base y ∈ V := (hgV y).mp hyC
      obtain ⟨n, z, S, hzr, -, hB, -, -, -⟩ := hlocal y hy
      have hreg := division_isRegularLocalRing hzr
      have : IsDomain (T.presheaf.stalk y) := isDomain_of_isRegularLocalRing _
      refine ⟨hreg, ?_⟩
      obtain ⟨i, -, hPi⟩ := hB t ((hmemDT t y hy).mp hyD)
      refine ⟨z i, mem_nonZeroDivisors_of_ne_zero (ne_zero_of_isRegularSystemOfParameters hzr i), ?_⟩
      rw [hDTideal t y hy hyD, hPi]
  choose m hm using hexp
  refine ⟨∏ t, ((Scheme.IdealSheafData.vanishingIdeal (D t)).comap g) ^ m t,
    division_isEffectiveCartier_prod_pow _ m (fun t => hFcart Ψ T g hΨ hg t), fun U hU => ?_⟩
  apply division_ideal_eq_of_idealAt
  intro y hyU
  have hyC : (g ≫ reducedSubschemeι X).base y ∉ (Z : Set M) := fun h => Set.disjoint_left.mp hU hyU h
  have hy : g.base y ∈ V := (hgV y).mp hyC
  obtain ⟨k, hk, hKk⟩ := hKinv y hyC
  obtain ⟨n, z, S, hzr, hA, hB, hCd, hDt, hrad⟩ := hlocal y hy
  have : IsRegularLocalRing (T.presheaf.stalk y) := division_isRegularLocalRing hzr
  have : IsDomain (T.presheaf.stalk y) := isDomain_of_isRegularLocalRing _
  rw [hKk] at hrad
  obtain ⟨a, e, ha0, hke⟩ := eq_unit_mul_prod_pow_of_prod_mem_radical hzr S k hrad
  have hexpS : ∀ i ∈ S, ∀ t, g.base y ∈ (D t : Set _) →
      idealAt ((Scheme.IdealSheafData.vanishingIdeal (D t)).comap g) y = Ideal.span {z i} → a i = m t := by
    intro i _ t ht hPt
    have hyDT : y ∈ closure {η t} := (hmemDT t y hy).mpr ht
    obtain ⟨h1, h2⟩ := hm t y hyDT hyC (z i) k (by rw [hDTideal t y hy hyDT, hPt]) hKk
    rw [hke] at h1 h2
    exact division_exponent_eq hzr a e i (m t) h1 h2
  classical
  have hL : ∏ j, Ideal.span {z j} ^ a j = ∏ j ∈ S, Ideal.span {z j} ^ a j :=
    (Finset.prod_subset (Finset.subset_univ S) (fun j _ hj => by rw [ha0 j hj, pow_zero])).symm
  have hR : ∏ t, idealAt ((Scheme.IdealSheafData.vanishingIdeal (D t)).comap g) y ^ m t =
      ∏ t ∈ Finset.univ.filter (fun t => g.base y ∈ (D t : Set _)),
        idealAt ((Scheme.IdealSheafData.vanishingIdeal (D t)).comap g) y ^ m t := by
    refine (Finset.prod_subset (Finset.filter_subset _ _) fun t _ ht => ?_).symm
    rw [Finset.mem_filter] at ht
    rw [hDt t (fun h => ht ⟨Finset.mem_univ t, h⟩), ← Ideal.one_eq_top, one_pow]
  rw [hKk, division_idealAt_prod_pow, hke, Ideal.span_singleton_mul_left_unit e.isUnit,
    ← Ideal.prod_span_singleton]
  simp only [← Ideal.span_singleton_pow]
  rw [hL, hR]
  refine Finset.prod_bij (fun i hi => Classical.choose (hA i hi)) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, (Classical.choose_spec (hA i hi)).1⟩
  · intro i hi i' hi' h
    have h1 := (Classical.choose_spec (hA i hi)).2
    have h2 := (Classical.choose_spec (hA i' hi')).2
    rw [h] at h1
    by_contra hne
    exact not_mem_span_singleton_of_isRegularSystemOfParameters hzr hne
      ((h1.symm.trans h2) ▸ Ideal.mem_span_singleton_self (z i))
  · intro t ht
    rw [Finset.mem_filter] at ht
    obtain ⟨i, hi, hPi⟩ := hB t ht.2
    exact ⟨i, hi, hCd _ _ (Classical.choose_spec (hA i hi)).1 ht.2
      ((Classical.choose_spec (hA i hi)).2.trans hPi.symm)⟩
  · intro i hi
    rw [(Classical.choose_spec (hA i hi)).2,
      hexpS i hi _ (Classical.choose_spec (hA i hi)).1 (Classical.choose_spec (hA i hi)).2]

end Together.Embedded.XSide
