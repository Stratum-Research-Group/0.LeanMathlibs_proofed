import Desingularization.FunctorialResolution.NormalizedTower.NormalizedBlowupCriteria
import Desingularization.FunctorialResolution.CanonicityOfNormalization
import Desingularization.FunctorialResolution.NormalizedBlowupAffineCharts
import Desingularization.FunctorialResolution.OpennessOfRegularLocus.FiniteTypeAlgebras
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.FunctorialResolution.NormalizationExistence

open Desingularization.FunctorialResolution.Ingredients

theorem stalk_normal_of_isIso_stalkMap {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) [IsIso (f.stalkMap x)]
    (h : IsDomain (Y.presheaf.stalk (f x)) ∧ IsIntegrallyClosed (Y.presheaf.stalk (f x))) :
    IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x) := by
  obtain ⟨h1, h2⟩ := h
  let e : Y.presheaf.stalk (f x) ≃+* X.presheaf.stalk x := (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv
  exact ⟨MulEquiv.isDomain _ e.symm.toMulEquiv, IsIntegrallyClosed.of_equiv e⟩

theorem stalk_normal_target_of_isIso_stalkMap {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) [IsIso (f.stalkMap x)]
    (h : IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x)) :
    IsDomain (Y.presheaf.stalk (f x)) ∧ IsIntegrallyClosed (Y.presheaf.stalk (f x)) := by
  obtain ⟨h1, h2⟩ := h
  let e : Y.presheaf.stalk (f x) ≃+* X.presheaf.stalk x := (asIso (f.stalkMap x)).commRingCatIsoToRingEquiv
  exact ⟨MulEquiv.isDomain _ e.toMulEquiv, IsIntegrallyClosed.of_equiv e.symm⟩

theorem stalk_normal_of_isIso_restrict {X Y : Scheme.{u}} (π : Y ⟶ X) (S' : X.Opens) [IsIso (π ∣_ S')]
    (hY : IsNormalScheme Y) {x : X} (hx : x ∈ S') :
    IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x) := by
  have hs : Function.Surjective (π ∣_ S') :=
    ((isIso_iff_isOpenImmersion_and_surjective (π ∣_ S')).mp inferInstance).2.surj
  obtain ⟨y, hy⟩ := hs ⟨x, hx⟩
  have h1 := stalk_normal_of_isIso_stalkMap (π ⁻¹ᵁ S').ι y (hY _)
  have h2 := stalk_normal_target_of_isIso_stalkMap (π ∣_ S') y h1
  have h3 := stalk_normal_target_of_isIso_stalkMap S'.ι _ h2
  have hx' : S'.ι ((π ∣_ S') y) = x := by rw [hy]; rfl
  rw [hx'] at h3
  exact h3

theorem isNormalScheme_opens {X : Scheme.{u}} (U : X.Opens)
    (h : ∀ x ∈ U, IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x)) :
    IsNormalScheme U := by
  intro v
  exact stalk_normal_of_isIso_stalkMap U.ι v (h (U.ι v) (by first | exact v.2 | simp [Scheme.Opens.ι_apply]))

instance isIso_ι_restrict {X : Scheme.{u}} (U : X.Opens) : IsIso (U.ι ∣_ U) := by
  rw [isIso_iff_isOpenImmersion_and_surjective]
  refine ⟨inferInstance, ⟨fun y => ⟨⟨y, by simp⟩, Subtype.ext ?_⟩⟩⟩
  exact morphismRestrict_base_coe U.ι U _

theorem isIso_restrict_of_affineOpens {X Y : Scheme.{u}} (f : X ⟶ Y) (U : Y.Opens)
    (h : ∀ W : Y.affineOpens, W.1 ≤ U → IsIso (f ∣_ W.1)) : IsIso (f ∣_ U) := by
  refine (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme)
    (fun W : {W : Y.affineOpens // W.1 ≤ U} => U.ι ⁻¹ᵁ W.1.1) ?_).mpr fun W => ?_
  · rw [eq_top_iff]
    rintro x -
    obtain ⟨W, hW, hxW, hWU⟩ := exists_isAffineOpen_mem_and_subset (U := U) (x := U.ι x)
      (by first | exact x.2 | simp [Scheme.Opens.ι_apply])
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨⟨W, hW⟩, hWU⟩, hxW⟩
  · have hW : U.ι ''ᵁ (U.ι ⁻¹ᵁ W.1.1) = W.1.1 := by
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
      exact inf_eq_right.mpr W.2
    refine (MorphismProperty.arrow_mk_iso_iff (MorphismProperty.isomorphisms Scheme)
      (morphismRestrictRestrict f U (U.ι ⁻¹ᵁ W.1.1))).mpr ?_
    have := h W.1 W.2
    rw [hW]
    exact this

theorem exists_nonZeroDivisor_basicOpen_le_of_locallyNoetherian {S : Scheme.{u}} [IsLocallyNoetherian S] [IsReduced S] (U : S.affineOpens)
    (S' : S.Opens) (hS' : Dense (S' : Set S)) :
    ∃ a ∈ nonZeroDivisors Γ(S, U.1), S.basicOpen a ≤ S' := by
  classical
  have hU : IsAffineOpen U.1 := U.2
  haveI : IsNoetherianRing Γ(S, U.1) := IsLocallyNoetherian.component_noetherian U
  let T : Set (PrimeSpectrum Γ(S, U.1)) := hU.fromSpec ⁻¹' (S' : Set S)
  have hTo : IsOpen T := (hU.fromSpec ⁻¹ᵁ S').isOpen
  have hTd : Dense T := hS'.preimage hU.fromSpec.isOpenEmbedding.isOpenMap
  have hfin := minimalPrimes.finite_of_isNoetherianRing Γ(S, U.1)
  have hmin : ∀ p ∈ minimalPrimes Γ(S, U.1), ∀ hp : p.IsPrime,
      (⟨p, hp⟩ : PrimeSpectrum Γ(S, U.1)) ∈ T := by
    intro p hpm hp
    let V : Set (PrimeSpectrum Γ(S, U.1)) :=
      ⋂ p' ∈ minimalPrimes Γ(S, U.1) \ {p}, (PrimeSpectrum.zeroLocus (p' : Set Γ(S, U.1)))ᶜ
    have hVo : IsOpen V :=
      (hfin.subset Set.sdiff_subset).isOpen_biInter fun p' _ => (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl
    have hpV : (⟨p, hp⟩ : PrimeSpectrum Γ(S, U.1)) ∈ V := by
      refine Set.mem_iInter₂.mpr fun p' hp' hle => hp'.2 ?_
      have hle' : p' ≤ p := (PrimeSpectrum.mem_zeroLocus _ _).mp hle
      exact Set.mem_singleton_iff.mpr (le_antisymm hle' (hpm.2 ⟨hp'.1.1.1, bot_le⟩ hle'))
    obtain ⟨r, hrV, hrT⟩ := hTd.inter_open_nonempty V hVo ⟨_, hpV⟩
    obtain ⟨q, hq, hqr⟩ := Ideal.exists_minimalPrimes_le (I := ⊥) (J := r.asIdeal) bot_le
    have hqp : q = p := by
      by_contra hne
      exact (Set.mem_iInter₂.mp hrV q ⟨hq, hne⟩)
        ((PrimeSpectrum.mem_zeroLocus _ _).mpr (SetLike.coe_subset_coe.mpr hqr))
    subst hqp
    have hsp : (⟨q, hp⟩ : PrimeSpectrum Γ(S, U.1)) ⤳ r :=
      (PrimeSpectrum.le_iff_specializes _ _).mp hqr
    exact hsp.mem_open hTo hrT
  let I := PrimeSpectrum.vanishingIdeal Tᶜ
  have hTc : IsClosed Tᶜ := hTo.isClosed_compl
  have hnot : ∀ p ∈ minimalPrimes Γ(S, U.1), ¬ I ≤ p := by
    intro p hpm hle
    have hp : p.IsPrime := hpm.1.1
    have h1 : (⟨p, hp⟩ : PrimeSpectrum Γ(S, U.1)) ∈ PrimeSpectrum.zeroLocus (I : Set Γ(S, U.1)) :=
      (PrimeSpectrum.mem_zeroLocus _ _).mpr hle
    rw [PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, hTc.closure_eq] at h1
    exact h1 (hmin p hpm hp)
  obtain ⟨a, haI, ha⟩ : ∃ a ∈ I, ∀ p ∈ minimalPrimes Γ(S, U.1), a ∉ p := by
    by_contra hcon
    have hsub : (I : Set Γ(S, U.1)) ⊆ ⋃ i ∈ (↑hfin.toFinset : Set (Ideal Γ(S, U.1))), ((id i : Ideal _) : Set _) := by
      intro x hx
      by_contra hx'
      exact hcon ⟨x, hx, fun p hp hxp => hx' (Set.mem_biUnion (by simpa using hp) hxp)⟩
    obtain ⟨i, hi, hle⟩ := (Ideal.subset_union_prime (s := hfin.toFinset) (f := id) ⊥ ⊥
      (fun i hi _ _ => (hfin.mem_toFinset.mp hi).1.1)).mp hsub
    exact hnot i (hfin.mem_toFinset.mp hi) hle
  refine ⟨a, ?_, ?_⟩
  · have key : ∀ x : Γ(S, U.1), x * a = 0 → x = 0 := by
      intro x hx
      have hxm : x ∈ sInf (Ideal.minimalPrimes (⊥ : Ideal Γ(S, U.1))) := by
        rw [Submodule.mem_sInf]
        intro p hp
        have hpp : Ideal.IsPrime p := hp.1.1
        have h0 : x * a ∈ p := by rw [hx]; exact p.zero_mem
        exact (hpp.mem_or_mem h0).resolve_right (ha p hp)
      rw [Ideal.sInf_minimalPrimes] at hxm
      obtain ⟨n, hn⟩ := hxm
      exact IsReduced.eq_zero x ⟨n, Ideal.mem_bot.mp hn⟩
    exact mem_nonZeroDivisors_iff.mpr ⟨fun x hx => key x (by rw [mul_comm]; exact hx), key⟩
  · intro s hs
    have hsU : s ∈ U.1 := S.basicOpen_le a hs
    obtain ⟨q, rfl⟩ : s ∈ Set.range hU.fromSpec := by rw [hU.range_fromSpec]; exact hsU
    have hq : q ∈ hU.fromSpec ⁻¹ᵁ S.basicOpen a := hs
    rw [hU.fromSpec_preimage_basicOpen] at hq
    by_contra hqS
    exact hq ((PrimeSpectrum.mem_vanishingIdeal _ _).mp haI q hqS)

private lemma isIso_app_of_le_of_isIso_restrict {X S : Scheme.{u}} (π : X ⟶ S) (S' : S.Opens)
    [IsIso (π ∣_ S')] (V : S.Opens) (hV : V ≤ S') : IsIso (π.app V) := by
  have hW : S'.ι ''ᵁ (S'.ι ⁻¹ᵁ V) = V := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    exact inf_eq_right.mpr hV
  have h1 : IsIso ((π ∣_ S').app (S'.ι ⁻¹ᵁ V)) := inferInstance
  rw [morphismRestrict_app] at h1
  have h3 : IsIso (X.presheaf.map (eqToHom (image_morphismRestrict_preimage π S' (S'.ι ⁻¹ᵁ V))).op) := by
    rw [eqToHom_op, eqToHom_map]; infer_instance
  have h2 := @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ h3 h1
  have key : ∀ W : S.Opens, W = V → IsIso (π.app W) → IsIso (π.app V) := by
    rintro W rfl h; exact h
  exact key _ hW h2

private lemma germ_app_ne_zero_of_mem_nonZeroDivisors {S X : Scheme.{u}} (π : X ⟶ S) (S' : S.Opens)
    (hXd : Dense ((π ⁻¹ᵁ S' : X.Opens) : Set X)) [IsIso (π ∣_ S')] (U : S.affineOpens)
    {d : Γ(S, U.1)} (hd : d ∈ nonZeroDivisors Γ(S, U.1)) (x : X) (hx : x ∈ π ⁻¹ᵁ U.1) :
    X.presheaf.germ (π ⁻¹ᵁ U.1) x hx (π.app U.1 d) ≠ 0 := by
  intro h0
  obtain ⟨W, hxW, iU, iV, hW⟩ := TopCat.Presheaf.germ_eq X.presheaf x hx hx (π.app U.1 d) 0
    (by rw [h0, map_zero])
  rw [map_zero] at hW
  obtain ⟨y, hyW, hyS'⟩ := hXd.inter_open_nonempty W W.isOpen ⟨x, hxW⟩
  have hyU : y ∈ π ⁻¹ᵁ U.1 := iU.le hyW
  have h1 : X.presheaf.germ (π ⁻¹ᵁ U.1) y hyU (π.app U.1 d) = 0 := by
    rw [← TopCat.Presheaf.germ_res_apply X.presheaf iU y hyW, hW, map_zero]
  have h1' : π.stalkMap y (S.presheaf.germ U.1 (π y) hyU d) = 0 :=
    (Scheme.Hom.germ_stalkMap_apply π U.1 y hyU d).trans h1
  have hiso : IsIso (π.stalkMap y) := by
    have e := morphismRestrictStalkMap π S' ⟨y, hyS'⟩
    have : MorphismProperty.isomorphisms CommRingCat ((π ∣_ S').stalkMap ⟨y, hyS'⟩) :=
      ((isIso_iff_isIso_stalkMap (π ∣_ S')).mp inferInstance).2 ⟨y, hyS'⟩
    exact (MorphismProperty.arrow_mk_iso_iff (MorphismProperty.isomorphisms CommRingCat) e).mp this
  have h2 : S.presheaf.germ U.1 (π y) hyU d = 0 := by
    apply (asIso (π.stalkMap y)).commRingCatIsoToRingEquiv.injective
    rw [map_zero]
    exact h1'
  letI : Algebra Γ(S, U.1) (S.presheaf.stalk (π y)) :=
    TopCat.Presheaf.algebra_section_stalk S.presheaf (⟨π y, hyU⟩ : U.1)
  haveI : IsLocalization.AtPrime (S.presheaf.stalk (π y)) (U.2.primeIdealOf ⟨π y, hyU⟩).asIdeal :=
    U.2.isLocalization_stalk ⟨π y, hyU⟩
  obtain ⟨⟨m, hm⟩, hmd⟩ := (IsLocalization.map_eq_zero_iff
    (U.2.primeIdealOf ⟨π y, hyU⟩).asIdeal.primeCompl (S.presheaf.stalk (π y)) d).mp h2
  have hm0 : m = 0 := (mem_nonZeroDivisors_iff.mp hd).2 m hmd
  exact hm (hm0 ▸ Ideal.zero_mem _)

private lemma eq_zero_of_mul_eq_zero_of_germ {S X : Scheme.{u}} (π : X ⟶ S) (S' : S.Opens)
    (hX : IsNormalScheme X) (hXd : Dense ((π ⁻¹ᵁ S' : X.Opens) : Set X)) [IsIso (π ∣_ S')]
    (U : S.affineOpens) {d : Γ(S, U.1)} (hd : d ∈ nonZeroDivisors Γ(S, U.1))
    (N : X.Opens) (hN : N ≤ π ⁻¹ᵁ U.1) (w z : Γ(X, N))
    (hw : ∀ x (hx : x ∈ N), X.presheaf.germ N x hx w = X.presheaf.germ (π ⁻¹ᵁ U.1) x (hN hx) (π.app U.1 d))
    (hwz : w * z = 0) : z = 0 := by
  apply TopCat.Presheaf.section_ext X.sheaf N
  intro x hx
  haveI := (hX x).1
  change X.presheaf.germ N x hx z = X.presheaf.germ N x hx 0
  rw [map_zero]
  have h1 : X.presheaf.germ N x hx w * X.presheaf.germ N x hx z = 0 := by
    rw [← map_mul, hwz, map_zero]
  rcases mul_eq_zero.mp h1 with h | h
  · rw [hw] at h
    exact absurd h (germ_app_ne_zero_of_mem_nonZeroDivisors π S' hXd U hd x (hN hx))
  · exact h

private lemma presheaf_map_map_eq {X : Scheme.{u}} {V₁ V₂ V₃ : X.Opens} (i : V₃ ⟶ V₂) (j : V₂ ⟶ V₁)
    (k : V₃ ⟶ V₁) (s : Γ(X, V₁)) :
    X.presheaf.map i.op (X.presheaf.map j.op s) = X.presheaf.map k.op s := by
  show (X.presheaf.map j.op ≫ X.presheaf.map i.op).hom s = _
  rw [← Functor.map_comp]
  rfl

private lemma exists_local_mul_eq {S X : Scheme.{u}} (π : X ⟶ S) (S' : S.Opens)
    (hX : IsNormalScheme X) (hXd : Dense ((π ⁻¹ᵁ S' : X.Opens) : Set X)) [IsIso (π ∣_ S')]
    (U : S.affineOpens) (t : FractionRing Γ(S, U.1)) (ht : IsIntegral Γ(S, U.1) t)
    (r c : Γ(S, U.1)) (hc : c ∈ nonZeroDivisors Γ(S, U.1))
    (hrc : t * algebraMap _ _ c = algebraMap _ _ r) (x : X) (hx : x ∈ π ⁻¹ᵁ U.1) :
    ∃ (N : X.Opens) (hN : N ≤ π ⁻¹ᵁ U.1) (_ : x ∈ N) (s : Γ(X, N)),
      X.presheaf.map (homOfLE hN).op (π.app U.1 c) * s =
        X.presheaf.map (homOfLE hN).op (π.app U.1 r) := by
  haveI := (hX x).1
  haveI := (hX x).2
  let φx : Γ(S, U.1) →+* X.presheaf.stalk x :=
    (X.presheaf.germ (π ⁻¹ᵁ U.1) x hx).hom.comp (π.app U.1).hom
  have hg : ∀ y : nonZeroDivisors Γ(S, U.1),
      IsUnit ((algebraMap (X.presheaf.stalk x) (FractionRing (X.presheaf.stalk x))).comp φx y) := by
    intro y
    refine isUnit_iff_ne_zero.mpr ?_
    rw [RingHom.comp_apply]
    refine (map_ne_zero_iff _ (IsFractionRing.injective (X.presheaf.stalk x)
      (FractionRing (X.presheaf.stalk x)))).mpr ?_
    exact germ_app_ne_zero_of_mem_nonZeroDivisors π S' hXd U y.2 x hx
  let L : FractionRing Γ(S, U.1) →+* FractionRing (X.presheaf.stalk x) := IsLocalization.lift hg
  have hL : (algebraMap (X.presheaf.stalk x) (FractionRing (X.presheaf.stalk x))).comp φx =
      L.comp (algebraMap _ _) := (IsLocalization.lift_comp hg).symm
  have hti : IsIntegral (X.presheaf.stalk x) (L t) := IsIntegral.map_of_comp_eq φx L hL ht
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hti
  have hdiv : φx c * y = φx r := by
    apply IsFractionRing.injective (X.presheaf.stalk x) (FractionRing (X.presheaf.stalk x))
    rw [map_mul, hy]
    have h1 := congrArg L hrc
    rw [map_mul] at h1
    have e1 : ∀ z, L (algebraMap _ _ z) =
        algebraMap (X.presheaf.stalk x) (FractionRing (X.presheaf.stalk x)) (φx z) := by
      intro z
      rw [← RingHom.comp_apply L, ← hL, RingHom.comp_apply]
    rw [e1, e1] at h1
    rw [mul_comm]
    exact h1
  obtain ⟨N₀, m₀, s₀, hs₀⟩ := TopCat.Presheaf.exists_germ_eq X.presheaf y
  have hmem : x ∈ N₀ ⊓ π ⁻¹ᵁ U.1 := ⟨m₀, hx⟩
  have hgerm : X.presheaf.germ (N₀ ⊓ π ⁻¹ᵁ U.1) x hmem
      (X.presheaf.map (homOfLE inf_le_right).op (π.app U.1 c) *
        X.presheaf.map (homOfLE inf_le_left).op s₀) =
      X.presheaf.germ (π ⁻¹ᵁ U.1) x hx (π.app U.1 r) := by
    rw [map_mul, TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply, hs₀]
    exact hdiv
  obtain ⟨W, hxW, iU, iV, hW⟩ := TopCat.Presheaf.germ_eq X.presheaf x hmem hx _ _ hgerm
  refine ⟨W, iV.le, hxW, X.presheaf.map iU.op (X.presheaf.map (homOfLE inf_le_left).op s₀), ?_⟩
  rw [map_mul, presheaf_map_map_eq iU (homOfLE inf_le_right) (homOfLE iV.le)] at hW
  exact hW

theorem normalization_canonical_general {S X : Scheme.{u}} [IsLocallyNoetherian S] [IsReduced S] (π : X ⟶ S)
    [QuasiCompact π] [QuasiSeparated π] (hX : IsNormalScheme X) (S' : S.Opens) (hS'd : Dense (S' : Set S))
    (hXd : Dense ((π ⁻¹ᵁ S' : X.Opens) : Set X)) [IsIso (π ∣_ S')] (U : S.affineOpens) :
    letI := (π.app U.1).hom.toAlgebra
    Nonempty (integralClosure Γ(S, U.1) Γ(X, π ⁻¹ᵁ U.1) ≃ₐ[Γ(S, U.1)]
      integralClosure Γ(S, U.1) (FractionRing Γ(S, U.1))) := by
  letI : Algebra Γ(S, U.1) Γ(X, π ⁻¹ᵁ U.1) := (π.app U.1).hom.toAlgebra
  classical
  obtain ⟨a, ha, haS'⟩ := exists_nonZeroDivisor_basicOpen_le_of_locallyNoetherian U S' hS'd
  have hU : IsAffineOpen U.1 := U.2
  have hiso : IsIso (π.app (S.basicOpen a)) := isIso_app_of_le_of_isIso_restrict π S' _ haS'
  have hle : π ⁻¹ᵁ S.basicOpen a ≤ π ⁻¹ᵁ U.1 := fun x hx => S.basicOpen_le a hx
  have hloc := hU.isLocalization_basicOpen a
  have hpow : ∀ y : Submonoid.powers a,
      IsUnit (algebraMap Γ(S, U.1) (FractionRing Γ(S, U.1)) y) := fun y =>
    IsLocalization.map_units (FractionRing Γ(S, U.1))
      (⟨y.1, (Submonoid.powers_le.mpr ha) y.2⟩ : nonZeroDivisors Γ(S, U.1))
  let Lz : Γ(S, S.basicOpen a) →+* FractionRing Γ(S, U.1) :=
    IsLocalization.lift (M := Submonoid.powers a) hpow
  let φ : Γ(X, π ⁻¹ᵁ U.1) →+* FractionRing Γ(S, U.1) :=
    Lz.comp ((inv (π.app (S.basicOpen a))).hom.comp (X.presheaf.map (homOfLE hle).op).hom)
  have hinvhom : ∀ z, (inv (π.app (S.basicOpen a))).hom ((π.app (S.basicOpen a)).hom z) = z := by
    intro z
    show (π.app (S.basicOpen a) ≫ inv (π.app (S.basicOpen a))).hom z = z
    rw [IsIso.hom_inv_id]
    rfl
  have hhominv : ∀ z, (π.app (S.basicOpen a)).hom ((inv (π.app (S.basicOpen a))).hom z) = z := by
    intro z
    show (inv (π.app (S.basicOpen a)) ≫ π.app (S.basicOpen a)).hom z = z
    rw [IsIso.inv_hom_id]
    rfl
  have hφA : ∀ x : Γ(S, U.1), φ (π.app U.1 x) = algebraMap _ _ x := by
    intro x
    have e := congrArg (fun g => g.hom x) (π.naturality (homOfLE (S.basicOpen_le a)).op)
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at e
    simp only [φ, RingHom.comp_apply]
    have e' : (X.presheaf.map (homOfLE hle).op).hom ((π.app U.1).hom x) =
        (π.app (S.basicOpen a)).hom ((S.presheaf.map (homOfLE (S.basicOpen_le a)).op).hom x) :=
      e.symm
    rw [e', hinvhom]
    exact IsLocalization.lift_eq hpow x
  have hLz : Function.Injective Lz := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨⟨r, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers a) z
    rw [IsLocalization.lift_mk'] at hz
    have h1 : algebraMap Γ(S, U.1) (FractionRing Γ(S, U.1)) r = 0 := (Units.mul_left_eq_zero _).mp hz
    have h2 : r = 0 := IsFractionRing.injective _ (FractionRing Γ(S, U.1)) (h1.trans (map_zero _).symm)
    subst h2
    exact IsLocalization.mk'_zero s
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro b hb
    have h1 : (inv (π.app (S.basicOpen a))).hom ((X.presheaf.map (homOfLE hle).op).hom b) = 0 :=
      hLz (by rw [map_zero]; exact hb)
    have h2 : (X.presheaf.map (homOfLE hle).op).hom b = 0 := by
      have := congrArg (π.app (S.basicOpen a)).hom h1
      rwa [map_zero, hhominv] at this
    have e : π ⁻¹ᵁ S.basicOpen a = X.basicOpen (π.app U.1 a) := Scheme.preimage_basicOpen π a
    have H : X.presheaf.map (homOfLE (X.basicOpen_le (π.app U.1 a))).op b = 0 := by
      have : X.presheaf.map (homOfLE (X.basicOpen_le (π.app U.1 a))).op =
          X.presheaf.map (homOfLE hle).op ≫ X.presheaf.map (eqToHom e.symm).op := by
        rw [← Functor.map_comp]; rfl
      rw [this]
      show (X.presheaf.map (eqToHom e.symm).op).hom ((X.presheaf.map (homOfLE hle).op).hom b) = 0
      rw [h2, map_zero]
    obtain ⟨n, hn⟩ := exists_pow_mul_eq_zero_of_res_basicOpen_eq_zero_of_isCompact X
      (QuasiCompact.isCompact_preimage (f := π) _ U.1.2 hU.isCompact) b (π.app U.1 a) H
    have hd : a ^ n ∈ nonZeroDivisors Γ(S, U.1) := pow_mem ha n
    exact eq_zero_of_mul_eq_zero_of_germ π S' hX hXd U hd (π ⁻¹ᵁ U.1) le_rfl
      (π.app U.1 (a ^ n)) b (fun x hx => rfl) (by rw [map_pow]; exact hn)
  have hsurj : ∀ t : FractionRing Γ(S, U.1), IsIntegral Γ(S, U.1) t → ∃ b, φ b = t := by
    intro t ht
    obtain ⟨⟨r, c⟩, hrc⟩ := IsLocalization.surj (nonZeroDivisors Γ(S, U.1)) t
    have hloc' := fun (x : (π ⁻¹ᵁ U.1 : Set X)) =>
      exists_local_mul_eq π S' hX hXd U t ht r c c.2 hrc x.1 x.2
    choose N hN hxN s hs using hloc'
    have hcover : π ⁻¹ᵁ U.1 ≤ iSup N := fun x hx =>
      TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hxN ⟨x, hx⟩⟩
    have hcompat : TopCat.Presheaf.IsCompatible X.presheaf N s := by
      intro i j
      change X.presheaf.map (TopologicalSpace.Opens.infLELeft (N i) (N j)).op (s i) =
        X.presheaf.map (TopologicalSpace.Opens.infLERight (N i) (N j)).op (s j)
      have hij : N i ⊓ N j ≤ π ⁻¹ᵁ U.1 := fun x hx => hN i hx.1
      have ei := congrArg (fun z => X.presheaf.map (TopologicalSpace.Opens.infLELeft (N i) (N j)).op z) (hs i)
      have ej := congrArg (fun z => X.presheaf.map (TopologicalSpace.Opens.infLERight (N i) (N j)).op z) (hs j)
      dsimp only at ei ej
      rw [map_mul, presheaf_map_map_eq _ _ (homOfLE hij), presheaf_map_map_eq _ _ (homOfLE hij)] at ei ej
      rw [← sub_eq_zero]
      refine eq_zero_of_mul_eq_zero_of_germ π S' hX hXd U c.2 (N i ⊓ N j) hij
        (X.presheaf.map (homOfLE hij).op (π.app U.1 c)) _ (fun x hx => ?_) ?_
      · exact TopCat.Presheaf.germ_res_apply X.presheaf (homOfLE hij) x hx _
      · rw [mul_sub]
        exact (congrArg₂ (· - ·) ei ej).trans (sub_self _)
    obtain ⟨b₀, hb₀, -⟩ := TopCat.Sheaf.existsUnique_gluing' X.sheaf N (π ⁻¹ᵁ U.1)
      (fun i => homOfLE (hN i)) hcover s hcompat
    let b : Γ(X, π ⁻¹ᵁ U.1) := b₀
    have hb : ∀ i, X.presheaf.map (homOfLE (hN i)).op b = s i := hb₀
    have hcb : π.app U.1 c * b = π.app U.1 r := by
      apply TopCat.Sheaf.eq_of_locally_eq' X.sheaf N (π ⁻¹ᵁ U.1) (fun i => homOfLE (hN i)) hcover
      intro i
      change X.presheaf.map (homOfLE (hN i)).op (π.app U.1 c * b) =
        X.presheaf.map (homOfLE (hN i)).op (π.app U.1 r)
      rw [map_mul, hb i]
      exact hs i
    refine ⟨b, ?_⟩
    have h1 := congrArg φ hcb
    rw [map_mul, hφA, hφA, ← hrc] at h1
    have hu : IsUnit (algebraMap Γ(S, U.1) (FractionRing Γ(S, U.1)) c) := IsLocalization.map_units _ c
    exact hu.mul_left_cancel (h1.trans (mul_comm _ _))
  let φA : Γ(X, π ⁻¹ᵁ U.1) →ₐ[Γ(S, U.1)] FractionRing Γ(S, U.1) :=
    { φ with commutes' := fun x => hφA x }
  refine ⟨AlgEquiv.ofBijective ((φA.comp (integralClosure _ _).val).codRestrict (integralClosure _ _)
      (fun x => x.2.map φA)) ⟨?_, ?_⟩⟩
  · intro x y hxy
    apply Subtype.ext
    apply hinj
    exact congrArg Subtype.val hxy
  · rintro ⟨t, ht⟩
    obtain ⟨b, hb⟩ := hsurj t ht
    have hbi : IsIntegral Γ(S, U.1) b :=
      (isIntegral_algHom_iff φA hinj).mp (by rw [show φA b = t from hb]; exact ht)
    exact ⟨⟨b, hbi⟩, Subtype.ext hb⟩

theorem normalization_sections {S X : Scheme.{u}} [IsLocallyNoetherian S] [IsReduced S] (π : X ⟶ S)
    [QuasiCompact π] [QuasiSeparated π] (hX : IsNormalScheme X) (S' : S.Opens) (hS'd : Dense (S' : Set S))
    (hXd : Dense ((π ⁻¹ᵁ S' : X.Opens) : Set X)) [IsIso (π ∣_ S')] (U : S.affineOpens)
    (q : π.normalization ⟶ S) (hq : q = π.fromNormalization) :
    letI := (q.app U.1).hom.toAlgebra
    Nonempty (Γ(π.normalization, q ⁻¹ᵁ U.1) ≃ₐ[Γ(S, U.1)]
      integralClosure Γ(S, U.1) (FractionRing Γ(S, U.1))) := by
  subst hq
  letI : Algebra Γ(S, U.1) Γ(X, π ⁻¹ᵁ U.1) := (π.app U.1).hom.toAlgebra
  letI : Algebra Γ(S, U.1) Γ(π.normalization, π.fromNormalization ⁻¹ᵁ U.1) :=
    (π.fromNormalization.app U.1).hom.toAlgebra
  obtain ⟨e₁⟩ := normalization_canonical_general π hX S' hS'd hXd U
  let e : Γ(π.normalization, π.fromNormalization ⁻¹ᵁ U.1) ≃+*
      integralClosure Γ(S, U.1) Γ(X, π ⁻¹ᵁ U.1) :=
    (π.normalizationObjIso U.2).commRingCatIsoToRingEquiv
  refine ⟨(AlgEquiv.ofRingEquiv (f := e) ?_).trans e₁⟩
  intro x
  show (π.normalizationObjIso U.2).hom.hom ((π.fromNormalization.app U.1).hom x) = _
  rw [Scheme.Hom.fromNormalization_app π U.2]
  show ((π.normalizationObjIso U.2).inv ≫ (π.normalizationObjIso U.2).hom).hom (algebraMap _ _ x) = _
  rw [Iso.inv_hom_id]
  rfl

theorem normalization_sections_of_isFinite {S X : Scheme.{u}} [IsLocallyNoetherian S] [IsReduced S] (π : X ⟶ S)
    [IsFinite π] (hX : IsNormalScheme X) (S' : S.Opens) (hS'd : Dense (S' : Set S))
    (hXd : Dense ((π ⁻¹ᵁ S' : X.Opens) : Set X)) [IsIso (π ∣_ S')] (U : S.affineOpens) :
    letI := (π.app U.1).hom.toAlgebra
    Nonempty (Γ(X, π ⁻¹ᵁ U.1) ≃ₐ[Γ(S, U.1)] integralClosure Γ(S, U.1) (FractionRing Γ(S, U.1))) := by
  letI : Algebra Γ(S, U.1) Γ(X, π ⁻¹ᵁ U.1) := (π.app U.1).hom.toAlgebra
  obtain ⟨e₁⟩ := normalization_canonical_general π hX S' hS'd hXd U
  haveI : Module.Finite Γ(S, U.1) Γ(X, π ⁻¹ᵁ U.1) := IsFinite.finite_app π U.1 U.2
  let e₀ : Γ(X, π ⁻¹ᵁ U.1) ≃ₐ[Γ(S, U.1)] integralClosure Γ(S, U.1) Γ(X, π ⁻¹ᵁ U.1) :=
    AlgEquiv.ofBijective ((AlgHom.id Γ(S, U.1) Γ(X, π ⁻¹ᵁ U.1)).codRestrict
      (integralClosure Γ(S, U.1) Γ(X, π ⁻¹ᵁ U.1)) (fun x => IsIntegral.of_finite Γ(S, U.1) x))
      ⟨fun x y h => congrArg Subtype.val h, fun y => ⟨y.1, Subtype.ext rfl⟩⟩
  exact ⟨e₀.trans e₁⟩

theorem integralClosure_algHom_apply_eq {A : Type u} [CommRing A]
    (h : integralClosure A (FractionRing A) →ₐ[A] integralClosure A (FractionRing A))
    (x : integralClosure A (FractionRing A)) : h x = x := by
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj (nonZeroDivisors A) (x : FractionRing A)
  have hsx : (s : A) • x = algebraMap A (integralClosure A (FractionRing A)) a := by
    apply Subtype.ext
    simp only [Subalgebra.coe_smul, Subalgebra.coe_algebraMap, Algebra.smul_def]
    rw [mul_comm]; exact hs
  have key : (s : A) • h x = (s : A) • x := by
    rw [← map_smul, hsx, AlgHom.commutes]
  have hu : IsUnit (algebraMap A (FractionRing A) s) := IsLocalization.map_units _ s
  apply Subtype.ext
  have := congrArg Subtype.val key
  simp only [Subalgebra.coe_smul, Algebra.smul_def] at this
  exact hu.mul_left_cancel this

theorem bijective_of_algEquiv_integralClosure {A B C : Type u} [CommRing A] [CommRing B] [CommRing C] [Algebra A B]
    [Algebra A C]
    (eB : B ≃ₐ[A] integralClosure A (FractionRing A)) (eC : C ≃ₐ[A] integralClosure A (FractionRing A))
    (g : B →ₐ[A] C) : Function.Bijective g := by
  have hg : ∀ b, eC (g b) = eB b := fun b => by
    have := integralClosure_algHom_apply_eq
      ((eC.toAlgHom.comp g).comp eB.symm.toAlgHom) (eB b)
    simpa using this
  have : (g : B → C) = eC.symm ∘ eB := by
    funext b
    apply eC.injective
    simp [hg]
  rw [this]
  exact eC.symm.bijective.comp eB.bijective

end Desingularization.FunctorialResolution.NormalizationExistence
