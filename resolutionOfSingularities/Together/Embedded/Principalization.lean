import Mathlib
import Desingularization.Statements
import Desingularization.Theorems.Principalization
import Desingularization.Theorems.SingularLocus
import Desingularization.Theorems.QuasiExcellentBases
import Desingularization.KummerCovers.MultiplicityBounds.RegularSystemOfParameters
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Together.Embedded.PLeaves
import Together.Embedded.PLeaves.IdealAt
import Together.Embedded.PLeaves.Spread
import Together.Embedded.PLeaves.Snc
import Together.Embedded.PLeaves.FirstBlowup

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Together.Embedded

open Desingularization

theorem idealSheafComapTheorem : IdealSheafComapTheorem.{u} :=
  fun _ _ I f U V e => Scheme.IdealSheafData.comap_ideal_eq_map_appLE I f U V e

theorem principalization_isIso_restrict_of_le {X Y : Scheme.{u}} (f : X ⟶ Y) {U V : Y.Opens} (h : V ≤ U)
    (hU : IsIso (f ∣_ U)) : IsIso (f ∣_ V) := by
  have h1 : IsIso ((f ∣_ U) ∣_ (U.ι ⁻¹ᵁ V)) :=
    IsZariskiLocalAtTarget.restrict (P := MorphismProperty.isomorphisms Scheme) hU _
  have h2 := ((MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff
    (morphismRestrictRestrict f U (U.ι ⁻¹ᵁ V))).mp h1
  have hV : U.ι ''ᵁ (U.ι ⁻¹ᵁ V) = V := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_eq_right.mpr h]
  rw [hV] at h2
  exact h2

theorem principalization_notMem_of_isField {W : Scheme.{u}} (Z : TopologicalSpace.Closeds W) (w : W)
    (h : IsStrictNormalCrossingsAt (Scheme.IdealSheafData.vanishingIdeal Z) w)
    (hf : IsField (W.presheaf.stalk w)) : w ∉ (Z : Set W) := by
  intro hw
  obtain ⟨_, U, hwU, n, f, S, hrsop, hD⟩ := h
  have hn : n = 0 := by
    have := hrsop.2
    rw [ringKrullDim_eq_zero_of_isField hf] at this
    exact_mod_cast this
  subst hn
  have hS : S = ∅ := Finset.eq_empty_of_isEmpty S
  subst hS
  rw [Finset.prod_empty, Ideal.span_singleton_one] at hD
  have hsupp : w ∈ (Scheme.IdealSheafData.vanishingIdeal Z).support :=
    (Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal.mpr le_rfl) hw
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem hwU, Scheme.mem_zeroLocus_iff] at hsupp
  exact hsupp 1 (by rw [hD]; trivial) (by rw [Scheme.basicOpen_one]; exact hwU)

theorem locallyMonomialPrincipalizationAssembly_of (hFT : FiniteTypeQuasiExcellentTheorem.{u})
    (hG : ResidueFieldFiniteGenerationTheorem.{u}) (hFF : FFiniteFiniteGenerationTheorem.{u}) :
    LocallyMonomialPrincipalizationAssembly.{u} := by
  intro hSpread hRestr hEqOn hTrans hInv hBd hS hE hCh hP X hQ hR I E hI hE0
  obtain ⟨hN, hQE, hFx⟩ := hQ
  have hSingClosed : IsClosed (singularLocus X) := isClosed_singularLocus hQE
  let B : TopologicalSpace.Closeds X :=
    ⟨(I.support : Set X) ∪ (E : Set X) ∪ singularLocus X,
      (I.support.isClosed.union E.isClosed).union hSingClosed⟩
  obtain ⟨X₁, π₁, hπ₁⟩ := hE X I
  have : IsProper π₁ := hP X X₁ π₁ I hπ₁
  have : IsLocallyNoetherian X₁ := LocallyOfFiniteType.isLocallyNoetherian π₁
  have : CompactSpace X₁ := QuasiCompact.compactSpace_of_compactSpace π₁
  have hN₁ : IsNoetherian X₁ := {}
  have hR₁ : IsReduced X₁ := isReduced_of_hasAffineBlowupCharts (hCh X X₁ π₁ I hπ₁)
  have hFX₁ : ∀ x : X₁, HasFFiniteResidueFieldAt X₁ x := hasFFiniteResidueFieldAt_of_lft hG hFF π₁ hFx
  have hQE₁ : IsQuasiExcellent X₁ := by
    refine isQuasiExcellent_of_lft_of_ring π₁ hQE fun U hU C _ _ _ => hFT _ C hU ?_
    have hoi : IsOpenImmersion U.2.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec U.2
    have hlft : LocallyOfFiniteType U.2.fromSpec := locallyOfFiniteType_of_isOpenImmersion U.2.fromSpec
    have hsp : ∀ x : Spec Γ(X, U.1), HasFFiniteResidueFieldAt (Spec Γ(X, U.1)) x :=
      fun x => hasFFiniteResidueFieldAt_of_lft hG hFF U.2.fromSpec hFx x
    exact hasFFiniteResidueFields_of_spec _ hsp
  let B₁ : TopologicalSpace.Closeds X₁ := preimageCloseds π₁ B
  obtain ⟨hB₁int, hB₁sing⟩ := hBd hInv X X₁ π₁ I E B ⟨hN, hQE, hFx⟩ hR hπ₁ hI hE0 rfl
  obtain ⟨J, W, π₂, hJB, hπ₂, hprop₂, hregW, hsncW, -, U₂, hU₂, hiso₂⟩ :=
    hS X₁ hQE₁ hR₁ B₁ hB₁sing hB₁int fun x _ => hFX₁ x
  have : ∀ w : W, _root_.IsReduced (W.presheaf.stalk w) := by
    intro w
    have := hregW w
    have : IsDomain (W.presheaf.stalk w) := Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.isDomain_of_isRegularLocalRing _
    infer_instance
  have hRW : IsReduced W := isReduced_of_isReduced_stalk W
  have : IsProper π₂ := hprop₂
  have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian π₂
  let Z : TopologicalSpace.Closeds W := preimageCloseds (π₂ ≫ π₁) B
  have hsncZ : IsStrictNormalCrossings (Scheme.IdealSheafData.vanishingIdeal Z) := hsncW
  have hK : IsEffectiveCartier (I.comap (π₂ ≫ π₁)) := by
    rw [Scheme.IdealSheafData.comap_comp]
    refine isEffectiveCartier_comap_of_isField idealSheafComapTheorem π₂ hπ₁.1 fun w hw hmem => ?_
    apply principalization_notMem_of_isField Z w (hsncZ w) hw
    rw [Scheme.IdealSheafData.support_comap] at hmem
    exact Or.inl (Or.inl hmem)
  have hloc : ∀ w : W,
      IsLocallyMonomialAt (Scheme.IdealSheafData.vanishingIdeal Z) (I.comap (π₂ ≫ π₁)) w := by
    intro w
    obtain ⟨hreg, U, hwU, n, f, S, hrsop, hDU⟩ := hsncZ w
    obtain ⟨V, g, hwV, hg, hKV⟩ := hK w
    have hat : idealAt (I.comap (π₂ ≫ π₁)) w = Ideal.span {W.presheaf.germ V.1 w hwV g} := by
      rw [idealAt_eq_map_germ _ V w hwV, hKV, Ideal.map_span, Set.image_singleton]
    have hKsupp : (I.comap (π₂ ≫ π₁)).support ≤ Z := by
      intro z hz
      rw [Scheme.IdealSheafData.support_comap] at hz
      exact Or.inl (Or.inl hz)
    have hDle : Scheme.IdealSheafData.vanishingIdeal Z ≤ (I.comap (π₂ ≫ π₁)).radical := by
      rw [← Scheme.IdealSheafData.vanishingIdeal_support]
      exact Scheme.IdealSheafData.vanishingIdeal_antimono hKsupp
    have hprodU : ∏ i ∈ S, f i ∈ (I.comap (π₂ ≫ π₁)).radical.ideal U :=
      hDle U (by rw [hDU]; exact Ideal.subset_span rfl)
    rw [Scheme.IdealSheafData.radical_ideal] at hprodU
    obtain ⟨m, hm⟩ := hprodU
    have hrad : ∏ i ∈ S, (W.presheaf.germ U.1 w hwU).hom (f i) ∈
        (Ideal.span {(W.presheaf.germ V.1 w hwV).hom g}).radical := by
      refine ⟨m, ?_⟩
      rw [← hat, idealAt_eq_map_germ _ U w hwU, ← map_prod, ← map_pow]
      exact Ideal.mem_map_of_mem _ hm
    have := hreg
    have : IsDomain (W.presheaf.stalk w) := Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.isDomain_of_isRegularLocalRing _
    obtain ⟨a, e, ha, hge⟩ :=
      Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.eq_unit_mul_prod_pow_of_prod_mem_radical hrsop S _ hrad
    have hgh : idealAt (I.comap (π₂ ≫ π₁)) w =
        Ideal.span {(W.presheaf.germ U.1 w hwU).hom (∏ i, f i ^ a i)} := by
      rw [hat, hge, map_prod]
      simp only [map_pow]
      rw [Ideal.span_singleton_mul_left_unit e.isUnit]
    obtain ⟨t, ht, hKt⟩ := hSpread W (I.comap (π₂ ≫ π₁)) U w hwU (∏ i, f i ^ a i) hgh
    obtain ⟨hrsop', hDt⟩ :=
      hRestr W (Scheme.IdealSheafData.vanishingIdeal Z) w U hwU n f S hrsop hDU t ht
    refine ⟨W.affineBasicOpen t, ht, n, fun i => W.presheaf.map (homOfLE (W.basicOpen_le t)).op (f i), S, a,
      hrsop', ha, hDt, ?_⟩
    rw [hKt, map_prod]
    simp only [map_pow]
    rfl
  have hP5 : ∀ U : X.Opens, (∀ x ∈ U, IsInvertibleAt I x ∧
      IsStrictNormalCrossingsAt (Scheme.IdealSheafData.vanishingIdeal (I.support ⊔ E)) x) →
      IsIso ((π₂ ≫ π₁) ∣_ U) := by
    intro U hU
    have h1 : IsIso (π₁ ∣_ U) := hInv X X₁ π₁ I hπ₁ U fun y hy => (hU y hy).1
    let Vr : X.Opens := ⟨(singularLocus X)ᶜ, hSingClosed.isOpen_compl⟩
    have hEq : ((I.support ⊔ E : TopologicalSpace.Closeds X) : Set X) ∩ Vr = (B : Set X) ∩ Vr := by
      ext x
      simp only [TopologicalSpace.Closeds.coe_sup, Set.mem_inter_iff, Set.mem_union, B, Vr,
        TopologicalSpace.Opens.coe_mk, TopologicalSpace.Closeds.coe_mk, Set.mem_compl_iff]
      tauto
    have hsub : π₁ ⁻¹ᵁ U ≤ U₂ := by
      intro z hz
      have hx := hU (π₁.base z) hz
      have hxV : π₁.base z ∈ Vr := fun hs => hs hx.2.1
      have hBsnc := hEqOn X (I.support ⊔ E) B Vr hEq (π₁.base z) hxV hx.2
      have hz₂ : z ∈ (U₂ : Set X₁) := by
        rw [hU₂]
        exact (hTrans X₁ X π₁ U h1 B₁ B (fun _ _ => Iff.rfl) z hz).mpr hBsnc
      exact hz₂
    have h2 : IsIso (π₂ ∣_ (π₁ ⁻¹ᵁ U)) := principalization_isIso_restrict_of_le π₂ hsub hiso₂
    rw [morphismRestrict_comp]
    exact IsIso.comp_isIso' h2 h1
  exact ⟨B, X₁, W, π₁, J, π₂, rfl, hπ₁, hπ₂, hJB, inferInstance, hregW, hK, hsncZ, hloc, hP5⟩

theorem locallyMonomialPrincipalizationOfMain_of (hFT : FiniteTypeQuasiExcellentTheorem.{u})
    (hG : ResidueFieldFiniteGenerationTheorem.{u}) (hFF : FFiniteFiniteGenerationTheorem.{u})
    (hInv : BlowupIsIsoOverInvertibleLocus.{u}) : LocallyMonomialPrincipalizationOfMain.{u} :=
  locallyMonomialPrincipalizationAssembly_of hFT hG hFF stalkGeneratorSpreads sncChartRestrictsToBasicOpen
    sncAtOfEqOnOpen sncAtTransport hInv firstBlowupBoundary

theorem principalization_frobenius_finite (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime]
    [CharP k p] : (frobenius k p).Finite :=
  RingHom.Finite.of_surjective _ (PerfectRing.bijective_frobenius (R := k) (p := p)).2

theorem locallyMonomialPrincipalizationPerfectFieldOfGeneral_of (hFT : FiniteTypeQuasiExcellentTheorem.{u})
    (hG : ResidueFieldFiniteGenerationTheorem.{u}) (hFF : FFiniteFiniteGenerationTheorem.{u})
    (hPF : ∀ (K : Type u) [Field K] [PerfectField K], IsQuasiExcellentRing K) :
    LocallyMonomialPrincipalizationPerfectFieldOfGeneral.{u} := by
  intro hP k _ _ X p _ _ hR I E hI hE
  have hK : ∀ (q : ℕ) [Fact q.Prime] [CharP k q], (frobenius k q).Finite :=
    fun q _ _ => principalization_frobenius_finite k q
  have hFk : ∀ x : Spec (CommRingCat.of k), HasFFiniteResidueFieldAt _ x :=
    hasFFiniteResidueFieldAt_spec_field k hK
  have hFX : ∀ x : X, HasFFiniteResidueFieldAt X x := hasFFiniteResidueFieldAt_of_lft hG hFF p hFk
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  have hN : IsNoetherian X := {}
  have hFkr : HasFFiniteResidueFields k := hasFFiniteResidueFields_of_spec k hFk
  have hQEk : IsQuasiExcellent (Spec (CommRingCat.of k)) := by
    intro x
    refine ⟨⟨⊤, isAffineOpen_top _⟩, trivial, ?_⟩
    let e := (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv
    let _ : Algebra k Γ(Spec (CommRingCat.of k), ⊤) := e.symm.toRingHom.toAlgebra
    have : Algebra.FiniteType k Γ(Spec (CommRingCat.of k), ⊤) :=
      RingHom.FiniteType.of_surjective e.symm.toRingHom e.symm.surjective
    exact hFT k _ (hPF k) hFkr
  have hQE : IsQuasiExcellent X := by
    refine isQuasiExcellent_of_lft_of_ring p hQEk fun U hU C _ _ _ => hFT _ C hU ?_
    have hoi : IsOpenImmersion U.2.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec U.2
    have hlft : LocallyOfFiniteType U.2.fromSpec := locallyOfFiniteType_of_isOpenImmersion U.2.fromSpec
    have hsp : ∀ x : Spec Γ(Spec (CommRingCat.of k), U.1),
        HasFFiniteResidueFieldAt (Spec Γ(Spec (CommRingCat.of k), U.1)) x :=
      fun x => hasFFiniteResidueFieldAt_of_lft hG hFF U.2.fromSpec hFk x
    exact hasFFiniteResidueFields_of_spec _ hsp
  exact hP X ⟨hN, hQE, hFX⟩ hR I E hI hE

end Together.Embedded
