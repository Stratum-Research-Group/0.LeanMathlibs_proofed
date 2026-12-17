import Mathlib
import Desingularization.Statements
import Desingularization.Theorems.SingularLocus
import Desingularization.Theorems.QuasiExcellentBases

open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization

theorem isReduced_of_hasAffineBlowupCharts {X W : Scheme.{u}} [IsReduced X] {π : W ⟶ X}
    {J : X.IdealSheafData} (h : HasAffineBlowupCharts π J) : IsReduced W := by
  suffices H : ∀ w : W, _root_.IsReduced (W.presheaf.stalk w) from isReduced_of_isReduced_stalk W
  intro w
  obtain ⟨_, ⟨U, hU, rfl⟩, hwU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (π w)) isOpen_univ
  obtain ⟨m, g, -, V, hV, he⟩ := h ⟨U, hU⟩
  have hw : w ∈ ⨆ i, V i := by rw [hV]; exact hwU
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hw
  obtain ⟨e, -⟩ := he i
  have : _root_.IsReduced (affineBlowupAlgebra g i) :=
    isReduced_of_injective (affineBlowupAlgebra g i).val Subtype.val_injective
  have : _root_.IsReduced (CommRingCat.of (affineBlowupAlgebra g i)) := by dsimp; infer_instance
  have hVr : IsReduced (V i).toScheme := isReduced_of_isOpenImmersion e.hom
  have hs : _root_.IsReduced ((V i).toScheme.presheaf.stalk ⟨w, hi⟩) :=
    @isReduced_stalk_of_isReduced _ hVr _
  exact isReduced_of_injective ((V i).stalkIso ⟨w, hi⟩).inv.hom
    ((ConcreteCategory.bijective_of_isIso ((V i).stalkIso ⟨w, hi⟩).inv).injective)

theorem isRegularLocalRing_stalk_iff_of_isOpenImmersion {Y Z : Scheme.{u}} (f : Y ⟶ Z) [IsOpenImmersion f]
    (y : Y) : IsRegularLocalRing (Z.presheaf.stalk (f y)) ↔ IsRegularLocalRing (Y.presheaf.stalk y) := by
  let e := (asIso (f.stalkMap y)).commRingCatIsoToRingEquiv
  exact ⟨fun _ => IsRegularLocalRing.of_ringEquiv e, fun _ => IsRegularLocalRing.of_ringEquiv e.symm⟩

theorem isRegularLocalRing_stalk_iff_of_isBlowup {W X : Scheme.{u}} {π : W ⟶ X} {J : X.IdealSheafData}
    (hπ : IsBlowup π J) (w : W) (hw : π w ∉ J.support) :
    IsRegularLocalRing (W.presheaf.stalk w) ↔ IsRegularLocalRing (X.presheaf.stalk (π w)) := by
  let U : X.Opens := J.support.compl
  have hU : ∀ x ∈ U, x ∉ J.support := fun x hx => hx
  have := isIso_morphismRestrict_of_isBlowup hπ U hU
  let w' : (π ⁻¹ᵁ U).toScheme := ⟨w, hw⟩
  have h1 := isRegularLocalRing_stalk_iff_of_isOpenImmersion (π ⁻¹ᵁ U).ι w'
  have h2 := isRegularLocalRing_stalk_iff_of_isOpenImmersion ((π ∣_ U) ≫ U.ι) w'
  have hg : ((π ∣_ U) ≫ U.ι) w' = π w := by
    rw [morphismRestrict_ι]
    rfl
  rw [hg] at h2
  have hι : (π ⁻¹ᵁ U).ι w' = w := rfl
  rw [hι] at h1
  exact h1.trans h2.symm

theorem interior_support_eq_empty_of_isEffectiveCartier {Y : Scheme.{u}} [IsReduced Y] {D : Y.IdealSheafData}
    (hD : IsEffectiveCartier D) : interior (D.support : Set Y) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun y hy => ?_
  have hZ := irreducibleComponent_mem_irreducibleComponents y
  have hirr : IsIrreducible (irreducibleComponent y) := isIrreducible_irreducibleComponent
  have hgen := hirr.isGenericPoint_genericPoint_closure
  rw [isClosed_irreducibleComponent.closure_eq] at hgen
  have hsp : hirr.genericPoint ⤳ y := hgen.specializes mem_irreducibleComponent
  have hηint : hirr.genericPoint ∈ interior (D.support : Set Y) := hsp.mem_open isOpen_interior hy
  have hF : IsField (Y.presheaf.stalk hirr.genericPoint) :=
    isField_stalk_of_closure_mem_irreducibleComponents Y _ (by rw [isGenericPoint_def.mp hgen]; exact hZ)
  obtain ⟨U, f, hyU, hf, hUf⟩ := hD y
  have hηU : hirr.genericPoint ∈ U.1 := hsp.mem_open U.1.2 hyU
  have hηS : hirr.genericPoint ∈ D.support := interior_subset hηint
  rw [Scheme.IdealSheafData.mem_support_iff_of_mem hηU, Scheme.mem_zeroLocus_iff] at hηS
  have hnu : ¬ IsUnit (Y.presheaf.germ U.1 hirr.genericPoint hηU f) := by
    intro hu
    exact hηS f (by rw [hUf]; exact Ideal.subset_span rfl) ((Y.mem_basicOpen f hirr.genericPoint hηU).2 hu)
  have h0 : Y.presheaf.germ U.1 hirr.genericPoint hηU f = 0 := by
    by_contra hne
    let _ := hF.toField
    exact hnu (isUnit_iff_ne_zero.2 hne)
  let _ := Y.presheaf.algebra_section_stalk ⟨hirr.genericPoint, hηU⟩
  have hloc := U.2.isLocalization_stalk ⟨hirr.genericPoint, hηU⟩
  obtain ⟨⟨s, hs⟩, hsf⟩ := (IsLocalization.map_eq_zero_iff
    (U.2.primeIdealOf ⟨hirr.genericPoint, hηU⟩).asIdeal.primeCompl
    (Y.presheaf.stalk hirr.genericPoint) f).1 h0
  have hs0 : s = 0 := (mem_nonZeroDivisors_iff.1 hf).1 s (by rw [mul_comm]; simpa using hsf)
  exact hs (hs0 ▸ Ideal.zero_mem _)

def IdealSheafComapTheorem : Prop :=
  ∀ (X Y : Scheme.{u}) (I : Y.IdealSheafData) (f : X ⟶ Y) (U : Y.affineOpens) (V : X.affineOpens)
    (e : (V : X.Opens) ≤ f ⁻¹ᵁ (U : Y.Opens)),
    (I.comap f).ideal V = (I.ideal U).map (f.appLE (U : Y.Opens) (V : X.Opens) e).hom

lemma isField_stalk_fromSpec_of_minimal {X : Scheme.{u}} [IsReduced X] {V : X.Opens} (hV : IsAffineOpen V)
    (p : Ideal Γ(X, V)) (hp : p ∈ minimalPrimes Γ(X, V)) :
    IsField (X.presheaf.stalk (hV.fromSpec ⟨p, hp.1.1⟩)) := by
  have hy : hV.fromSpec ⟨p, hp.1.1⟩ ∈ V := hV.range_fromSpec.subset ⟨_, rfl⟩
  have hloc := hV.isLocalization_stalk ⟨_, hy⟩
  let := X.presheaf.algebra_section_stalk ⟨_, hy⟩
  have hq : hV.primeIdealOf ⟨_, hy⟩ = ⟨p, hp.1.1⟩ := primeIdealOf_fromSpec_eq hV _ hy
  have : p.IsPrime := hp.1.1
  have : Ring.KrullDimLE 0 (Localization.AtPrime p) := .of_isLocalization p hp _
  have hF : IsField (Localization.AtPrime p) := Ring.KrullDimLE.isField_of_isReduced
  rw [hq] at hloc
  have hloc' : IsLocalization.AtPrime (X.presheaf.stalk (hV.fromSpec ⟨p, hp.1.1⟩)) p := hloc
  let e := IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p)
    (X.presheaf.stalk (hV.fromSpec ⟨p, hp.1.1⟩))
  exact MulEquiv.isField hF e.symm.toMulEquiv

theorem isEffectiveCartier_comap_of_isField (hC : IdealSheafComapTheorem.{u}) {W Y : Scheme.{u}} [IsReduced W]
    (g : W ⟶ Y) {D : Y.IdealSheafData} (hD : IsEffectiveCartier D)
    (hgen : ∀ w : W, IsField (W.presheaf.stalk w) → g w ∉ D.support) : IsEffectiveCartier (D.comap g) := by
  intro w
  obtain ⟨U, f, hwU, hf, hUf⟩ := hD (g w)
  obtain ⟨_, ⟨V, hV, rfl⟩, hwV, hVU⟩ :=
    W.isBasis_affineOpens.exists_subset_of_mem_open (show w ∈ (g ⁻¹ᵁ U.1 : W.Opens) from hwU) (g ⁻¹ᵁ U.1).2
  have e : (V : W.Opens) ≤ g ⁻¹ᵁ U.1 := hVU
  have hV' : IsAffineOpen V := hV
  have hI : (D.comap g).ideal ⟨V, hV⟩ = Ideal.span {(g.appLE U.1 V e).hom f} := by
    rw [hC W Y D g U ⟨V, hV⟩ e, hUf, Ideal.map_span, Set.image_singleton]
  refine ⟨⟨V, hV⟩, (g.appLE U.1 V e).hom f, hwV, ?_, hI⟩
  rw [mem_nonZeroDivisors_iff]
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;>
  · by_contra hx0
    have hnil : ¬ IsNilpotent x := fun h => hx0 h.eq_zero
    rw [← mem_nilradical, nilradical_eq_sInf, Submodule.mem_sInf] at hnil
    push Not at hnil
    obtain ⟨q, hq, hxq⟩ := hnil
    have : Ideal.IsPrime (q : Ideal Γ(W, V)) := hq
    obtain ⟨p, hp, hpq⟩ := Ideal.exists_minimalPrimes_le (J := (q : Ideal Γ(W, V))) bot_le
    have hxp : x ∉ p := fun h => hxq (hpq h)
    have := hp.1.1
    have hfp : (g.appLE U.1 V e).hom f ∈ p := by
      have h0 : x * (g.appLE U.1 V e).hom f ∈ p := by
        first | rw [hx]; exact p.zero_mem | rw [mul_comm, hx]; exact p.zero_mem
      exact (this.mem_or_mem h0).resolve_left hxp
    have hy : hV'.fromSpec ⟨p, hp.1.1⟩ ∈ V := hV'.range_fromSpec.subset ⟨_, rfl⟩
    apply hgen _ (isField_stalk_fromSpec_of_minimal hV' p hp)
    have hmem : hV'.fromSpec ⟨p, hp.1.1⟩ ∈ (D.comap g).support := by
      rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨V, hV⟩) hy]
      refine (Set.ext_iff.mp (hV'.fromSpec_preimage_zeroLocus ((D.comap g).ideal ⟨V, hV⟩ : Set Γ(W, V)))
        ⟨p, hp.1.1⟩).mpr ?_
      intro z hz
      show z ∈ p
      have hz' : z ∈ Ideal.span {(g.appLE U.1 V e).hom f} := hI ▸ hz
      exact (Ideal.span_le.2 (Set.singleton_subset_iff.2 hfp)) hz'
    rw [Scheme.IdealSheafData.support_comap] at hmem
    exact hmem

theorem hasFFiniteResidueFieldAt_of_lft_of_at (hG : ResidueFieldFiniteGenerationTheorem.{u})
    (hF : FFiniteFiniteGenerationTheorem.{u}) {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFiniteType f] (x : X)
    (hy : HasFFiniteResidueFieldAt Y (f x)) : HasFFiniteResidueFieldAt X x := by
  intro p _ _
  have : CharP (Y.residueField (f x)) p :=
    (f.residueFieldMap x).hom.charP (f.residueFieldMap x).hom.injective p
  let _ := (f.residueFieldMap x).hom.toAlgebra
  exact hF p _ _ (hG X Y f x) (hy p)

theorem isQuasiExcellent_of_lft_of_ring {X Y : Scheme.{u}} (f : Y ⟶ X) [LocallyOfFiniteType f]
    (hX : IsQuasiExcellent X)
    (hA : ∀ U : X.affineOpens, IsQuasiExcellentRing Γ(X, U.1) → ∀ (B : Type u) [CommRing B]
      [Algebra Γ(X, U.1) B] [Algebra.FiniteType Γ(X, U.1) B], IsQuasiExcellentRing B) :
    IsQuasiExcellent Y := by
  intro y
  obtain ⟨U, hyU, hU⟩ := hX (f y)
  obtain ⟨_, ⟨V, hV, rfl⟩, hyV, hVU⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (show y ∈ f ⁻¹ᵁ U.1 from hyU) (f ⁻¹ᵁ U.1).2
  refine ⟨⟨V, hV⟩, hyV, ?_⟩
  have hft := HasRingHomProperty.appLE @LocallyOfFiniteType f inferInstance U ⟨V, hV⟩ hVU
  let _ := (f.appLE U.1 V hVU).hom.toAlgebra
  have : Algebra.FiniteType Γ(X, U.1) Γ(Y, V) := hft
  exact hA U hU Γ(Y, V)

theorem principalization_core (hS : StrictLogResolutionTheorem.{u}) (hCh : BlowupChartsTheorem.{u})
    (hE : BlowupExistenceTheorem.{u}) (hP : BlowupProperTheorem.{u}) (hC : IdealSheafComapTheorem.{u})
    (hG : ResidueFieldFiniteGenerationTheorem.{u}) (hFF : FFiniteFiniteGenerationTheorem.{u})
    (X : Scheme.{u}) [IsNoetherian X] (hQE : IsQuasiExcellent X) (hR : IsReduced X)
    (I : X.IdealSheafData)
    (hF : ∀ x ∈ (I.support : Set X) ∪ singularLocus X, HasFFiniteResidueFieldAt X x)
    (hQ : ∀ (Y : Scheme.{u}) (f : Y ⟶ X), LocallyOfFiniteType f → IsQuasiExcellent Y) :
    ∃ (U : X.Opens) (X₁ W : Scheme.{u}) (π₁ : X₁ ⟶ X) (J : X₁.IdealSheafData) (π₂ : W ⟶ X₁),
      (U : Set X) = ((I.support : Set X) ∪ singularLocus X)ᶜ ∧
      IsBlowup π₁ I ∧ IsBlowup π₂ J ∧ (∀ y ∈ J.support, π₁ y ∉ U) ∧
      IsProper (π₂ ≫ π₁) ∧ IsRegular W ∧ IsIso ((π₂ ≫ π₁) ∣_ U) ∧
      IsEffectiveCartier (I.comap (π₂ ≫ π₁)) ∧
      IsStrictNormalCrossings (Scheme.IdealSheafData.vanishingIdeal
        ⟨(π₂ ≫ π₁).base ⁻¹' (U : Set X)ᶜ,
          IsClosed.preimage (π₂ ≫ π₁).base.hom.continuous U.isOpen.isClosed_compl⟩) := by
  have := hR
  have hcl := isClosed_singularLocus hQE
  let U : X.Opens := ⟨((I.support : Set X) ∪ singularLocus X)ᶜ, (I.support.2.union hcl).isOpen_compl⟩
  obtain ⟨X₁, π₁, hb₁⟩ := hE X I
  have hp₁ : IsProper π₁ := hP X X₁ π₁ I hb₁
  have : IsLocallyNoetherian X₁ := LocallyOfFiniteType.isLocallyNoetherian π₁
  have : CompactSpace X₁ := QuasiCompact.compactSpace_of_compactSpace π₁
  have : IsNoetherian X₁ := {}
  have hQE₁ : IsQuasiExcellent X₁ := hQ X₁ π₁ inferInstance
  have hR₁ : IsReduced X₁ := isReduced_of_hasAffineBlowupCharts (hCh X X₁ π₁ I hb₁)
  let B₁ : TopologicalSpace.Closeds X₁ :=
    ⟨π₁.base ⁻¹' (U : Set X)ᶜ, IsClosed.preimage π₁.base.hom.continuous U.isOpen.isClosed_compl⟩
  have hB : ∀ w : X₁, w ∈ (B₁ : Set X₁) ↔ π₁ w ∈ (I.support : Set X) ∪ singularLocus X := by
    intro w
    show π₁ w ∈ (U : Set X)ᶜ ↔ _
    simp [U, or_iff_not_imp_left]
  have hsing : singularLocus X₁ ⊆ B₁ := by
    intro w hw
    rw [hB]
    by_contra h
    simp only [Set.mem_union, not_or] at h
    exact hw ((isRegularLocalRing_stalk_iff_of_isBlowup hb₁ w h.1).2 (not_not.1 h.2))
  have hsub : (B₁ : Set X₁) ⊆ singularLocus X₁ ∪ ((I.comap π₁).support : Set X₁) := by
    intro w hw
    rw [hB] at hw
    by_cases hwI : π₁ w ∈ I.support
    · right
      rw [Scheme.IdealSheafData.support_comap]
      exact hwI
    · left
      rcases hw with hw | hw
      · exact absurd hw hwI
      · exact fun hreg => hw ((isRegularLocalRing_stalk_iff_of_isBlowup hb₁ w hwI).1 hreg)
  have hint₁ : interior (B₁ : Set X₁) = ∅ := by
    refine Set.eq_empty_of_subset_empty ((interior_mono hsub).trans ?_)
    rw [interior_union_isClosed_of_interior_empty (isClosed_singularLocus hQE₁)
      (interior_support_eq_empty_of_isEffectiveCartier hb₁.1), interior_singularLocus]
  have hFB : ∀ w ∈ (B₁ : Set X₁), HasFFiniteResidueFieldAt X₁ w := fun w hw =>
    hasFFiniteResidueFieldAt_of_lft_of_at hG hFF π₁ w (hF _ ((hB w).1 hw))
  obtain ⟨J, W, π₂, hJ, hb₂, hp₂, hregW, hsnc, -, -⟩ := hS X₁ hQE₁ hR₁ B₁ hsing hint₁ hFB
  have hRW : IsReduced W := isReduced_of_hasAffineBlowupCharts (hCh X₁ W π₂ J hb₂)
  refine ⟨U, X₁, W, π₁, J, π₂, rfl, hb₁, hb₂, fun y hy => hJ hy, ?_, hregW, ?_, ?_, ?_⟩
  · have := hp₁
    have := hp₂
    infer_instance
  · rw [morphismRestrict_comp]
    have h1 : IsIso (π₁ ∣_ U) :=
      isIso_morphismRestrict_of_isBlowup hb₁ U (fun x hx hxI => hx (Or.inl hxI))
    have h2 : IsIso (π₂ ∣_ π₁ ⁻¹ᵁ U) :=
      isIso_morphismRestrict_of_isBlowup hb₂ _ (fun y hy hyJ => hJ hyJ hy)
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ h2 h1
  · rw [Scheme.IdealSheafData.comap_comp]
    refine isEffectiveCartier_comap_of_isField hC π₂ hb₁.1 (fun w hw hwI => ?_)
    obtain ⟨-, U', hwU', n, f, T, hrsp, hideal⟩ := hsnc w
    have hn : n = 0 := by
      have h0 := hrsp.2
      rw [ringKrullDim_eq_zero_of_isField hw] at h0
      exact_mod_cast h0
    subst hn
    have hT : T = ∅ := Subsingleton.elim _ _
    rw [hT, Finset.prod_empty, Ideal.span_singleton_one] at hideal
    have hwZ : w ∈ (Scheme.IdealSheafData.vanishingIdeal
        ⟨π₂.base ⁻¹' (B₁ : Set X₁), IsClosed.preimage π₂.base.hom.continuous B₁.2⟩).support := by
      refine Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal.2 le_rfl ?_
      show π₁ (π₂ w) ∈ (U : Set X)ᶜ
      rw [Scheme.IdealSheafData.support_comap] at hwI
      exact fun h => h (Or.inl hwI)
    rw [Scheme.IdealSheafData.mem_support_iff_of_mem hwU', hideal] at hwZ
    exact (W.mem_zeroLocus_iff _ w).1 hwZ 1 Submodule.mem_top (by simpa using hwU')
  · exact hsnc

def FiniteTypeQuasiExcellentGeneralTheorem : Prop :=
  ∀ (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] [Algebra.FiniteType A B],
    IsQuasiExcellentRing A → IsQuasiExcellentRing B

def PrincipalizationFFiniteBoundaryTheorem : Prop :=
  ∀ (X : Scheme.{u}) [IsNoetherian X], IsQuasiExcellent X → IsReduced X →
    ∀ I : X.IdealSheafData, interior (I.support : Set X) = ∅ →
      (∀ x ∈ (I.support : Set X) ∪ singularLocus X, HasFFiniteResidueFieldAt X x) →
      ∃ (U : X.Opens) (X₁ W : Scheme.{u}) (π₁ : X₁ ⟶ X) (J : X₁.IdealSheafData) (π₂ : W ⟶ X₁),
        (U : Set X) = ((I.support : Set X) ∪ singularLocus X)ᶜ ∧
        IsBlowup π₁ I ∧ IsBlowup π₂ J ∧ (∀ y ∈ J.support, π₁ y ∉ U) ∧
        IsProper (π₂ ≫ π₁) ∧ IsRegular W ∧ IsIso ((π₂ ≫ π₁) ∣_ U) ∧
        IsEffectiveCartier (I.comap (π₂ ≫ π₁)) ∧
        IsStrictNormalCrossings (Scheme.IdealSheafData.vanishingIdeal
          ⟨(π₂ ≫ π₁).base ⁻¹' (U : Set X)ᶜ,
            IsClosed.preimage (π₂ ≫ π₁).base.hom.continuous U.isOpen.isClosed_compl⟩)

theorem principalizationTheorem_of (hS : StrictLogResolutionTheorem.{u}) (hCh : BlowupChartsTheorem.{u})
    (hE : BlowupExistenceTheorem.{u}) (hP : BlowupProperTheorem.{u}) (hC : IdealSheafComapTheorem.{u})
    (hG : ResidueFieldFiniteGenerationTheorem.{u}) (hFF : FFiniteFiniteGenerationTheorem.{u})
    (hQ : FiniteTypeQuasiExcellentTheorem.{u}) :
    PrincipalizationTheorem.{u} := by
  intro X _ hQE hR hall I
  refine principalization_core hS hCh hE hP hC hG hFF X hQE hR I (fun x _ => hall x) ?_
  intro Y f _
  refine isQuasiExcellent_of_lft_of_ring f hQE (fun U hU B _ _ _ => hQ _ B hU ?_)
  have hU' : IsAffineOpen U.1 := U.2
  have hlft : LocallyOfFiniteType hU'.fromSpec := inferInstance
  exact hasFFiniteResidueFields_of_spec Γ(X, U.1)
    (fun x => @hasFFiniteResidueFieldAt_of_lft hG hFF _ _ hU'.fromSpec hlft hall x)

theorem principalizationFFiniteBoundaryTheorem_of (hS : StrictLogResolutionTheorem.{u})
    (hCh : BlowupChartsTheorem.{u}) (hE : BlowupExistenceTheorem.{u}) (hP : BlowupProperTheorem.{u})
    (hC : IdealSheafComapTheorem.{u}) (hG : ResidueFieldFiniteGenerationTheorem.{u})
    (hFF : FFiniteFiniteGenerationTheorem.{u}) (hQ : FiniteTypeQuasiExcellentGeneralTheorem.{u}) :
    PrincipalizationFFiniteBoundaryTheorem.{u} := by
  intro X _ hQE hR I _ hF
  exact principalization_core hS hCh hE hP hC hG hFF X hQE hR I hF
    (fun Y f _ => isQuasiExcellent_of_lft_of_ring f hQE (fun _ hU B _ _ _ => hQ _ B hU))

end Desingularization
