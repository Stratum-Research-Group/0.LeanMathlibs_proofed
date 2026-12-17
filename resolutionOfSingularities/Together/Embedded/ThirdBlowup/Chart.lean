import Mathlib
import Desingularization.Statements
import Together.Embedded.Statement
import Together.Embedded.ELeaves
import Together.Embedded.ThirdBlowup.Package
import Together.Embedded.ThirdBlowup.Basic
import Together.Embedded.ThirdBlowup.ChartRing
import Together.Embedded.PLeaves.Spread
import Together.Embedded.PLeaves.IdealAt
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.BlowupComp

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace Together.Embedded.ThirdBlowup

open Desingularization

theorem appLE_of_eq {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g) (U : Y.Opens) (V : X.Opens)
    (e₁ : V ≤ f ⁻¹ᵁ U) (e₂ : V ≤ g ⁻¹ᵁ U) : f.appLE U V e₁ = g.appLE U V e₂ := by
  subst h; rfl

theorem appLE_of_eq' {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g) (U : Y.Opens) (V : X.Opens)
    (e₁ : V ≤ f ⁻¹ᵁ U) : f.appLE U V e₁ = g.appLE U V (h ▸ e₁) := by
  subst h; rfl

theorem centre_ideal_eq {M M₂ : Scheme.{u}} {E X Z : Closeds M} {π : M₂ ⟶ M} {K H N : ℕ} {w : M₂}
    (pk : SectionPackage E X Z π K H N w) :
    ((Scheme.IdealSheafData.vanishingIdeal X).comap π ⊔
      ((Scheme.IdealSheafData.vanishingIdeal Z).comap π) ^ N).ideal pk.U = Ideal.span (Set.range pk.g) := by
  change ((Scheme.IdealSheafData.vanishingIdeal X).comap π).ideal pk.U ⊔
    ((Scheme.IdealSheafData.vanishingIdeal Z).comap π).ideal pk.U ^ N = _
  rw [pk.hX, pk.hZ, Ideal.span_singleton_pow, ← pk.hgs, dilatationCenter, ← Ideal.span_union]
  congr 1
  ext a
  simp only [Set.mem_union, Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_range]
  constructor
  · rintro (⟨j, -, rfl⟩ | rfl)
    · exact ⟨j, rfl⟩
    · exact ⟨pk.i₀, rfl⟩
  · rintro ⟨j, rfl⟩
    by_cases hj : j = pk.i₀
    · exact Or.inr (by rw [hj])
    · exact Or.inl ⟨j, hj, rfl⟩

theorem exists_span_singleton_eq_of_span_range {R : Type u} [CommRing R] [IsLocalRing R] {n : ℕ} (f : R)
    (hf : f ∈ nonZeroDivisors R) (g : Fin n → R) (h : Ideal.span {f} = Ideal.span (Set.range g)) :
    ∃ j, Ideal.span {f} = Ideal.span {g j} := by
  have hfm : f ∈ Ideal.span (Set.range g) := h ▸ Ideal.mem_span_singleton_self f
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp hfm
  have he : ∀ j, ∃ e, e * f = g j := fun j => by
    have : g j ∈ Ideal.span {f} := h ▸ Ideal.subset_span ⟨j, rfl⟩
    exact Ideal.mem_span_singleton'.mp this
  choose e he using he
  have hsum : (∑ j, c j * e j) * f = f := by
    rw [Finset.sum_mul]
    conv_rhs => rw [← hc]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_eq_mul, ← he j, mul_assoc]
  have h1 : ∑ j, c j * e j = 1 := by
    have : (∑ j, c j * e j - 1) * f = 0 := by rw [sub_mul, hsum, one_mul, sub_self]
    exact sub_eq_zero.mp ((mem_nonZeroDivisors_iff_right.mp hf) _ this)
  by_contra hne
  push Not at hne
  have hunit : ∀ j, ¬ IsUnit (e j) := fun j hu => hne j (by
    rw [← he j]
    exact (Ideal.span_singleton_mul_left_unit hu f).symm)
  have hmem : (1 : R) ∈ IsLocalRing.maximalIdeal R := h1 ▸ Ideal.sum_mem _ (fun j _ =>
    Ideal.mul_mem_left _ _ ((IsLocalRing.mem_maximalIdeal _).mpr (hunit j)))
  exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).mpr hmem)

theorem exists_affine_centre_eq_span_pow {M M₂ M₃ : Scheme.{u}} {E X Z : Closeds M} {π : M₂ ⟶ M}
    [IsLocallyNoetherian M₃] {K H N : ℕ} (hN : N ≠ 0) {w : M₂} (pk : SectionPackage E X Z π K H N w)
    (p₃ : M₃ ⟶ M₂) (hblow : IsBlowup p₃ ((Scheme.IdealSheafData.vanishingIdeal X).comap π ⊔
      ((Scheme.IdealSheafData.vanishingIdeal Z).comap π) ^ N))
    (z : M₃) (hzw : p₃.base z = w) (hz : z ∈ (strictTransformCloseds (p₃ ≫ π) X Z : Set M₃)) :
    ∃ (V : M₃.affineOpens) (_ : z ∈ V.1) (hVU : V.1 ≤ p₃ ⁻¹ᵁ pk.U.1),
      (((Scheme.IdealSheafData.vanishingIdeal X).comap π ⊔
        ((Scheme.IdealSheafData.vanishingIdeal Z).comap π) ^ N).comap p₃).ideal V =
        Ideal.span {(p₃.appLE pk.U.1 V.1 hVU).hom (pk.s ^ N)} := by
  set d := (Scheme.IdealSheafData.vanishingIdeal X).comap π ⊔
    ((Scheme.IdealSheafData.vanishingIdeal Z).comap π) ^ N with hd
  obtain ⟨V₀, f₀, hzV₀, hf₀, hV₀⟩ := hblow.1 z
  have hzU : z ∈ p₃ ⁻¹ᵁ pk.U.1 := by
    show p₃.base z ∈ pk.U.1
    rw [hzw]; exact pk.hw
  obtain ⟨V₂, hV₂aff, hzV₂, hV₂le⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp M₃.isBasis_affineOpens hzU
  let V₂' : M₃.affineOpens := ⟨V₂, hV₂aff⟩
  have hI₂ : (d.comap p₃).ideal V₂' =
      Ideal.span (Set.range fun j => (p₃.appLE pk.U.1 V₂ hV₂le).hom (pk.g j)) := by
    rw [Scheme.IdealSheafData.comap_ideal_eq_map_appLE d p₃ pk.U V₂' hV₂le, centre_ideal_eq,
      Ideal.map_span, ← Set.range_comp]
    rfl
  have hst1 : idealAt (d.comap p₃) z = Ideal.span {M₃.presheaf.germ V₀.1 z hzV₀ f₀} := by
    rw [idealAt_eq_map_germ _ V₀ z hzV₀, hV₀, Ideal.map_span, Set.image_singleton]
  have hst2 : idealAt (d.comap p₃) z = Ideal.span (Set.range fun j =>
      M₃.presheaf.germ V₂ z hzV₂ ((p₃.appLE pk.U.1 V₂ hV₂le).hom (pk.g j))) := by
    rw [idealAt_eq_map_germ _ V₂' z hzV₂, hI₂, Ideal.map_span, ← Set.range_comp]
    rfl
  have hnzd := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.BlowupCompIsBlowup.germ_mem_nonZeroDivisors
    V₀ hf₀ z hzV₀
  obtain ⟨j, hj⟩ := exists_span_singleton_eq_of_span_range _ hnzd _ (hst1.symm.trans hst2)
  have hst3 := hst1.trans hj
  obtain ⟨t, hzt, ht⟩ := stalkGeneratorSpreads M₃ (d.comap p₃) V₂' z hzV₂ _ hst3
  have hV₁le : (M₃.affineBasicOpen t).1 ≤ p₃ ⁻¹ᵁ pk.U.1 := (M₃.basicOpen_le t).trans hV₂le
  have hres : (M₃.presheaf.map (homOfLE (M₃.basicOpen_le t)).op).hom
      ((p₃.appLE pk.U.1 V₂ hV₂le).hom (pk.g j)) = (p₃.appLE pk.U.1 _ hV₁le).hom (pk.g j) := by
    rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_map]
    rfl
  by_cases hji : j = pk.i₀
  · refine ⟨M₃.affineBasicOpen t, hzt, hV₁le, ?_⟩
    rw [ht, hres, hji, pk.hgs]
    rfl
  · exfalso
    have hT : ∀ y ∈ M₃.basicOpen t, y ∉ (p₃ ≫ π).base ⁻¹' ((X : Set M) \ (Z : Set M)) := by
      rintro y hyt ⟨hyX, hyZ⟩
      apply hyZ
      have hyU : p₃.base y ∈ pk.U.1 := hV₁le hyt
      have hysupp : y ∈ (d.comap p₃).support := by
        rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := M₃.affineBasicOpen t) hyt, ht, hres,
          Scheme.mem_zeroLocus_iff]
        intro f hf
        obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton'.mp hf
        intro hyk
        have h1 : ∀ a b : Γ(M₃, M₃.basicOpen t), M₃.basicOpen (a * b) ≤ M₃.basicOpen b := by
          intro a b
          rw [Scheme.basicOpen_mul]
          exact inf_le_right
        have hyc := h1 k _ hyk
        erw [Scheme.basicOpen_appLE] at hyc
        have hyX' : p₃.base y ∈ ((Scheme.IdealSheafData.vanishingIdeal X).comap π).support := by
          show p₃.base y ∈ (((Scheme.IdealSheafData.vanishingIdeal X).comap π).support : Set M₂)
          rw [Scheme.IdealSheafData.support_comap]
          show π.base (p₃.base y) ∈ ((Scheme.IdealSheafData.vanishingIdeal X).support : Set M)
          rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
          exact hyX
        rw [Scheme.IdealSheafData.mem_support_iff_of_mem (U := pk.U) hyU, pk.hX,
          Scheme.mem_zeroLocus_iff] at hyX'
        exact hyX' (pk.g j) (Ideal.subset_span ⟨j, hji, rfl⟩) hyc.2
      have h2 : p₃.base y ∈ (d.support : Set M₂) := by
        have : y ∈ ((d.comap p₃).support : Set M₃) := hysupp
        rw [Scheme.IdealSheafData.support_comap] at this
        exact this
      exact thirdCentre_support_subset X Z π N hN h2
    obtain ⟨y, hyt, hyT⟩ := mem_closure_iff.mp hz _ (M₃.basicOpen t).isOpen hzt
    exact hT y hyt hyT

theorem ΓSpecIso_appIso_appLE {M₂ M₃ : Scheme.{u}} {U : M₂.Opens} (hU : IsAffineOpen U) {B : CommRingCat.{u}}
    (c : Spec B ⟶ M₃) [IsOpenImmersion c] (p₃ : M₃ ⟶ M₂) (φ : Γ(M₂, U) ⟶ B)
    (hcp : c ≫ p₃ = Spec.map φ ≫ hU.fromSpec) (hWU : c ''ᵁ ⊤ ≤ p₃ ⁻¹ᵁ U) (a₀ : Γ(M₂, U)) :
    (Scheme.ΓSpecIso B).hom ((c.appIso ⊤).hom ((p₃.appLE U (c ''ᵁ ⊤) hWU).hom a₀)) = φ a₀ := by
  have hfapp : hU.fromSpec.appLE U ⊤ hU.fromSpec_preimage_self.ge = (Scheme.ΓSpecIso Γ(M₂, U)).inv := by
    rw [Scheme.Hom.appLE, IsAffineOpen.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
    convert Category.comp_id _
    exact CategoryTheory.Functor.map_id _ _
  have hsU : (⊤ : (Spec B).Opens) ≤ (Spec.map φ ≫ hU.fromSpec) ⁻¹ᵁ U := by
    intro x _
    show (Spec.map φ ≫ hU.fromSpec).base x ∈ (U : Set M₂)
    rw [← IsAffineOpen.range_fromSpec hU]
    exact ⟨_, rfl⟩
  have hcU : (⊤ : (Spec B).Opens) ≤ (c ≫ p₃) ⁻¹ᵁ U := by rw [hcp]; exact hsU
  have step1 : p₃.appLE U (c ''ᵁ ⊤) hWU ≫ (c.appIso ⊤).hom = (c ≫ p₃).appLE U ⊤ hcU := by
    rw [Scheme.Hom.appIso_hom', Scheme.Hom.appLE_comp_appLE]
  have step2 : (c ≫ p₃).appLE U ⊤ hcU = (Spec.map φ ≫ hU.fromSpec).appLE U ⊤ hsU :=
    appLE_of_eq hcp _ _ _ _
  have step3 : (Spec.map φ ≫ hU.fromSpec).appLE U ⊤ hsU =
      hU.fromSpec.appLE U ⊤ hU.fromSpec_preimage_self.ge ≫ (Spec.map φ).appLE ⊤ ⊤ le_top :=
    (Scheme.Hom.appLE_comp_appLE (Spec.map φ) hU.fromSpec U ⊤ ⊤ hU.fromSpec_preimage_self.ge le_top).symm
  have htop : (Spec.map φ).appLE ⊤ ⊤ le_top = (Spec.map φ).appTop := by
    show (Spec.map φ).appLE ⊤ ((Spec.map φ) ⁻¹ᵁ ⊤) le_rfl = _
    rw [Scheme.Hom.appLE_eq_app]
  have key : p₃.appLE U (c ''ᵁ ⊤) hWU ≫ (c.appIso ⊤).hom ≫ (Scheme.ΓSpecIso B).hom = φ := by
    rw [← Category.assoc, step1, step2, step3, hfapp, htop, Category.assoc, Scheme.ΓSpecIso_naturality,
      Iso.inv_hom_id_assoc]
  exact congrArg (fun ψ => (CommRingCat.Hom.hom ψ) a₀) key

set_option maxHeartbeats 800000 in

theorem exists_chart {M M₂ M₃ : Scheme.{u}} (E X Z : Closeds M) (π : M₂ ⟶ M) [IsLocallyNoetherian M₂]
    (K H N : ℕ) (hN : N ≠ 0) (w : M₂) (pk : SectionPackage E X Z π K H N w) (p₃ : M₃ ⟶ M₂)
    (hblow : IsBlowup p₃ ((Scheme.IdealSheafData.vanishingIdeal X).comap π ⊔
      ((Scheme.IdealSheafData.vanishingIdeal Z).comap π) ^ N))
    (z : M₃) (hzw : p₃.base z = w) (hz : z ∈ (strictTransformCloseds (p₃ ≫ π) X Z : Set M₃)) :
    ∃ (W : M₃.affineOpens) (_ : z ∈ W.1) (hWU : W.1 ≤ p₃ ⁻¹ᵁ pk.U.1)
      (θ : Γ(M₃, W.1) ≃+* affineBlowupAlgebra pk.g pk.i₀),
      ∀ a, θ ((p₃.appLE pk.U.1 W.1 hWU).hom a) = algebraMap _ _ a := by
  have : LocallyOfFiniteType p₃ :=
    Desingularization.Blowup.locallyOfFiniteType_of_isBlowupAlongIdealSheaf hblow
  have : IsLocallyNoetherian M₃ := LocallyOfFiniteType.isLocallyNoetherian p₃
  set d := (Scheme.IdealSheafData.vanishingIdeal X).comap π ⊔
    ((Scheme.IdealSheafData.vanishingIdeal Z).comap π) ^ N with hd
  obtain ⟨V₃, hzV₃, hV₃U, hV₃⟩ := exists_affine_centre_eq_span_pow hN pk p₃ hblow z hzw hz
  have hD : d.ideal pk.U = Ideal.span (Set.range pk.g) := centre_ideal_eq pk
  have hUaff : IsAffineOpen pk.U.1 := pk.U.2
  have hfapp : hUaff.fromSpec.appLE pk.U.1 ⊤ hUaff.fromSpec_preimage_self.ge =
      (Scheme.ΓSpecIso Γ(M₂, pk.U.1)).inv := by
    rw [Scheme.Hom.appLE, IsAffineOpen.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
    convert Category.comp_id _
    exact CategoryTheory.Functor.map_id _ _
  have hcomapf : d.comap hUaff.fromSpec = Desingularization.Blowup.specIdealSheaf (d.ideal pk.U) := by
    apply Scheme.IdealSheafData.ext_of_isAffine
    rw [Desingularization.Blowup.specIdealSheaf_ideal_top,
      Scheme.IdealSheafData.comap_ideal_eq_map_appLE d hUaff.fromSpec pk.U ⟨⊤, isAffineOpen_top _⟩
        hUaff.fromSpec_preimage_self.ge, hfapp]
    rfl
  have hβ : Desingularization.Blowup.IsBlowupAlongIdealSheaf (Limits.pullback.snd p₃ hUaff.fromSpec)
      (Desingularization.Blowup.specIdealSheaf (d.ideal pk.U)) := by
    rw [← hcomapf]
    exact Desingularization.Blowup.IsBlowupAlongIdealSheaf.pullback_snd_of_isOpenImmersion hblow _
  obtain ⟨e, he⟩ := Desingularization.Blowup.IsBlowupAlongIdealSheaf.exists_iso hβ
    (Desingularization.Blowup.isBlowupAlongIdealSheaf_affineBlowup_toSpec (d.ideal pk.U))
  obtain ⟨z', hz'⟩ : ∃ z', (Limits.pullback.fst p₃ hUaff.fromSpec).base z' = z := by
    have : z ∈ Set.range (pullback.fst p₃ hUaff.fromSpec).base := by
      rw [Scheme.Pullback.range_fst, IsAffineOpen.range_fromSpec]
      show p₃.base z ∈ (pk.U.1 : Set M₂)
      rw [hzw]; exact pk.hw
    exact this
  let a : d.ideal pk.U := chartGen pk.g (d.ideal pk.U) hD.symm pk.i₀
  have hcart' : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor
      ((Desingularization.Blowup.specIdealSheaf (d.ideal pk.U)).comap
        (e.hom ≫ Desingularization.Blowup.AffineBlowup.toSpec (d.ideal pk.U))) := by
    rw [he]; exact hβ.1
  have hJ : (Desingularization.Blowup.specIdealSheaf (d.ideal pk.U)).comap (pullback.snd p₃ hUaff.fromSpec) =
      (d.comap p₃).comap (pullback.fst p₃ hUaff.fromSpec) := by
    rw [← hcomapf, ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      pullback.condition]
  have hV₃range : V₃.1 ≤ (pullback.fst p₃ hUaff.fromSpec).opensRange := by
    intro y hy
    show y ∈ Set.range (pullback.fst p₃ hUaff.fromSpec).base
    rw [Scheme.Pullback.range_fst, IsAffineOpen.range_fromSpec]
    exact hV₃U hy
  let V : (pullback p₃ hUaff.fromSpec).affineOpens :=
    ⟨(pullback.fst p₃ hUaff.fromSpec) ⁻¹ᵁ V₃.1, V₃.2.preimage_of_isOpenImmersion _ hV₃range⟩
  have hz'V : z' ∈ V.1 := by
    show (pullback.fst p₃ hUaff.fromSpec).base z' ∈ V₃.1
    rw [hz']; exact hzV₃
  have hex : ((Desingularization.Blowup.specIdealSheaf (d.ideal pk.U)).comap
      (e.hom ≫ Desingularization.Blowup.AffineBlowup.toSpec (d.ideal pk.U))).ideal V =
      Ideal.span {(Desingularization.Blowup.sectionsRingHom
        (e.hom ≫ Desingularization.Blowup.AffineBlowup.toSpec (d.ideal pk.U)) V.1 (a : Γ(M₂, pk.U.1)))} := by
    rw [he, hJ, Scheme.IdealSheafData.comap_ideal_eq_map_appLE (d.comap p₃) (pullback.fst p₃ hUaff.fromSpec)
      V₃ V le_rfl, hV₃, Ideal.map_span, Set.image_singleton]
    congr 2
    rw [Desingularization.Blowup.sectionsRingHom_apply]
    change _ = (CommRingCat.Hom.hom _) ((CommRingCat.Hom.hom (Scheme.ΓSpecIso Γ(M₂, pk.U.1)).inv) (pk.g pk.i₀))
    rw [← hfapp, pk.hgs, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply,
      Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
    exact congrArg (fun φ => (CommRingCat.Hom.hom φ) (pk.s ^ N))
      (appLE_of_eq pullback.condition _ _ _ _)
  have hmem := Desingularization.Blowup.mem_opensRange_affineBlowupChart_of_ideal_eq_span (d.ideal pk.U) e.hom
    hcart' z' a ⟨V, hz'V, hex⟩
  obtain ⟨ζ, hζ⟩ : ∃ ζ, (Desingularization.Blowup.affineBlowupChart (d.ideal pk.U) a).base ζ = e.hom.base z' :=
    hmem
  set c := Desingularization.Blowup.affineBlowupChart (d.ideal pk.U) a ≫ e.inv ≫ pullback.fst p₃ hUaff.fromSpec
    with hc
  have hcoi : IsOpenImmersion c := by rw [hc]; infer_instance
  have htoSpec : e.inv ≫ pullback.snd p₃ hUaff.fromSpec = Desingularization.Blowup.AffineBlowup.toSpec (d.ideal pk.U) := by
    rw [← he, Iso.inv_hom_id_assoc]
  have hcp : c ≫ p₃ = Spec.map (CommRingCat.ofHom (algebraMap Γ(M₂, pk.U.1)
      (HomogeneousLocalization.Away (Desingularization.Blowup.reesGrading (d.ideal pk.U))
        (Desingularization.Blowup.reesGenerator (d.ideal pk.U) a)))) ≫ hUaff.fromSpec := by
    rw [hc, Category.assoc, Category.assoc, pullback.condition, ← Category.assoc e.inv, htoSpec,
      ← Category.assoc, Desingularization.Blowup.affineBlowupChart_comp_toSpec]
  have e1 : e.inv.base (e.hom.base z') = z' := by
    simp
  have hzW : z ∈ c ''ᵁ ⊤ := by
    refine ⟨ζ, trivial, ?_⟩
    have h2 : c.base ζ = (pullback.fst p₃ hUaff.fromSpec).base
        (e.inv.base ((Desingularization.Blowup.affineBlowupChart (d.ideal pk.U) a).base ζ)) := rfl
    refine h2.trans ?_
    rw [hζ, e1, hz']
  have hWU : c ''ᵁ ⊤ ≤ p₃ ⁻¹ᵁ pk.U.1 := by
    rintro _ ⟨ζ', -, rfl⟩
    show p₃.base (c.base ζ') ∈ (pk.U.1 : Set M₂)
    have h2 : p₃.base (c.base ζ') = (c ≫ p₃).base ζ' := rfl
    rw [h2, hcp, ← IsAffineOpen.range_fromSpec hUaff]
    exact ⟨_, rfl⟩
  let θ₁ : Γ(M₃, c ''ᵁ ⊤) ≃+* HomogeneousLocalization.Away (Desingularization.Blowup.reesGrading (d.ideal pk.U))
        (Desingularization.Blowup.reesGenerator (d.ideal pk.U) a) :=
    (c.appIso ⊤ ≪≫ Scheme.ΓSpecIso (CommRingCat.of
      (HomogeneousLocalization.Away (Desingularization.Blowup.reesGrading (d.ideal pk.U))
        (Desingularization.Blowup.reesGenerator (d.ideal pk.U) a)))).commRingCatIsoToRingEquiv
  let θ : Γ(M₃, c ''ᵁ ⊤) ≃+* affineBlowupAlgebra pk.g pk.i₀ :=
    θ₁.trans (chartAlgEquiv pk.g (d.ideal pk.U) hD.symm pk.i₀).toRingEquiv
  let W : M₃.affineOpens := ⟨c ''ᵁ ⊤, (isAffineOpen_top _).image_of_isOpenImmersion c⟩
  refine ⟨W, hzW, hWU, θ, ?_⟩
  intro a₀
  have h1 := ΓSpecIso_appIso_appLE hUaff c p₃ _ hcp hWU a₀
  have h2 : θ₁ ((p₃.appLE pk.U.1 (c ''ᵁ ⊤) hWU).hom a₀) = algebraMap Γ(M₂, pk.U.1)
      (HomogeneousLocalization.Away (Desingularization.Blowup.reesGrading (d.ideal pk.U))
        (Desingularization.Blowup.reesGenerator (d.ideal pk.U) a)) a₀ := h1
  show (chartAlgEquiv pk.g (d.ideal pk.U) hD.symm pk.i₀) (θ₁ ((p₃.appLE pk.U.1 (c ''ᵁ ⊤) hWU).hom a₀)) = _
  rw [h2]
  exact (chartAlgEquiv pk.g (d.ideal pk.U) hD.symm pk.i₀).commutes a₀

end Together.Embedded.ThirdBlowup
