import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.UniformizerUnits
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BaseModel
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormalStalkPoints
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.GlobalSectionsToFields
open AlgebraicGeometry CategoryTheory

universe u

section

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {A : Type u} [CommRing A] [IsDomain A]
  (T : Subalgebra k K) (g : A ≃+* T)

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.nonempty_top_opens_spec : Nonempty ((⊤ : (Spec (CommRingCat.of A)).Opens)) :=
  ⟨⟨genericPoint _, trivial⟩⟩

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.isFractionRing_top_spec : IsFractionRing Γ(Spec (CommRingCat.of A), ⊤) (Spec (CommRingCat.of A)).functionField :=
  functionField_isFractionRing_of_isAffineOpen _ ⊤ (isAffineOpen_top _)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.globalSectionsToField : Γ(Spec (CommRingCat.of A), ⊤) →+* K :=
  T.val.toRingHom.comp (g.toRingHom.comp (Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.globalSectionsToField_injective : Function.Injective (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.globalSectionsToField T g) := by
  intro a b h
  have h1 : g ((Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom a) =
      g ((Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom b) :=
    Subtype.ext h
  exact (Scheme.ΓSpecIso (CommRingCat.of A)).commRingCatIsoToRingEquiv.injective (g.injective h1)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.functionFieldToField : (Spec (CommRingCat.of A)).functionField →+* K :=
  IsFractionRing.lift (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.globalSectionsToField_injective T g)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.functionFieldToField_germ (s : Γ(Spec (CommRingCat.of A), ⊤)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.functionFieldToField T g ((Spec (CommRingCat.of A)).presheaf.germ ⊤ (genericPoint _) trivial s) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.globalSectionsToField T g s :=
  IsFractionRing.lift_algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.globalSectionsToField_injective T g) s

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.functionFieldToField_surjective (hfrac : ∀ x : K, ∃ a ∈ T, ∃ b ∈ T, b ≠ 0 ∧ x = a / b) :
    Function.Surjective (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.functionFieldToField T g) := by
  intro x
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfrac x
  have hs : ∀ t ∈ T, ∃ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.globalSectionsToField T g s = t := by
    intro t ht
    refine ⟨(Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom (g.symm ⟨t, ht⟩), ?_⟩
    simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.globalSectionsToField]
  obtain ⟨sa, hsa⟩ := hs a ha
  obtain ⟨sb, hsb⟩ := hs b hb
  refine ⟨((Spec (CommRingCat.of A)).presheaf.germ ⊤ (genericPoint _) trivial sa) /
    ((Spec (CommRingCat.of A)).presheaf.germ ⊤ (genericPoint _) trivial sb), ?_⟩
  rw [map_div₀, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.functionFieldToField_germ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.functionFieldToField_germ, hsa, hsb]

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {A : Type u} [CommRing A] [IsDomain A]
  (T : Subalgebra k K) (g : A ≃+* T)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.affineModel (f0 : k →+* A) (hft : f0.FiniteType) (hf0 : ∀ c, (g (f0 c) : K) = algebraMap k K c)
    (hfrac : ∀ x : K, ∃ a ∈ T, ∃ b ∈ T, b ≠ 0 ∧ x = a / b) : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel (Spec (CommRingCat.of A)) k K where
  s := Spec.map (CommRingCat.ofHom f0)
  ft := HasRingHomProperty.Spec_iff.mpr hft
  qc := inferInstance
  sep := inferInstance
  φ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.functionFieldToField T g
  bij := ⟨(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.functionFieldToField T g).injective, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.functionFieldToField_surjective T g hfrac⟩
  kcomp := fun c => by
    have h1 : (Spec.map (CommRingCat.ofHom f0)).appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c) =
        (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom (f0 c) := by
      rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality]; rfl
    rw [h1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.functionFieldToField_germ]
    simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.globalSectionsToField, hf0]

variable (f0 : k →+* A) (hft : f0.FiniteType) (hf0 : ∀ c, (g (f0 c) : K) = algebraMap k K c)
  (hfrac : ∀ x : K, ∃ a ∈ T, ∃ b ∈ T, b ≠ 0 ∧ x = a / b)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.toFunctionField_germ_top (z : Spec (CommRingCat.of A)) (s : Γ(Spec (CommRingCat.of A), ⊤)) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField z).hom ((Spec (CommRingCat.of A)).presheaf.germ ⊤ z trivial s) =
      (Spec (CommRingCat.of A)).presheaf.germ ⊤ (genericPoint _) trivial s := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField
  have := TopCat.Presheaf.germ_stalkSpecializes (Spec (CommRingCat.of A)).presheaf (U := ⊤)
    (show z ∈ (⊤ : (Spec (CommRingCat.of A)).Opens) from trivial)
    ((genericPoint_spec (Spec (CommRingCat.of A))).specializes (Set.mem_univ z))
  rw [← CommRingCat.comp_apply, this]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.affineModel_apply_germ (z : Spec (CommRingCat.of A)) (s : Γ(Spec (CommRingCat.of A), ⊤)) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.affineModel T g f0 hft hf0 hfrac).φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField z).hom ((Spec (CommRingCat.of A)).presheaf.germ ⊤ z trivial s)) =
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.globalSectionsToField T g s := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.toFunctionField_germ_top]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.functionFieldToField_germ T g s

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.subringToStalk (z : Spec (CommRingCat.of A)) : T →+* (Spec (CommRingCat.of A)).presheaf.stalk z :=
  ((Spec (CommRingCat.of A)).presheaf.germ ⊤ z trivial).hom.comp
    ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom.comp g.symm.toRingHom)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.primeAtPoint (z : Spec (CommRingCat.of A)) : Ideal T :=
  (IsLocalRing.maximalIdeal _).comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.subringToStalk T g z)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.primeAtPoint_isPrime (z : Spec (CommRingCat.of A)) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.primeAtPoint T g z).IsPrime :=
  Ideal.comap_isPrime _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.globalSectionsToField_symm (t : T) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.globalSectionsToField T g ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom (g.symm t)) = t := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.globalSectionsToField]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.affineModel_point (z : Spec (CommRingCat.of A)) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.affineModel T g f0 hft hf0 hfrac).point z = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt T (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.primeAtPoint T g z) := by
  set M := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.affineModel T g f0 hft hf0 hfrac
  have hP := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.primeAtPoint_isPrime T g z
  have evT : ∀ t : T, M.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField z).hom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.subringToStalk T g z t)) = t := by
    intro t; rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.subringToStalk, RingHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.affineModel_apply_germ, RingHom.comp_apply]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.globalSectionsToField_symm T g t
  apply le_antisymm
  · unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel.point
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨t, rfl⟩
    let : Algebra Γ(Spec (CommRingCat.of A), ⊤) ((Spec (CommRingCat.of A)).presheaf.stalk z) :=
      TopCat.Presheaf.algebra_section_stalk _
        (⟨z, show z ∈ (⊤ : (Spec (CommRingCat.of A)).Opens) from trivial⟩ : (⊤ : (Spec (CommRingCat.of A)).Opens))
    have hloc := (isAffineOpen_top (Spec (CommRingCat.of A))).isLocalization_stalk ⟨z, trivial⟩
    obtain ⟨⟨s, m⟩, rfl⟩ := IsLocalization.mk'_surjective
      ((isAffineOpen_top (Spec (CommRingCat.of A))).primeIdealOf ⟨z, trivial⟩).asIdeal.primeCompl t
    have hspec := IsLocalization.mk'_spec ((Spec (CommRingCat.of A)).presheaf.stalk z) s m
    have hunit := IsLocalization.map_units ((Spec (CommRingCat.of A)).presheaf.stalk z) m
    set b : T := g ((Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom (m : Γ(Spec (CommRingCat.of A), ⊤)))
    have hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.subringToStalk T g z b = algebraMap _ _ (m : Γ(Spec (CommRingCat.of A), ⊤)) := by
      simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.subringToStalk, b]; rfl
    have hbP : b ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.primeAtPoint T g z := by
      show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.subringToStalk T g z b ∉ IsLocalRing.maximalIdeal _
      rw [hb, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]; exact hunit
    have hgb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.globalSectionsToField T g (m : Γ(Spec (CommRingCat.of A), ⊤)) = b := rfl
    have e1 := congrArg (fun y => M.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField z).hom y)) hspec
    simp only [map_mul] at e1
    change _ * M.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField z).hom ((Spec (CommRingCat.of A)).presheaf.germ ⊤ z trivial _)) =
      M.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField z).hom ((Spec (CommRingCat.of A)).presheaf.germ ⊤ z trivial _)) at e1
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.affineModel_apply_germ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.affineModel_apply_germ, hgb] at e1
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.mem_localizationAt hP).2 ⟨g ((Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom s), b, hbP,
      (eq_div_iff (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.coe_ne_zero_of_not_mem hbP)).2 e1⟩
  · unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt
    rw [Algebra.adjoin_le_iff]
    rintro x (hx | ⟨b, hb, rfl⟩)
    · rw [show x = M.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField z).hom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.subringToStalk T g z ⟨x, hx⟩)) from (evT ⟨x, hx⟩).symm]
      exact Algebra.subset_adjoin ⟨_, rfl⟩
    · have hu : IsUnit (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.subringToStalk T g z b) := by
        by_contra h; exact hb ((IsLocalRing.mem_maximalIdeal _).2 h)
      obtain ⟨u, hu⟩ := hu
      have h1 : M.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField z).hom ((u⁻¹ : ((Spec (CommRingCat.of A)).presheaf.stalk z)ˣ) : _)) * (b : K) = 1 := by
        rw [← evT b, ← hu, ← map_mul, ← map_mul, u.inv_mul, map_one, map_one]
      rw [← eq_inv_of_mul_eq_one_left h1]
      exact Algebra.subset_adjoin ⟨_, rfl⟩

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelPointsMixedChar.GlobalSectionsToFields
