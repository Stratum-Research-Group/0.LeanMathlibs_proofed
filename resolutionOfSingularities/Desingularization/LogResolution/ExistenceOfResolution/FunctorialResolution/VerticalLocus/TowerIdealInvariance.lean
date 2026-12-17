import Desingularization.HironakaResolution.Blowup.BlowupCoproduct
import Desingularization.HironakaResolution.Blowup.BlowupCoproductSupplement
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.FlatBaseChangeOfTowerIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.HorizontalAndVerticalParts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.BlowupGluing
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.FlatVerticalLocus
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.VarietiesOverPrimeFields
import Desingularization.LogResolution.ResolutionOverIntegers.ExistenceOfResolution
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.TowerIdealInvariance
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.isNoetherian_of_finiteType_int {X : Scheme.{u}} (m : X ⟶ Spec _root_.Desingularization.LogResolution.ExistenceOfResolution.uliftInt.{u}) [LocallyOfFiniteType m] [QuasiCompact m] :
    IsNoetherian X := by
  have : IsNoetherianRing (ULift.{u} ℤ) := isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian m
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace m
  exact {}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.isCompl_of_compl_eq {X : Scheme.{u}} (A B : X.Opens) (h : (B : Set X) = (A : Set X)ᶜ) : IsCompl A B := by
  constructor
  · rw [disjoint_iff]
    ext x
    simp [h]
  · rw [codisjoint_iff]
    ext x
    simp only [Opens.coe_sup, Set.mem_union, SetLike.mem_coe, h, Set.mem_compl_iff, Opens.coe_top,
      Set.mem_univ, iff_true]
    exact em _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.idealSheafData_ext_of_isCompl {X : Scheme.{u}} (A B : X.Opens) (hAB : IsCompl A B) (I J : X.IdealSheafData)
    (hA : I.comap A.ι = J.comap A.ι) (hB : I.comap B.ι = J.comap B.ι) : I = J := by
  have := _root_.Desingularization.Blowup.isIso_coprod_desc_opensι A B hAB
  have h : I.comap (coprod.desc A.ι B.ι) = J.comap (coprod.desc A.ι B.ι) := by
    refine _root_.Desingularization.Blowup.idealSheafData_ext_coprod _ _ ?_ ?_
    · rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, coprod.inl_desc, hA]
    · rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, coprod.inr_desc, hB]
  have key : ∀ K : X.IdealSheafData,
      K = (K.comap (coprod.desc A.ι B.ι)).comap (inv (coprod.desc A.ι B.ι)) := by
    intro K
    rw [← Scheme.IdealSheafData.comap_comp, IsIso.inv_hom_id, Scheme.IdealSheafData.comap_id]
  rw [key I, key J, h]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.towerIdeal_comap_of_smooth (p : ℕ) [Fact p.Prime] (T : ∀ V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.Variety (ULift.{u} (ZMod p)), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerOfBlowups V.X)
    (hF : ∀ (V V' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.Variety (ULift.{u} (ZMod p))) (f : V'.X ⟶ V.X), Smooth f → f ≫ V.s = V'.s →
      ∃ g : ∀ i, (T V').Y i ⟶ (T V).Y i,
        ∀ i, IsPullback (g i) ((T V').p i) ((T V).p i) f ∧
          (∀ h : (T V').Y i ⟶ (T V).Y i, h ≫ (T V).p i = (T V').p i ≫ f → h = g i) ∧
          (T V').π i ≫ g i = g (i + 1) ≫ (T V).π i ∧
          (T V').c i = ((T V).c i).comap (g i))
    (V V' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.Variety (ULift.{u} (ZMod p))) (f : V'.X ⟶ V.X) (hf : Smooth f)
    (hqc : ∀ i, QuasiCompact ((T V).p i)) (d : ℕ → ℕ) (n : ℕ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.towerIdeal (T V') d n = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.towerIdeal (T V) d n).comap f := by
  obtain ⟨g, hg⟩ := hF V V' f hf (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.hom_to_spec_primeField_ext p _ _)
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.towerIdeal_flat_baseChange V.X V'.X (T V) (T V') f inferInstance
    ⟨g, fun i => ⟨(hg i).1, (hg i).2.2.1, (hg i).2.2.2⟩⟩ hqc d n

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.towerIdeal_comap_vertical_open_eq (p : ℕ) [Fact p.Prime] (T : ∀ V : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.Variety (ULift.{u} (ZMod p)), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerOfBlowups V.X)
    (hF : ∀ (V V' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.Variety (ULift.{u} (ZMod p))) (f : V'.X ⟶ V.X), Smooth f → f ≫ V.s = V'.s →
      ∃ g : ∀ i, (T V').Y i ⟶ (T V).Y i,
        ∀ i, IsPullback (g i) ((T V').p i) ((T V).p i) f ∧
          (∀ h : (T V').Y i ⟶ (T V).Y i, h ≫ (T V).p i = (T V').p i ≫ f → h = g i) ∧
          (T V').π i ≫ g i = g (i + 1) ≫ (T V).π i ∧
          (T V').c i = ((T V).c i).comap (g i))
    {XX : Scheme.{u}} (U V : XX.Opens) (hU : (U : Set XX) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.fiberOverPrime XX p)
    (hV : (V : Set XX) = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.fiberOverPrime XX p)ᶜ)
    (mU : U.toScheme ⟶ Spec _root_.Desingularization.LogResolution.ExistenceOfResolution.uliftInt.{u}) [IsSeparated mU] [LocallyOfFiniteType mU] [QuasiCompact mU]
    [IsReduced U.toScheme] (h0 : ((p : ℕ) : Γ(U.toScheme, ⊤)) = 0)
    (hqc : ∀ i, QuasiCompact ((T (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.varietyOverPrimeField p U.toScheme mU h0)).p i)) (d : ℕ → ℕ) (n : ℕ)
    (Jv : XX.IdealSheafData) (hJU : Jv.comap U.ι = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.towerIdeal (T (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.varietyOverPrimeField p U.toScheme mU h0)) d n)
    (hJV : Jv.comap V.ι = ⊤) {X' : Scheme.{u}} (m' : X' ⟶ Spec _root_.Desingularization.LogResolution.ExistenceOfResolution.uliftInt.{u}) [IsSeparated m']
    [LocallyOfFiniteType m'] [QuasiCompact m'] [IsReduced X'] (α β : X' ⟶ XX) [Etale α] [Etale β] :
    Jv.comap α = Jv.comap β := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.isNoetherian_of_finiteType_int m'
  have hab : ∀ x : X', α x ∈ U ↔ β x ∈ U := by
    intro x
    rw [← SetLike.mem_coe, ← SetLike.mem_coe, hU, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.mem_vertical_locus_iff_of_flat, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.mem_vertical_locus_iff_of_flat]
  have habV : ∀ x : X', α x ∈ V ↔ β x ∈ V := by
    intro x
    rw [← SetLike.mem_coe, ← SetLike.mem_coe, hV, Set.mem_compl_iff, Set.mem_compl_iff,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.mem_vertical_locus_iff_of_flat, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.mem_vertical_locus_iff_of_flat]
  have hc : IsCompl (α ⁻¹ᵁ U) (α ⁻¹ᵁ V) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.isCompl_of_compl_eq _ _ (by
    ext x
    change α x ∈ V ↔ ¬ α x ∈ U
    rw [← SetLike.mem_coe, ← SetLike.mem_coe, hU, hV, Set.mem_compl_iff])
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.idealSheafData_ext_of_isCompl (α ⁻¹ᵁ U) (α ⁻¹ᵁ V) hc
  · have hrα : Set.range ((α ⁻¹ᵁ U).ι ≫ α) ⊆ Set.range U.ι := by
      rintro _ ⟨x, rfl⟩
      rw [Scheme.Opens.range_ι, Scheme.Hom.comp_apply]
      exact x.2
    have hrβ : Set.range ((α ⁻¹ᵁ U).ι ≫ β) ⊆ Set.range U.ι := by
      rintro _ ⟨x, rfl⟩
      rw [Scheme.Opens.range_ι, Scheme.Hom.comp_apply]
      exact (hab x.1).mp x.2
    obtain ⟨gα, eα⟩ : ∃ g : (α ⁻¹ᵁ U).toScheme ⟶ U.toScheme, g ≫ U.ι = (α ⁻¹ᵁ U).ι ≫ α :=
      ⟨_, IsOpenImmersion.lift_fac U.ι _ hrα⟩
    obtain ⟨gβ, eβ⟩ : ∃ g : (α ⁻¹ᵁ U).toScheme ⟶ U.toScheme, g ≫ U.ι = (α ⁻¹ᵁ U).ι ≫ β :=
      ⟨_, IsOpenImmersion.lift_fac U.ι _ hrβ⟩
    have sα : Smooth gα := by
      have : Etale gα :=
        MorphismProperty.of_postcomp (W' := @Etale) _ _ U.ι inferInstance (by rw [eα]; infer_instance)
      infer_instance
    have sβ : Smooth gβ := by
      have : Etale gβ :=
        MorphismProperty.of_postcomp (W' := @Etale) _ _ U.ι inferInstance (by rw [eβ]; infer_instance)
      infer_instance
    have h0a : ((p : ℕ) : Γ((α ⁻¹ᵁ U).toScheme, ⊤)) = 0 := by
      refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.natCast_eq_zero_of_vertical _ p (fun x => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.mem_vertical_locus_of_map ((α ⁻¹ᵁ U).ι ≫ α) p x ?_)
      rw [Scheme.Hom.comp_apply, ← hU]
      exact x.2
    have : QuasiCompact (α ⁻¹ᵁ U).ι := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.quasiCompact_of_noetherianSpace _
    have t1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.towerIdeal_comap_of_smooth p T hF (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.varietyOverPrimeField p U.toScheme mU h0)
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.varietyOverPrimeField p (α ⁻¹ᵁ U).toScheme ((α ⁻¹ᵁ U).ι ≫ m') h0a) gα sα hqc d n
    have t2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.towerIdeal_comap_of_smooth p T hF (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.varietyOverPrimeField p U.toScheme mU h0)
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.varietyOverPrimeField p (α ⁻¹ᵁ U).toScheme ((α ⁻¹ᵁ U).ι ≫ m') h0a) gβ sβ hqc d n
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, ← eα, ← eβ,
      Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp, hJU]
    exact t1.symm.trans t2
  · have hrα : Set.range ((α ⁻¹ᵁ V).ι ≫ α) ⊆ Set.range V.ι := by
      rintro _ ⟨x, rfl⟩
      rw [Scheme.Opens.range_ι, Scheme.Hom.comp_apply]
      exact x.2
    have hrβ : Set.range ((α ⁻¹ᵁ V).ι ≫ β) ⊆ Set.range V.ι := by
      rintro _ ⟨x, rfl⟩
      rw [Scheme.Opens.range_ι, Scheme.Hom.comp_apply]
      exact (habV x.1).mp x.2
    have eα := IsOpenImmersion.lift_fac V.ι _ hrα
    have eβ := IsOpenImmersion.lift_fac V.ι _ hrβ
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, ← eα, ← eβ,
      Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp, hJV,
      Scheme.IdealSheafData.comap_top, Scheme.IdealSheafData.comap_top]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.TowerIdealInvariance
