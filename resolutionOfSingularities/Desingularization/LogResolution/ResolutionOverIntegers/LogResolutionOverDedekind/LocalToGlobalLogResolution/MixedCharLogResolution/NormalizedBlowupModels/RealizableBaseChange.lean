import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.BaseChangeRealizability
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.QuasiProjectiveFiniteComposition
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.ModelRestrictScalars

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.FiniteBaseChange

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)

theorem stalkToFunctionField_germ_top (x : S) (b : Γ(S, ⊤)) :
    (stalkToFunctionField x).hom ((S.presheaf.germ ⊤ x trivial).hom b) = (S.presheaf.germ ⊤ (genericPoint S) trivial).hom b := by
  simp only [stalkToFunctionField]
  exact TopCat.Presheaf.germ_stalkSpecializes_apply S.presheaf (show x ∈ (⊤ : S.Opens) from trivial) _ b

theorem mem_point_iff {x : S} {y : K} : y ∈ M.point x ↔ ∃ a : S.presheaf.stalk x, M.φ ((stalkToFunctionField x).hom a) = y := by
  constructor
  · intro hy
    let T : Subalgebra k K :=
      { (M.φ.comp (stalkToFunctionField x).hom).range with
        algebraMap_mem' := fun c => by
          refine ⟨(S.presheaf.germ ⊤ x trivial).hom
            ((M.s.appTop).hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c)), ?_⟩
          rw [← M.kcomp c, RingHom.comp_apply]
          exact congrArg M.φ (stalkToFunctionField_germ_top x _) }
    have hle : M.point x ≤ T := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨a, rfl⟩
      exact ⟨a, rfl⟩
    obtain ⟨a, ha⟩ := hle hy
    exact ⟨a, ha⟩
  · rintro ⟨a, rfl⟩
    exact Algebra.subset_adjoin ⟨a, rfl⟩

theorem appTop_eq_zero_of_algebraMap_eq_zero (a : k) (ha : algebraMap k K a = 0) :
    M.s.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom a) = 0 := by
  have h := M.kcomp a
  rw [ha, ← map_zero M.φ] at h
  have h2 := M.bij.1 h
  rw [← map_zero (S.presheaf.germ ⊤ (genericPoint S) trivial).hom] at h2
  exact germ_injective_of_isIntegral S (U := ⊤) (genericPoint S) trivial h2

end

theorem spanIn_subset_spanIn {k k' K : Type u} [CommRing k] [CommRing k'] [Field K] [Algebra k K] [Algebra k' K]
    (R : Subalgebra k K) (R' : Subalgebra k' K) (h : ∀ y : K, y ∈ R → y ∈ R') (G : Set K) :
    spanIn R G ⊆ spanIn R' G := by
  intro f hf
  change f ∈ Submodule.span R G at hf
  show f ∈ Submodule.span R' G
  induction hf using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul a x _ hx => exact Submodule.smul_mem _ (⟨(a : K), h _ a.2⟩ : R') hx

section
variable {Λ Λ'' K : Type u} [CommRing Λ] [CommRing Λ''] [Field K] [Algebra Λ K] [Algebra Λ'' Λ] [Algebra Λ'' K]
  [IsScalarTower Λ'' Λ K]

theorem finite_quotient_ker_algebraMap (h : IsFiniteLocalBaseChange Λ Λ'' K) : Module.Finite Λ'' (Λ ⧸ RingHom.ker (algebraMap Λ K)) := by
  classical
  obtain ⟨g, hg⟩ := h.fin
  let L : Λ →ₗ[Λ''] K := (IsScalarTower.toAlgHom Λ'' Λ K).toLinearMap
  let P : Λ →ₗ[Λ''] (Λ ⧸ RingHom.ker (algebraMap Λ K)) :=
    (Ideal.Quotient.mkₐ Λ'' (RingHom.ker (algebraMap Λ K))).toLinearMap
  refine ⟨⟨g.image P, ?_⟩⟩
  rw [eq_top_iff]
  rintro x -
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective x
  have h1 : L c ∈ Submodule.span Λ'' (L '' (g : Set Λ)) := hg c
  rw [← Submodule.map_span] at h1
  obtain ⟨d, hd, hdc⟩ := h1
  have h2 : Ideal.Quotient.mk (RingHom.ker (algebraMap Λ K)) c = P d := by
    refine (Ideal.Quotient.eq.2 ?_)
    rw [RingHom.mem_ker, map_sub, sub_eq_zero]
    exact hdc.symm
  rw [h2, Finset.coe_image, ← Submodule.map_span]
  exact Submodule.mem_map_of_mem hd

variable {S : Scheme.{u}} [IsIntegral S]

theorem locallyOfFiniteType_structureMorphism_comp_spec (h : IsFiniteLocalBaseChange Λ Λ'' K) (M : FunctionFieldModel S Λ K) :
    LocallyOfFiniteType (M.s ≫ Spec.map (CommRingCat.ofHom (algebraMap Λ'' Λ))) := by
  obtain ⟨g, hg⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.DegreeImageSubmodule.exists_comp_specMap_quotientMk_eq (RingHom.ker (algebraMap Λ K)) M.s
    (fun a ha => appTop_eq_zero_of_algebraMap_eq_zero M a ha)
  have := M.ft
  have hgft : LocallyOfFiniteType g := by
    have : LocallyOfFiniteType (g ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (RingHom.ker (algebraMap Λ K))))) := by
      rw [hg]; exact M.ft
    exact locallyOfFiniteType_of_comp g (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (RingHom.ker (algebraMap Λ K)))))
  have hfin : LocallyOfFiniteType
      (Spec.map (CommRingCat.ofHom (algebraMap Λ'' (Λ ⧸ RingHom.ker (algebraMap Λ K))))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    have := finite_quotient_ker_algebraMap h
    exact (RingHom.finite_algebraMap.2 this).finiteType
  have e : M.s ≫ Spec.map (CommRingCat.ofHom (algebraMap Λ'' Λ)) =
      g ≫ Spec.map (CommRingCat.ofHom (algebraMap Λ'' (Λ ⧸ RingHom.ker (algebraMap Λ K)))) := by
    rw [← hg, Category.assoc, ← Spec.map_comp]
    rfl
  rw [e]
  infer_instance

noncomputable def restrictScalars (h : IsFiniteLocalBaseChange Λ Λ'' K) (M : FunctionFieldModel S Λ K) : FunctionFieldModel S Λ'' K where
  s := M.s ≫ Spec.map (CommRingCat.ofHom (algebraMap Λ'' Λ))
  ft := locallyOfFiniteType_structureMorphism_comp_spec h M
  qc := by have := M.qc; infer_instance
  sep := by have := M.sep; infer_instance
  φ := M.φ
  bij := M.bij
  kcomp := fun c => by
    have e : (M.s ≫ Spec.map (CommRingCat.ofHom (algebraMap Λ'' Λ))).appTop.hom
        ((Scheme.ΓSpecIso (CommRingCat.of Λ'')).inv.hom c) =
        M.s.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of Λ)).inv.hom (algebraMap Λ'' Λ c)) := by
      have n := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap Λ'' Λ))
      have n' := congrArg (fun t => t.hom c) n
      simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at n'
      rw [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply, ← n']
    rw [e, M.kcomp, ← IsScalarTower.algebraMap_apply]

theorem point_restrictScalars (h : IsFiniteLocalBaseChange Λ Λ'' K) (M : FunctionFieldModel S Λ K) (x : S) : (restrictScalars h M).point x = restrictSubalgebra (M.point x) := by
  ext y
  rw [mem_point_iff, Subalgebra.mem_restrictScalars, mem_point_iff]
  rfl

theorem pointSpace_restrictScalars (h : IsFiniteLocalBaseChange Λ Λ'' K) (M : FunctionFieldModel S Λ K) : (restrictScalars h M).pointSpace = spaceRestrictScalars M.pointSpace := by
  ext R
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨M.point x, ⟨x, rfl⟩, (point_restrictScalars h M x).symm⟩
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, point_restrictScalars h M x⟩

theorem idealOfSheaf_restrictScalars (h : IsFiniteLocalBaseChange Λ Λ'' K) (M : FunctionFieldModel S Λ K) (I : S.IdealSheafData) (R : Subalgebra Λ K) :
    (restrictScalars h M).idealOfSheaf I (restrictSubalgebra R) = M.idealOfSheaf I R := by
  ext f
  constructor
  · rintro ⟨x, hx, hf⟩
    rw [point_restrictScalars] at hx
    exact ⟨x, Subalgebra.restrictScalars_injective Λ'' hx, spanIn_subset_spanIn (restrictSubalgebra R) R (fun _ hy => hy) _ hf⟩
  · rintro ⟨x, hx, hf⟩
    exact ⟨x, by rw [point_restrictScalars, hx], spanIn_subset_spanIn R (restrictSubalgebra R) (fun _ hy => hy) _ hf⟩

theorem subalgebraAdjoin_restrictSubalgebra (R : Subalgebra Λ K) : subalgebraAdjoin (restrictSubalgebra (Λ'' := Λ'') R) = R := by
  show Algebra.adjoin Λ ((R : Set K)) = R
  exact Algebra.adjoin_eq R

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.ModelRestrictScalars

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.FiniteBaseChange Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.ModelRestrictScalars

theorem realizableBaseChange : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.RealizableBaseChange.{u} := by
  intro Λ Λ'' K _ _ _ _ _ _ _ h F F'' ⟨S, hS, M, Iπ, hN, hX, hπ⟩ hX'' hπ''
  refine ⟨S, hS, restrictScalars h M, Iπ, hN, ?_, ?_⟩
  · rw [pointSpace_restrictScalars, hX, hX'']
  · intro x
    rw [point_restrictScalars, idealOfSheaf_restrictScalars, hπ'', hπ x]
    show F.π (M.point x) = F.π (subalgebraAdjoin (restrictSubalgebra (M.point x)))
    rw [subalgebraAdjoin_restrictSubalgebra]

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties
