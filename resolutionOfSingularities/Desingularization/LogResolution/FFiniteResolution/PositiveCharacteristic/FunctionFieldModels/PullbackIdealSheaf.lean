import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.CompatibleMorphismDomination
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations

universe u

namespace SectionSubalgebras

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable {S S' : Scheme.{u}} [IsIntegral S] [IsIntegral S'] (M : FunctionFieldModel S k K) (M' : FunctionFieldModel S' k K)
  (f : S' ⟶ S)

theorem stalkToField_germ_mem_span_of_mem_map (hC : IsCompatible M M' f) (I : S.IdealSheafData) (y' : S') {V : S.Opens} (hV : IsAffineOpen V)
    {W : S'.Opens} (hWV : W ≤ f ⁻¹ᵁ V) (hyW : y' ∈ W) {b : Γ(S', W)}
    (hb : b ∈ (I.ideal ⟨V, hV⟩).map (f.appLE V W hWV).hom) :
    stalkToField M' y' ((S'.presheaf.germ W y' hyW).hom b) ∈ Submodule.span (M'.stalkSubalgebra y') (idealGenerators M I (f.base y')) := by
  induction hb using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨a, ha, rfl⟩ := ht
    rw [germ_appLE_eq_stalkMap_germ, stalkToField_stalkMap_of_isCompatible M M' f hC]
    exact Submodule.subset_span ((mem_idealGenerators M I _ _).2 ⟨⟨V, hV⟩, hWV hyW, a, ha, rfl⟩)
  | zero =>
    rw [map_zero, map_zero]
    exact Submodule.zero_mem _
  | add a b _ _ ha hb =>
    rw [map_add, map_add]
    exact Submodule.add_mem _ ha hb
  | smul c b _ hb =>
    rw [smul_eq_mul, map_mul, map_mul]
    have h := Submodule.smul_mem _ (⟨stalkToField M' y' ((S'.presheaf.germ W y' hyW).hom c),
      (mem_stalkSubalgebra M').2 ⟨_, rfl⟩⟩ : M'.stalkSubalgebra y') hb
    rwa [Subalgebra.smul_def, smul_eq_mul] at h

theorem spanIn_idealGenerators_comap (hC : IsCompatible M M' f) (I : S.IdealSheafData) (y' : S') :
    spanIn (M'.stalkSubalgebra y') (idealGenerators M' (I.comap f) y') = spanIn (M'.stalkSubalgebra y') (idealGenerators M I (f.base y')) := by
  unfold spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    intro g hg
    obtain ⟨U', hyU', a', ha', rfl⟩ := (mem_idealGenerators M' _ y' g).1 hg
    obtain ⟨V, hV, hyV⟩ := exists_isAffineOpen_mem (f.base y')
    obtain ⟨_, ⟨W, hW, rfl⟩, hyW, hWsub⟩ := S'.isBasis_affineOpens.exists_subset_of_mem_open
      (show y' ∈ (((U' : S'.Opens) ⊓ f ⁻¹ᵁ V : S'.Opens) : Set S') from ⟨hyU', hyV⟩)
      ((U' : S'.Opens) ⊓ f ⁻¹ᵁ V).isOpen
    have hWU : (⟨W, hW⟩ : S'.affineOpens) ≤ U' := fun z hz => (hWsub hz).1
    have hWV : W ≤ f ⁻¹ᵁ V := fun z hz => (hWsub hz).2
    have hres := Scheme.IdealSheafData.ideal_le_comap_ideal (I.comap f) hWU ha'
    rw [Ideal.mem_comap, Scheme.IdealSheafData.comap_ideal_eq_map_appLE I f ⟨V, hV⟩ ⟨W, hW⟩ hWV] at hres
    have hg : stalkToField M' y' ((S'.presheaf.germ U' y' hyU').hom a') =
        stalkToField M' y' ((S'.presheaf.germ W y' hyW).hom ((S'.presheaf.map (homOfLE hWU).op).hom a')) := by
      congr 1
      exact (TopCat.Presheaf.germ_res_apply S'.presheaf (homOfLE hWU) y' hyW a').symm
    rw [SetLike.mem_coe, hg]
    exact stalkToField_germ_mem_span_of_mem_map M M' f hC I y' hV hWV hyW hres
  · rw [Submodule.span_le]
    intro g hg
    obtain ⟨⟨V, hV⟩, hyV, a, ha, rfl⟩ := (mem_idealGenerators M I _ g).1 hg
    obtain ⟨_, ⟨W, hW, rfl⟩, hyW, hWsub⟩ := S'.isBasis_affineOpens.exists_subset_of_mem_open
      (show y' ∈ ((f ⁻¹ᵁ V : S'.Opens) : Set S') from hyV) (f ⁻¹ᵁ V).isOpen
    have hWV : W ≤ f ⁻¹ᵁ V := fun z hz => hWsub hz
    refine Submodule.subset_span ((mem_idealGenerators M' _ y' _).2 ⟨⟨W, hW⟩, hyW, (f.appLE V W hWV).hom a,
      Scheme.IdealSheafData.map_appLE_le_comap_ideal I f ⟨V, hV⟩ ⟨W, hW⟩ hWV (Ideal.mem_map_of_mem _ ha), ?_⟩)
    rw [germ_appLE_eq_stalkMap_germ, stalkToField_stalkMap_of_isCompatible M M' f hC]

theorem mem_stalkSubalgebra_genericPoint {T : Scheme.{u}} [IsIntegral T] (N : FunctionFieldModel T k K) (r : K) : r ∈ N.stalkSubalgebra (genericPoint T) := by
  obtain ⟨w, rfl⟩ := N.bij.2 r
  exact functionFieldHom_mem_stalkSubalgebra_genericPoint N w

theorem dominates_genericPoint : Dominates (M'.stalkSubalgebra (genericPoint S')) (M.stalkSubalgebra (genericPoint S)) := by
  refine ⟨fun r _ => mem_stalkSubalgebra_genericPoint M' r, ?_⟩
  rintro r ⟨hr, hnu⟩
  exact ⟨mem_stalkSubalgebra_genericPoint M' r, fun ⟨_, h0, _⟩ => hnu ⟨hr, h0, mem_stalkSubalgebra_genericPoint M _⟩⟩

end SectionSubalgebras

theorem existsPullbackIdealSheaf (k : Type u) [Field k] : ExistsPullbackIdealSheaf k := by
  intro K _ _ S S' _ _ M M' f I hI hC
  refine ⟨I.comap f, ?_, fun x' => ?_⟩
  · intro h
    have h1 : genericPoint S' ∈ (I.comap f).support := by
      rw [h, Scheme.IdealSheafData.support_bot]
      trivial
    rw [Scheme.IdealSheafData.support_comap] at h1
    have h2 : f.base (genericPoint S') ∈ I.support := h1
    rw [← SectionSubalgebras.eq_base_of_dominates M M' f (genericPoint S) (genericPoint S') hC (SectionSubalgebras.dominates_genericPoint M M')] at h2
    have h3 : I.support = ⊤ := by
      ext z
      simp only [TopologicalSpace.Closeds.coe_top, Set.mem_univ, iff_true]
      exact ((genericPoint_spec S).specializes (Set.mem_univ z)).mem_closed I.support.isClosed h2
    exact hI (Scheme.IdealSheafData.support_eq_top_iff.1 h3)
  · have key : M'.idealOfSheaf (I.comap f) (M'.stalkSubalgebra x') = spanIn (M'.stalkSubalgebra x') (SectionSubalgebras.idealGenerators M I (f.base x')) := by
      ext g
      rw [SectionSubalgebras.mem_idealOfSheaf]
      constructor
      · rintro ⟨y', e, hg⟩
        rw [stalkSubalgebra_injective M' e] at hg
        rwa [SectionSubalgebras.spanIn_idealGenerators_comap M M' f hC] at hg
      · intro hg
        exact ⟨x', rfl, by rw [SectionSubalgebras.spanIn_idealGenerators_comap M M' f hC]; exact hg⟩
    have key2 : pullback M.space (M.idealOfSheaf I) (M'.stalkSubalgebra x') = spanIn (M'.stalkSubalgebra x') (SectionSubalgebras.idealGenerators M I (f.base x')) := by
      unfold pullback spanIn
      congr 1
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro g ⟨R, -, hD, hg⟩
        obtain ⟨y, rfl, hg⟩ := (SectionSubalgebras.mem_idealOfSheaf M I R g).1 hg
        have he := SectionSubalgebras.eq_base_of_dominates M M' f y x' hC hD
        subst he
        exact SectionSubalgebras.spanIn_mono_subalgebra (SectionSubalgebras.dominates_of_isCompatible M M' f hC x').1 hg
      · apply Submodule.span_mono
        intro g hg
        exact ⟨M.stalkSubalgebra (f.base x'), ⟨_, rfl⟩, SectionSubalgebras.dominates_of_isCompatible M M' f hC x',
          (SectionSubalgebras.mem_idealOfSheaf M I _ g).2 ⟨f.base x', rfl, Submodule.subset_span hg⟩⟩
    rw [key, key2]

end Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels
