import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StrictNormalCrossingsRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LocalPrincipalGeneration
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.MonomialIdealRadical
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IdealSheafLocalGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ValuationUniqueDomination
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ValuationRingDominatedPoint
import Desingularization.HironakaResolution.Schemes.IdealSheafData
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StrictNormalCrossings
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts
universe u

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {S S' : Scheme.{u}}
  [IsIntegral S] [IsIntegral S'] (M : FunctionFieldModel S k K) (M' : FunctionFieldModel S' k K) (ν : S' ⟶ S)

theorem germ_appLE_eq_stalkMap_germ (w : S') (V : S.Opens) (hV : ν.base w ∈ V) (U : S'.Opens) (hw : w ∈ U)
    (e : U ≤ ν ⁻¹ᵁ V) (a : Γ(S, V)) :
    (S'.presheaf.germ U w hw).hom (ν.appLE V U e a) =
      (ν.stalkMap w).hom ((S.presheaf.germ V (ν.base w) hV).hom a) := by
  rw [Scheme.Hom.germ_stalkMap_apply, Scheme.Hom.appLE, CommRingCat.comp_apply,
    TopCat.Presheaf.germ_res_apply]

theorem stalkToField_germ_appLE (hC : IsFunctionFieldCompatible M M' ν) (w : S') (V : S.Opens) (hV : ν.base w ∈ V) (U : S'.Opens)
    (hw : w ∈ U) (e : U ≤ ν ⁻¹ᵁ V) (a : Γ(S, V)) :
    stalkToField M' w ((S'.presheaf.germ U w hw).hom (ν.appLE V U e a)) = sectionsToField M V (genericPoint_mem_of_mem hV) a := by
  rw [← stalkToField_germ M V (ν.base w) hV, germ_appLE_eq_stalkMap_germ ν w V hV U hw e]
  exact hC w _

theorem spanIn_spanIn_of_le {R₁ R₂ : Subalgebra k K} (h : R₁ ≤ R₂) (T : Set K) :
    spanIn R₂ (spanIn R₁ T) = spanIn R₂ T :=
  Set.Subset.antisymm (spanIn_subset_of_subset (spanIn_mono_subalgebra h))
    (spanIn_subset_of_subset fun _ ht => mem_spanIn_of_mem (mem_spanIn_of_mem ht))

theorem pullback_idealOfSheaf_eq_spanIn (w : S') (hd : Dominates (M'.point w) (M.point (ν.base w))) (I : S.IdealSheafData)
    (V : S.affineOpens) (hV : ν.base w ∈ (V : S.Opens)) :
    pullback M.pointSpace (M.idealOfSheaf I) (M'.point w) =
      spanIn (M'.point w) (sectionsToField M V (genericPoint_mem_of_mem hV) '' (I.ideal V : Set Γ(S, (V : S.Opens)))) := by
  have hDU := dominatesUniquePoint_of_valuationRingDominatesUniquePoint k (valuationRingDominatesUniquePoint k)
  have hset : {f | ∃ R ∈ M.pointSpace, Dominates (M'.point w) R ∧ f ∈ M.idealOfSheaf I R} =
      M.idealOfSheaf I (M.point (ν.base w)) := by
    ext f
    constructor
    · rintro ⟨R, ⟨y, rfl⟩, hy, hf⟩
      obtain rfl := hDU K S M (M'.point w) y (ν.base w) (pointIsLocal k K S' M' w) hy hd
      exact hf
    · intro hf
      exact ⟨_, ⟨ν.base w, rfl⟩, hd, hf⟩
  show spanIn (M'.point w) {f | ∃ R ∈ M.pointSpace, Dominates (M'.point w) R ∧ f ∈ M.idealOfSheaf I R} = _
  rw [hset, idealOfSheaf_point M I V (ν.base w) hV, spanIn_spanIn_of_le hd.1]

theorem mem_pullback_iff_mem_map_germ (hC : IsFunctionFieldCompatible M M' ν) (w : S') (hd : Dominates (M'.point w) (M.point (ν.base w)))
    (I : S.IdealSheafData) (V : S.affineOpens) (hV : ν.base w ∈ (V : S.Opens)) (U : S'.affineOpens)
    (hw : w ∈ (U : S'.Opens)) (e : (U : S'.Opens) ≤ ν ⁻¹ᵁ (V : S.Opens)) (y : S'.presheaf.stalk w) :
    stalkToField M' w y ∈ pullback M.pointSpace (M.idealOfSheaf I) (M'.point w) ↔
      y ∈ ((I.ideal V).map (ν.appLE V U e).hom).map (S'.presheaf.germ U w hw).hom := by
  set T : Set K := sectionsToField M V (genericPoint_mem_of_mem hV) '' (I.ideal V : Set Γ(S, (V : S.Opens))) with hTdef
  set se := stalkEquivPoint M' w with hse
  have hTR : ∀ a : Γ(S, (V : S.Opens)), sectionsToField M V (genericPoint_mem_of_mem hV) a ∈ M'.point w := fun a => by
    rw [← stalkToField_germ_appLE M M' ν hC w V hV U hw e a]
    exact (se ((S'.presheaf.germ U w hw).hom (ν.appLE V U e a))).2
  set T' : Set (M'.point w) := {t | (t : K) ∈ T} with hT'def
  have hT : T = Subtype.val '' T' := by
    ext z
    constructor
    · rintro hz
      obtain ⟨a, ha, rfl⟩ := hz
      exact ⟨⟨_, hTR a⟩, ⟨a, ha, rfl⟩, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ht
  have hse_coe : ∀ z, (se z : K) = stalkToField M' w z := fun _ => rfl
  have hgen : ∀ a ∈ I.ideal V, se ((S'.presheaf.germ U w hw).hom (ν.appLE V U e a)) ∈ T' := by
    intro a ha
    show ((se _ : M'.point w) : K) ∈ T
    rw [hse_coe, stalkToField_germ_appLE M M' ν hC w V hV U hw e a]
    exact ⟨a, ha, rfl⟩
  rw [pullback_idealOfSheaf_eq_spanIn M M' ν w hd I V hV, ← hTdef, hT, ← hse_coe, MonomialDegreeIdeal.coe_mem_spanIn_iff]
  constructor
  · intro h
    have hy : y = se.symm (se y) := (se.symm_apply_apply y).symm
    rw [hy]
    have hle : (Ideal.span T').map se.symm.toRingHom ≤
        ((I.ideal V).map (ν.appLE V U e).hom).map (S'.presheaf.germ U w hw).hom := by
      rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
      rintro t ⟨a, ha, hat⟩
      have ht : t = se ((S'.presheaf.germ U w hw).hom (ν.appLE V U e a)) := by
        apply Subtype.ext
        rw [hse_coe, stalkToField_germ_appLE M M' ν hC w V hV U hw e a]
        exact hat.symm
      rw [SetLike.mem_coe, Ideal.mem_comap, ht]
      erw [RingEquiv.symm_apply_apply]
      exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ ha)
    exact hle (Ideal.mem_map_of_mem se.symm.toRingHom h)
  · intro h
    have hle : ((I.ideal V).map (ν.appLE V U e).hom).map (S'.presheaf.germ U w hw).hom ≤
        (Ideal.span T').comap se.toRingHom := by
      rw [Ideal.map_le_iff_le_comap, Ideal.map_le_iff_le_comap]
      intro a ha
      exact Ideal.subset_span (hgen a ha)
    exact hle h
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StrictNormalCrossings
