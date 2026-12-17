import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.EquivariantBoundaryModels.ModelsAndRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.EffectiveCartierPullback
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StrictNormalCrossings
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.QuasiProjectiveModels
universe u

theorem isEffectiveCartierOfPrincipalPullback (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ] : Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.QuasiProjectiveModels.IsEffectiveCartierOfPrincipalPullback.{u} Λ := by
  intro K _ _ _ S S' _ _ M M' ν I hI hC hdom hP w
  obtain ⟨V, hV, U, hw, e⟩ := exists_affineOpens_le_preimage ν w
  have hnoeth : IsNoetherianRing Γ(S', (U : S'.Opens)) := by
    have := LocallyNoetherianModel.isLocallyNoetherian M'
    exact IsLocallyNoetherian.component_noetherian U
  letI : Algebra Γ(S', (U : S'.Opens)) (S'.presheaf.stalk w) :=
    TopCat.Presheaf.algebra_section_stalk S'.presheaf (U := (U : S'.Opens)) ⟨w, hw⟩
  haveI : IsLocalization.AtPrime (S'.presheaf.stalk w) (U.2.primeIdealOf ⟨w, hw⟩).asIdeal :=
    U.2.isLocalization_stalk ⟨w, hw⟩
  set 𝔭 := (U.2.primeIdealOf ⟨w, hw⟩).asIdeal with h𝔭
  set 𝔞 := (I.ideal V).map (ν.appLE V U e).hom with h𝔞
  have hmem : ∀ y : S'.presheaf.stalk w, stalkToField M' w y ∈ pullback M.pointSpace (M.idealOfSheaf I) (M'.point w) ↔
      y ∈ 𝔞.map (algebraMap Γ(S', (U : S'.Opens)) (S'.presheaf.stalk w)) :=
    fun y => mem_pullback_iff_mem_map_germ M M' ν hC w (hdom w) I V hV U hw e y
  obtain ⟨g, hg⟩ := hP w
  have hgR : g ∈ M'.point w := by
    apply pullback_idealOfSheaf_subset_point M M' ν hC w (hdom w) I V hV U hw e
    rw [hg]; exact mem_spanIn_of_mem (Set.mem_singleton g)
  obtain ⟨y0, hy0⟩ := (mem_point M').mp hgR
  have hL : 𝔞.map (algebraMap Γ(S', (U : S'.Opens)) (S'.presheaf.stalk w)) = Ideal.span {y0} := by
    ext y
    rw [← hmem, hg, mem_spanIn_singleton_iff, Ideal.mem_span_singleton']
    constructor
    · rintro ⟨ρ, hρ, hy⟩
      obtain ⟨c, rfl⟩ := (mem_point M').mp hρ
      exact ⟨c, stalkToField_injective M' w (by rw [map_mul, hy, hy0])⟩
    · rintro ⟨c, rfl⟩
      exact ⟨stalkToField M' w c, (mem_point M').mpr ⟨c, rfl⟩, by rw [map_mul, hy0]⟩
  obtain ⟨a, ha, hLa⟩ := exists_mem_map_eq_span_singleton_of_fg (IsNoetherian.noetherian 𝔞) hL
  have h1 : (1 : Γ(S', (U : S'.Opens))) ∉ 𝔭 := fun h => (Ideal.IsPrime.ne_top inferInstance)
    ((Ideal.eq_top_iff_one 𝔭).mpr h)
  obtain ⟨h, hh, -, hB'⟩ := exists_away_map_eq_span_singleton 𝔭 (L := S'.presheaf.stalk w) (IsNoetherian.noetherian 𝔞) ha hLa h1
  letI : Algebra Γ(S', (U : S'.Opens)) Γ(S', S'.basicOpen h) :=
    (S'.presheaf.map (homOfLE (S'.basicOpen_le h)).op).hom.toAlgebra
  haveI : IsLocalization.Away h Γ(S', S'.basicOpen h) := U.2.isLocalization_of_eq_basicOpen _ _ rfl
  have hspan := hB' Γ(S', S'.basicOpen h)
  have hwh : w ∈ S'.basicOpen h := by
    rw [Scheme.mem_basicOpen _ _ _ hw]
    exact (IsLocalization.AtPrime.isUnit_to_map_iff (S'.presheaf.stalk w) 𝔭 h).mpr hh
  have hgerm : ∀ b : Γ(S', (U : S'.Opens)), (S'.presheaf.germ (S'.basicOpen h) w hwh).hom
      (algebraMap Γ(S', (U : S'.Opens)) Γ(S', S'.basicOpen h) b) =
      algebraMap Γ(S', (U : S'.Opens)) (S'.presheaf.stalk w) b := fun b => by
    show (S'.presheaf.germ (S'.basicOpen h) w hwh).hom
      ((S'.presheaf.map (homOfLE (S'.basicOpen_le h)).op).hom b) = (S'.presheaf.germ (U : S'.Opens) w hw).hom b
    rw [TopCat.Presheaf.germ_res_apply]
  refine ⟨S'.affineBasicOpen h, (algebraMap Γ(S', (U : S'.Opens)) Γ(S', S'.basicOpen h) a : _), hwh, ?_, ?_⟩
  · haveI : Nonempty (S'.basicOpen h) := ⟨⟨w, hwh⟩⟩
    show _ ∈ nonZeroDivisors Γ(S', S'.basicOpen h)
    apply mem_nonZeroDivisors_of_ne_zero
    intro h0
    have ha0 : algebraMap Γ(S', (U : S'.Opens)) (S'.presheaf.stalk w) a = 0 := by
      rw [← hgerm, h0, map_zero]
    rw [ha0, Ideal.span_singleton_eq_bot.mpr rfl] at hLa
    apply ideal_ne_bot_of_genericPoint_mem I hI V (genericPoint_mem_of_mem hV)
    rw [eq_bot_iff]
    intro a' ha'
    have hm : algebraMap Γ(S', (U : S'.Opens)) (S'.presheaf.stalk w) (ν.appLE V U e a') ∈
        𝔞.map (algebraMap Γ(S', (U : S'.Opens)) (S'.presheaf.stalk w)) :=
      Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ ha')
    rw [hLa, Ideal.mem_bot] at hm
    have hψ := stalkToField_germ_appLE M M' ν hC w V hV U hw e a'
    have h0' : (S'.presheaf.germ (U : S'.Opens) w hw).hom (ν.appLE V U e a') = 0 := hm
    rw [h0', map_zero] at hψ
    exact (Ideal.mem_bot).mpr (sectionsToField_injective M V (genericPoint_mem_of_mem hV) (by rw [← hψ, map_zero]))
  · have e' : ((S'.affineBasicOpen h : S'.affineOpens) : S'.Opens) ≤ ν ⁻¹ᵁ (V : S.Opens) :=
      (S'.basicOpen_le h).trans e
    rw [Scheme.IdealSheafData.comap_ideal_eq_map_appLE I ν V (S'.affineBasicOpen h) e']
    refine Eq.trans ?_ hspan
    rw [h𝔞, Ideal.map_map]
    congr 1
    show (ν.appLE V (S'.basicOpen h) _).hom =
      (S'.presheaf.map (homOfLE (S'.basicOpen_le h)).op).hom.comp (ν.appLE V U e).hom
    rw [← CommRingCat.hom_comp, Scheme.Hom.appLE_map]
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StrictNormalCrossings
