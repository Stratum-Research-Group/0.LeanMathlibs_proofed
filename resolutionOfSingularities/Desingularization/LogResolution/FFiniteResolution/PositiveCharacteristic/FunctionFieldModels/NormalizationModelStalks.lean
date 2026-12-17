import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.NormalizationModel
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels.NormalizationModels
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] [QuasiSeparatedSpace S]
  (M : FunctionFieldModel S k K) (hNF : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizationFinite k)

theorem dominates_normalizationModel_stalkSubalgebra (x' : normalization S) : Dominates ((normalizationModel M hNF).stalkSubalgebra x') (M.stalkSubalgebra (normalizationMap S x')) := by
  constructor
  · intro y hy
    obtain ⟨a, rfl⟩ := (mem_stalkSubalgebra_iff M).1 hy
    rw [← stalkToField_normalizationModel_stalkMap M hNF x' a]
    exact stalkToField_mem_stalkSubalgebra _ _
  · rintro y ⟨hy, hnu⟩
    obtain ⟨a, rfl⟩ := (mem_stalkSubalgebra_iff M).1 hy
    rw [← stalkToField_normalizationModel_stalkMap M hNF x' a]
    refine ⟨stalkToField_mem_stalkSubalgebra _ _, fun h => hnu ?_⟩
    rw [isUnitIn_stalkToField_iff] at h ⊢
    exact isUnit_of_map_unit ((normalizationMap S).stalkMap x').hom a h

theorem isIntegral_stalkSubalgebra_of_isIntegral_sections {x : S} {U : S.Opens} (hx : x ∈ U) (w : K)
    (hw : letI := (sectionsToField M (genericPoint_mem_of_mem hx)).toAlgebra; IsIntegral Γ(S, U) w) : IsIntegral (M.stalkSubalgebra x) w := by
  letI := (sectionsToField M (genericPoint_mem_of_mem hx)).toAlgebra
  letI : Algebra Γ(S, U) (M.stalkSubalgebra x) := ((sectionsToField M (genericPoint_mem_of_mem hx)).codRestrict (M.stalkSubalgebra x).toSubring fun a => by
    rw [← stalkToField_germ M hx a]; exact stalkToField_mem_stalkSubalgebra M _).toAlgebra
  have : IsScalarTower Γ(S, U) (M.stalkSubalgebra x) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact hw.tower_top

theorem exists_unit_mul_mem_normalizationModel_of_isIntegral {x : S} {U : S.Opens} (hU : IsAffineOpen U) (hx : x ∈ U) (z : K) (hz : IsIntegral (M.stalkSubalgebra x) z) :
    ∃ m : Γ(S, U), IsUnit ((S.presheaf.germ U x hx).hom m) ∧
      ∃ b : Γ(normalization S, normalizationMap S ⁻¹ᵁ U), sectionsToField M (genericPoint_mem_of_mem hx) m * z = sectionsToField (normalizationModel M hNF) (genericPoint_normalization_mem_preimage (genericPoint_mem_of_mem hx)) b := by
  letI : Algebra Γ(S, U) (S.presheaf.stalk x) := (S.presheaf.germ U x hx).hom.toAlgebra
  have := hU.isLocalization_stalk ⟨x, hx⟩
  letI : Algebra (S.presheaf.stalk x) K := (stalkToField M x).toAlgebra
  letI : Algebra Γ(S, U) K := (sectionsToField M (genericPoint_mem_of_mem hx)).toAlgebra
  have : IsScalarTower Γ(S, U) (S.presheaf.stalk x) K :=
    IsScalarTower.of_algebraMap_eq fun a => (stalkToField_germ M hx a).symm
  letI : Algebra (S.presheaf.stalk x) (M.stalkSubalgebra x) := (stalkEquivSubalgebra M x).toRingHom.toAlgebra
  have : IsScalarTower (S.presheaf.stalk x) (M.stalkSubalgebra x) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsIntegral (S.presheaf.stalk x) (M.stalkSubalgebra x) := ⟨fun y => by
    obtain ⟨a, rfl⟩ := (stalkEquivSubalgebra M x).surjective y
    exact isIntegral_algebraMap⟩
  have hz' : IsIntegral (S.presheaf.stalk x) z := isIntegral_trans z hz
  obtain ⟨⟨m, hm⟩, hmz⟩ := IsIntegral.exists_multiple_integral_of_isLocalization
    (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl z hz'
  obtain ⟨b, hb⟩ := exists_sectionsToField_normalizationModel_eq_of_isIntegral M hNF (genericPoint_mem_of_mem hx) hU _ hmz
  refine ⟨m, (IsLocalization.AtPrime.isUnit_to_map_iff _ _ m).2 hm, b, ?_⟩
  rw [hb]
  rfl

theorem isUnitIn_normalizationModel_of_isUnit_germ {x' : normalization S} {U : S.Opens} (hx' : normalizationMap S x' ∈ U) (m : Γ(S, U))
    (hm : IsUnit ((S.presheaf.germ U (normalizationMap S x') hx').hom m)) :
    IsUnitIn ((normalizationModel M hNF).stalkSubalgebra x') (sectionsToField M (genericPoint_mem_of_mem hx') m) := by
  have : sectionsToField M (genericPoint_mem_of_mem hx') m = stalkToField (normalizationModel M hNF) x' ((normalizationMap S).stalkMap x' ((S.presheaf.germ U (normalizationMap S x') hx').hom m)) := by
    rw [stalkToField_normalizationModel_stalkMap, stalkToField_germ]
  rw [this, isUnitIn_stalkToField_iff]
  exact hm.map _

theorem sectionsToField_mem_normalizationModel_stalkSubalgebra {x' : normalization S} {W : (normalization S).Opens} (hx' : x' ∈ W) (b : Γ(normalization S, W)) :
    sectionsToField (normalizationModel M hNF) (genericPoint_mem_of_mem hx') b ∈ (normalizationModel M hNF).stalkSubalgebra x' := by
  rw [← stalkToField_germ (normalizationModel M hNF) hx']; exact stalkToField_mem_stalkSubalgebra _ _

theorem normalizationModel_stalkSubalgebra_mem_spec (x' : normalization S) : (normalizationModel M hNF).stalkSubalgebra x' ∈ spec (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalization (M.stalkSubalgebra (normalizationMap S x'))) := by
  have := isFinite_normalizationMap M hNF
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (normalizationMap S x')) isOpen_univ
  have hW : IsAffineOpen (normalizationMap S ⁻¹ᵁ U) := hU.preimage (normalizationMap S)
  have hx' : x' ∈ normalizationMap S ⁻¹ᵁ U := hxU
  rw [Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.mem_spec_iff]
  refine ⟨isLocalSubalgebra_stalkSubalgebra _ x', ⟨fun z hz => ?_, fun y hy => ?_⟩⟩
  · obtain ⟨m, hm, b, hb⟩ := exists_unit_mul_mem_normalizationModel_of_isIntegral M hNF hU hxU z (Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.mem_normalization.1 hz)
    have hu := isUnitIn_normalizationModel_of_isUnit_germ M hNF hxU m hm
    have hz' : z = sectionsToField (normalizationModel M hNF) (genericPoint_mem_of_mem hx') b * (sectionsToField M (genericPoint_mem_of_mem hxU) m)⁻¹ := by
      rw [show sectionsToField (normalizationModel M hNF) (genericPoint_mem_of_mem hx') b = sectionsToField (normalizationModel M hNF) (genericPoint_normalization_mem_preimage (genericPoint_mem_of_mem hxU)) b from rfl, ← hb,
        mul_comm (sectionsToField M _ m) z, mul_assoc, mul_inv_cancel₀ hu.2.1, mul_one]
    rw [hz']
    exact mul_mem (sectionsToField_mem_normalizationModel_stalkSubalgebra M hNF hx' b) hu.2.2
  · obtain ⟨c, rfl⟩ := (mem_stalkSubalgebra_iff _).1 hy
    obtain ⟨b, t, ht, hct⟩ := exists_mul_germ_eq_germ hW hx' c
    have hu : IsUnitIn ((normalizationModel M hNF).stalkSubalgebra x') (sectionsToField (normalizationModel M hNF) (genericPoint_mem_of_mem hx') t) := by
      rw [← stalkToField_germ (normalizationModel M hNF) hx']; exact (isUnitIn_stalkToField_iff _ _).2 ht
    refine ⟨sectionsToField (normalizationModel M hNF) (genericPoint_mem_of_mem hx') b, ?_, sectionsToField (normalizationModel M hNF) (genericPoint_mem_of_mem hx') t, ?_, hu, ?_⟩
    · exact Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.mem_normalization.2 (isIntegral_stalkSubalgebra_of_isIntegral_sections M hxU _ (isIntegral_sectionsToField_normalizationModel M hNF (genericPoint_mem_of_mem hxU) hU b))
    · exact Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.mem_normalization.2 (isIntegral_stalkSubalgebra_of_isIntegral_sections M hxU _ (isIntegral_sectionsToField_normalizationModel M hNF (genericPoint_mem_of_mem hxU) hU t))
    · have h2 := congrArg (stalkToField (normalizationModel M hNF) x') hct
      rw [map_mul, stalkToField_germ, stalkToField_germ] at h2
      rw [← h2, mul_div_cancel_right₀ _ hu.2.1]

end Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels.NormalizationModels
