import Desingularization.LogResolution.StableChartRefinement.ImageHomToRange
import Desingularization.LogResolution.StableChartRefinement.ThetaAtZero
import Desingularization.LogResolution.StableChartRefinement.LogNormalizer
open Set IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords.PointThroughImage
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.PushedFamilies.GroupLaw

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem bijective_imageOnEmptyAdjoinToRange (Y : PushedValuation X) : Function.Bijective (imageOnEmptyAdjoinToRange Y) := by
  refine ⟨(imageOnEmptyAdjoinToRange Y).toRingHom.injective, fun z => ?_⟩
  obtain ⟨g, hg⟩ := AlgHom.mem_fieldRange.1 z.2
  exact ⟨g, Subtype.ext (by rw [coe_imageOnEmptyAdjoinToRange]; exact hg)⟩

noncomputable def adjoinEquivImage (Y : PushedValuation X) : adjoinTuple (adjoinTuple K ![Y.u]) (![] : Fin 0 → Ω) ≃ₐ[k] (imageOnEmptyAdjoin Y).fieldRange :=
  AlgEquiv.ofBijective (imageOnEmptyAdjoinToRange Y) (bijective_imageOnEmptyAdjoinToRange Y)

noncomputable def pointThroughImage (Y : PushedValuation X) (Q' : adjoinTuple K ![Y.u] →ₐ[k] Ω) : (imageOnEmptyAdjoin Y).fieldRange →ₐ[k] Ω :=
  (Q'.comp (IntermediateField.inclusion (adjoinTuple_empty_le K Y.u))).comp (adjoinEquivImage Y).symm.toAlgHom

theorem pointThroughImage_apply_of_eq_embedding (Y : PushedValuation X) (Q' : adjoinTuple K ![Y.u] →ₐ[k] Ω) (z : (imageOnEmptyAdjoin Y).fieldRange) (g : adjoinTuple K ![Y.u])
    (hz : (z : Ω) = Y.Q g) : pointThroughImage Y Q' z = Q' g := by
  let g₀ : adjoinTuple (adjoinTuple K ![Y.u]) (![] : Fin 0 → Ω) := ⟨g, (le_sup_left : adjoinTuple K ![Y.u] ≤ _) g.2⟩
  have hz' : z = adjoinEquivImage Y g₀ := Subtype.ext (by
    show (z : Ω) = ((imageOnEmptyAdjoinToRange Y g₀ : (imageOnEmptyAdjoin Y).fieldRange) : Ω)
    rw [coe_imageOnEmptyAdjoinToRange, imageOnEmptyAdjoin_eq_embedding Y g g₀ rfl, hz])
  show Q' (IntermediateField.inclusion (adjoinTuple_empty_le K Y.u) ((adjoinEquivImage Y).symm z)) = Q' g
  rw [hz', AlgEquiv.symm_apply_apply]
  congr 1

theorem pointThroughImage_apply_of_eq_imageOnEmptyAdjoin (Y : PushedValuation X) (Q' : adjoinTuple K ![Y.u] →ₐ[k] Ω) (z : (imageOnEmptyAdjoin Y).fieldRange)
    (g : adjoinTuple (adjoinTuple K ![Y.u]) (![] : Fin 0 → Ω)) (hz : (z : Ω) = imageOnEmptyAdjoin Y g) :
    pointThroughImage Y Q' z = Q' (IntermediateField.inclusion (adjoinTuple_empty_le K Y.u) g) :=
  pointThroughImage_apply_of_eq_embedding Y Q' z _ (by rw [hz, imageOnEmptyAdjoin_apply])

theorem coe_inclusion_adjoinTuple_empty (Y : PushedValuation X) (g : adjoinTuple (adjoinTuple K ![Y.u]) (![] : Fin 0 → Ω)) :
    ((IntermediateField.inclusion (adjoinTuple_empty_le K Y.u) g : adjoinTuple K ![Y.u]) : Ω) = g :=
  IntermediateField.coe_inclusion _ _

theorem exists_embedding_apply_eq_of_mem_fieldRange (Y : PushedValuation X) (z : (imageOnEmptyAdjoin Y).fieldRange) : ∃ g : adjoinTuple K ![Y.u], (z : Ω) = Y.Q g := by
  obtain ⟨g, hg⟩ := AlgHom.mem_fieldRange.1 z.2
  exact ⟨IntermediateField.inclusion (adjoinTuple_empty_le K Y.u) g, by rw [← hg]; rfl⟩

theorem norm_pointThroughImage (Y : PushedValuation X) (Q' : adjoinTuple K ![Y.u] →ₐ[k] Ω) (hQ' : ∀ f, ‖Q' f‖ = ‖Y.Q f‖)
    (z : (imageOnEmptyAdjoin Y).fieldRange) : ‖pointThroughImage Y Q' z‖ = ‖(z : Ω)‖ := by
  obtain ⟨g, hg⟩ := exists_embedding_apply_eq_of_mem_fieldRange Y z
  rw [pointThroughImage_apply_of_eq_embedding Y Q' z g hg, hQ', hg]

theorem nnnorm_pointThroughImage (Y : PushedValuation X) (Q' : adjoinTuple K ![Y.u] →ₐ[k] Ω) (hQ' : ∀ f, ‖Q' f‖ = ‖Y.Q f‖)
    (z : (imageOnEmptyAdjoin Y).fieldRange) : ‖pointThroughImage Y Q' z‖₊ = ‖(z : Ω)‖₊ := by
  rw [← NNReal.coe_inj, coe_nnnorm, coe_nnnorm]
  exact norm_pointThroughImage Y Q' hQ' z

end
end Desingularization.LogResolution.AdditiveWords.PointThroughImage
