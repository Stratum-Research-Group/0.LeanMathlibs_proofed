import Desingularization.SemistableReduction.StableCharts.ImageAlgHom
import Desingularization.SemistableReduction.StableCharts.PointAtZero
import Desingularization.SemistableReduction.StableCharts.LogNormalizer
open Set IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.EquivariantActions.PointOnRange
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.CompatibleFamilyGroupLaw

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA}

theorem bijective_restrictAdjoinEmptyOntoRange (Y : PushedEmbedding X) : Function.Bijective (restrictAdjoinEmptyOntoRange Y) := by
  refine ⟨(restrictAdjoinEmptyOntoRange Y).toRingHom.injective, fun z => ?_⟩
  obtain ⟨g, hg⟩ := AlgHom.mem_fieldRange.1 z.2
  exact ⟨g, Subtype.ext (by rw [coe_restrictAdjoinEmptyOntoRange_apply]; exact hg)⟩

noncomputable def adjoinEmptyEquivRange (Y : PushedEmbedding X) : adjoinTuple (adjoinTuple K ![Y.u]) (![] : Fin 0 → Ω) ≃ₐ[k] (restrictAdjoinEmpty Y).fieldRange :=
  AlgEquiv.ofBijective (restrictAdjoinEmptyOntoRange Y) (bijective_restrictAdjoinEmptyOntoRange Y)

noncomputable def pointOnRange (Y : PushedEmbedding X) (Q' : adjoinTuple K ![Y.u] →ₐ[k] Ω) : (restrictAdjoinEmpty Y).fieldRange →ₐ[k] Ω :=
  (Q'.comp (IntermediateField.inclusion (adjoinTuple_adjoinTuple_empty_le K Y.u))).comp (adjoinEmptyEquivRange Y).symm.toAlgHom

theorem pointOnRange_eq_of_eq_embedding (Y : PushedEmbedding X) (Q' : adjoinTuple K ![Y.u] →ₐ[k] Ω) (z : (restrictAdjoinEmpty Y).fieldRange) (g : adjoinTuple K ![Y.u])
    (hz : (z : Ω) = Y.Q g) : pointOnRange Y Q' z = Q' g := by
  let g₀ : adjoinTuple (adjoinTuple K ![Y.u]) (![] : Fin 0 → Ω) := ⟨g, (le_sup_left : adjoinTuple K ![Y.u] ≤ _) g.2⟩
  have hz' : z = adjoinEmptyEquivRange Y g₀ := Subtype.ext (by
    show (z : Ω) = ((restrictAdjoinEmptyOntoRange Y g₀ : (restrictAdjoinEmpty Y).fieldRange) : Ω)
    rw [coe_restrictAdjoinEmptyOntoRange_apply, restrictAdjoinEmpty_eq_embedding_of_coe_eq Y g g₀ rfl, hz])
  show Q' (IntermediateField.inclusion (adjoinTuple_adjoinTuple_empty_le K Y.u) ((adjoinEmptyEquivRange Y).symm z)) = Q' g
  rw [hz', AlgEquiv.symm_apply_apply]
  congr 1

theorem pointOnRange_eq_of_eq_restrictAdjoinEmpty (Y : PushedEmbedding X) (Q' : adjoinTuple K ![Y.u] →ₐ[k] Ω) (z : (restrictAdjoinEmpty Y).fieldRange)
    (g : adjoinTuple (adjoinTuple K ![Y.u]) (![] : Fin 0 → Ω)) (hz : (z : Ω) = restrictAdjoinEmpty Y g) :
    pointOnRange Y Q' z = Q' (IntermediateField.inclusion (adjoinTuple_adjoinTuple_empty_le K Y.u) g) :=
  pointOnRange_eq_of_eq_embedding Y Q' z _ (by rw [hz, restrictAdjoinEmpty_apply])

theorem coe_inclusion_adjoinTuple_empty (Y : PushedEmbedding X) (g : adjoinTuple (adjoinTuple K ![Y.u]) (![] : Fin 0 → Ω)) :
    ((IntermediateField.inclusion (adjoinTuple_adjoinTuple_empty_le K Y.u) g : adjoinTuple K ![Y.u]) : Ω) = g :=
  IntermediateField.coe_inclusion _ _

theorem exists_embedding_eq_of_mem_fieldRange (Y : PushedEmbedding X) (z : (restrictAdjoinEmpty Y).fieldRange) : ∃ g : adjoinTuple K ![Y.u], (z : Ω) = Y.Q g := by
  obtain ⟨g, hg⟩ := AlgHom.mem_fieldRange.1 z.2
  exact ⟨IntermediateField.inclusion (adjoinTuple_adjoinTuple_empty_le K Y.u) g, by rw [← hg]; rfl⟩

theorem norm_pointOnRange (Y : PushedEmbedding X) (Q' : adjoinTuple K ![Y.u] →ₐ[k] Ω) (hQ' : ∀ f, ‖Q' f‖ = ‖Y.Q f‖)
    (z : (restrictAdjoinEmpty Y).fieldRange) : ‖pointOnRange Y Q' z‖ = ‖(z : Ω)‖ := by
  obtain ⟨g, hg⟩ := exists_embedding_eq_of_mem_fieldRange Y z
  rw [pointOnRange_eq_of_eq_embedding Y Q' z g hg, hQ', hg]

theorem nnnorm_pointOnRange (Y : PushedEmbedding X) (Q' : adjoinTuple K ![Y.u] →ₐ[k] Ω) (hQ' : ∀ f, ‖Q' f‖ = ‖Y.Q f‖)
    (z : (restrictAdjoinEmpty Y).fieldRange) : ‖pointOnRange Y Q' z‖₊ = ‖(z : Ω)‖₊ := by
  rw [← NNReal.coe_inj, coe_nnnorm, coe_nnnorm]
  exact norm_pointOnRange Y Q' hQ' z

end
end Desingularization.SemistableReduction.EquivariantActions.PointOnRange
