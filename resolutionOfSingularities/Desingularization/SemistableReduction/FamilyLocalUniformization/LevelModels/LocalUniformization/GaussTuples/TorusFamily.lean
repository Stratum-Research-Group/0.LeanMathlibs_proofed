import Desingularization.SemistableReduction.LevelModels.LocalUniformization.GaussTuples.TorusStableLaterChart
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussTorusHenselization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselizationMaps
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.NormPreservingTorusAction
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.ChartTransport
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ParamAdjunction
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.DynamicsOfGenericPush
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
namespace NormPreservingTorusAction
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem isGaussTuple_of_isGaussTuple_append {K : IntermediateField k Ω} (Q : K →ₐ[k] Ω) {N M : ℕ} {a : Fin N → Ω} {c : Fin M → Ω}
    (h : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) Q (Fin.append a c) 1) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) Q a 1 := by
  refine ⟨fun i => by simpa using h.1 (Fin.castAdd M i), fun p d => ?_⟩
  have key := h.2 (MvPolynomial.rename (Fin.castAdd M) p) (Finsupp.mapDomain (Fin.castAdd M) d)
  rw [MvPolynomial.coeff_rename_mapDomain _ (Fin.castAdd_injective N M),
    MvPolynomial.eval₂_rename] at key
  simpa [Function.comp_def] using key

theorem adjoinParams_le_adjoinParams_adjoinParams (L : IntermediateField k Ω) {m N : ℕ} (bv : Fin m → Ω) (a : Fin N → Ω) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams L a ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams L bv) a :=
  Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CastChart.adjoinParams_mono (le_sup_left : L ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams L bv) a

theorem map_mem_henselization_of_isNormPreservingTorusAction {L : IntermediateField k Ω} {m N : ℕ} {bv : Fin m → Ω} {a : Fin N → Ω} {K' : IntermediateField k Ω}
    (hGa : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K'.val a 1) {g : Ω ≃ₐ[k] Ω} (hg : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsNormPreservingTorusAction (L : Set Ω) (Set.range bv) a g) :
    ∀ f ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams L bv, g f ∈ Desingularization.SemistableReduction.TerminalPresentations.henselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams L bv) a) ∧ g.symm f ∈ Desingularization.SemistableReduction.TerminalPresentations.henselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams L bv) a) := by
  have hH := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.GaussTorus.henselizationIsImmediateField_normValuation (k := k) (Ω := Ω)
  have hLE : L ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams L bv) a := le_trans le_sup_left le_sup_left
  have hbv : ∀ i, bv i ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams L bv) a :=
    fun i => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CastChart.mem_adjoinParams_of_mem _ a (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CastChart.apply_mem_adjoinParams L bv i)
  have hfixLa : ∀ f ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams L a, g f = f := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.StabilizingGaussExtensionCorankSucc.apply_eq_self_of_mem_adjoinParams g hg.2.2.1 hg.2.1
  intro f hf
  constructor
  · refine Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EventuallyOnCharts.adjoinParams_map_mem_henselization hH g L _ bv (fun f hf => ?_) (fun i => ?_) f hf
    · rw [hg.2.2.1 f hf]
      exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.GaussTorus.mem_henselization_of_mem (hLE hf)
    · obtain ⟨w, hw, -, hgw⟩ := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.PointsUnderAutomorphisms.NormPreservingTorusAction.exists_norm_one_mul_of_isNormPreservingTorusAction hGa hg ⟨i, rfl⟩
      rw [hgw]
      exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.GaussTorus.mem_henselization_of_mem (mul_mem (hbv i) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.NormPreservingTorusAction.adjoinParams_le_adjoinParams_adjoinParams L bv a hw))
  · refine Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EventuallyOnCharts.adjoinParams_map_mem_henselization hH g.symm L _ bv (fun f hf => ?_) (fun i => ?_) f hf
    · rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.GaussTorus.symm_apply_eq_self_of_apply_eq_self (hg.2.2.1 f hf)]
      exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.GaussTorus.mem_henselization_of_mem (hLE hf)
    · obtain ⟨w, hw, hw1, hgw⟩ := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.PointsUnderAutomorphisms.NormPreservingTorusAction.exists_norm_one_mul_of_isNormPreservingTorusAction hGa hg ⟨i, rfl⟩
      have hw0 : w ≠ 0 := by
        intro h
        rw [h, norm_zero] at hw1
        exact zero_ne_one hw1
      have hsy : g.symm (bv i) = bv i * w⁻¹ := by
        rw [AlgEquiv.symm_apply_eq, map_mul, map_inv₀, hfixLa w hw, hgw, mul_assoc,
          mul_inv_cancel₀ hw0, mul_one]
      rw [hsy]
      exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.GaussTorus.mem_henselization_of_mem (mul_mem (hbv i) (inv_mem (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.NormPreservingTorusAction.adjoinParams_le_adjoinParams_adjoinParams L bv a hw)))

noncomputable def torusFamily {L : IntermediateField k Ω} {m N : ℕ} {bv : Fin m → Ω} {a : Fin N → Ω}
    {K' : IntermediateField k Ω} (hGa : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K'.val a 1) (g : Ω ≃ₐ[k] Ω)
    (hg : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsNormPreservingTorusAction (L : Set Ω) (Set.range bv) a g) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams L bv) a where
  g := g
  iso := hg.1
  map_param := hg.2.1
  hens_eq := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.GaussTorus.image_henselization_adjoinParams_eq hg.1 hg.2.1 (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.NormPreservingTorusAction.map_mem_henselization_of_isNormPreservingTorusAction hGa hg)

theorem image_henselization_eq_of_isNormPreservingTorusAction {L : IntermediateField k Ω} {m N : ℕ} {bv : Fin m → Ω} {a : Fin N → Ω}
    {K' : IntermediateField k Ω} (hGa : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K'.val a 1) {g : Ω ≃ₐ[k] Ω}
    (hg : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsNormPreservingTorusAction (L : Set Ω) (Set.range bv) a g) :
    g '' Desingularization.SemistableReduction.TerminalPresentations.henselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams L bv) a) = Desingularization.SemistableReduction.TerminalPresentations.henselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams L bv) a) :=
  Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.GaussTorus.image_henselization_adjoinParams_eq hg.1 hg.2.1 (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.NormPreservingTorusAction.map_mem_henselization_of_isNormPreservingTorusAction hGa hg)

end NormPreservingTorusAction
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction
