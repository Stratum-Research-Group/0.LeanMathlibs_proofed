import Desingularization.SemistableReduction.PushedTowers.TorusStableLaterVariables
import Desingularization.SemistableReduction.StableCharts.GaussTorusAction
import Desingularization.SemistableReduction.StableCharts.HenselizationMap
import Desingularization.SemistableReduction.StableCharts.IsometryOnVariables
import Desingularization.SemistableReduction.StableCharts.ChartOfEquality
import Desingularization.SemistableReduction.StableCharts.AdjoinTuple
import Desingularization.SemistableReduction.StableCharts.Dynamics
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.PushedInductionDatum
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions
namespace TorusActionHenselization
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem isGaussTuple_of_isGaussTuple_append {K : IntermediateField k Ω} (Q : K →ₐ[k] Ω) {N M : ℕ} {a : Fin N → Ω} {c : Fin M → Ω}
    (h : IsGaussTuple (normValuation Ω) Q (Fin.append a c) 1) : IsGaussTuple (normValuation Ω) Q a 1 := by
  refine ⟨fun i => by simpa using h.1 (Fin.castAdd M i), fun p d => ?_⟩
  have := h.2 (MvPolynomial.rename (Fin.castAdd M) p) (Finsupp.mapDomain (Fin.castAdd M) d)
  rw [MvPolynomial.coeff_rename_mapDomain _ (Fin.castAdd_injective N M), MvPolynomial.eval₂_rename] at this
  simpa [Function.comp_def] using this

theorem adjoinTuple_le_adjoinTuple_adjoinTuple (L : IntermediateField k Ω) {m N : ℕ} (bv : Fin m → Ω) (a : Fin N → Ω) :
    adjoinTuple L a ≤ adjoinTuple (adjoinTuple L bv) a :=
  ChartCast.adjoinTuple_mono (le_sup_left : L ≤ adjoinTuple L bv) a

theorem mem_henselization_of_isTorusAction {L : IntermediateField k Ω} {m N : ℕ} {bv : Fin m → Ω} {a : Fin N → Ω} {K' : IntermediateField k Ω}
    (hGa : IsGaussTuple (normValuation Ω) K'.val a 1) {g : Ω ≃ₐ[k] Ω} (hg : IsTorusAction (L : Set Ω) (Set.range bv) a g) :
    ∀ f ∈ adjoinTuple L bv, g f ∈ Desingularization.henselization (normValuation Ω) (adjoinTuple (adjoinTuple L bv) a) ∧ g.symm f ∈ Desingularization.henselization (normValuation Ω) (adjoinTuple (adjoinTuple L bv) a) := by
  have hH := GaussTorusAction.henselizationIsImmediateIdempotent_normValuation (k := k) (Ω := Ω)
  have hLE : L ≤ adjoinTuple (adjoinTuple L bv) a := le_trans le_sup_left le_sup_left
  have hbv : ∀ i, bv i ∈ adjoinTuple (adjoinTuple L bv) a := fun i => ChartCast.mem_adjoinTuple_of_mem _ a (ChartCast.mem_adjoinTuple L bv i)
  have hfixLa : ∀ f ∈ adjoinTuple L a, g f = f := FlowStabilizationCorankSucc.apply_eq_self_of_mem_adjoinTuple g hg.2.2.1 hg.2.1
  intro f hf
  constructor
  · refine DominatingCharts.map_mem_henselization_of_adjoinTuple hH g L _ bv (fun f hf => ?_) (fun i => ?_) f hf
    · rw [hg.2.2.1 f hf]; exact GaussTorusAction.mem_henselization_of_mem (hLE hf)
    · obtain ⟨w, hw, -, hgw⟩ := StableToricRefinement.AutomorphismPoints.NormOneMultiplier.exists_norm_one_multiplier_mem_adjoinTuple hGa hg ⟨i, rfl⟩
      rw [hgw]; exact GaussTorusAction.mem_henselization_of_mem (mul_mem (hbv i) (adjoinTuple_le_adjoinTuple_adjoinTuple L bv a hw))
  · refine DominatingCharts.map_mem_henselization_of_adjoinTuple hH g.symm L _ bv (fun f hf => ?_) (fun i => ?_) f hf
    · rw [GaussTorusAction.symm_apply_eq_self_of_apply_eq_self (hg.2.2.1 f hf)]; exact GaussTorusAction.mem_henselization_of_mem (hLE hf)
    · obtain ⟨w, hw, hw1, hgw⟩ := StableToricRefinement.AutomorphismPoints.NormOneMultiplier.exists_norm_one_multiplier_mem_adjoinTuple hGa hg ⟨i, rfl⟩
      have hw0 : w ≠ 0 := by intro h; rw [h, norm_zero] at hw1; exact zero_ne_one hw1
      have : g.symm (bv i) = bv i * w⁻¹ := by
        rw [AlgEquiv.symm_apply_eq, map_mul, map_inv₀, hfixLa w hw, hgw, mul_assoc, mul_inv_cancel₀ hw0, mul_one]
      rw [this]
      exact GaussTorusAction.mem_henselization_of_mem (mul_mem (hbv i) (inv_mem (adjoinTuple_le_adjoinTuple_adjoinTuple L bv a hw)))

noncomputable def isometricFamilyOfIsTorus {L : IntermediateField k Ω} {m N : ℕ} {bv : Fin m → Ω} {a : Fin N → Ω}
    {K' : IntermediateField k Ω} (hGa : IsGaussTuple (normValuation Ω) K'.val a 1) (g : Ω ≃ₐ[k] Ω)
    (hg : IsTorusAction (L : Set Ω) (Set.range bv) a g) : IsometricFamily (adjoinTuple L bv) a where
  g := g
  iso := hg.1
  apply_param := hg.2.1
  hens_eq := GaussTorusAction.image_henselization_adjoinTuple_eq hg.1 hg.2.1 (mem_henselization_of_isTorusAction hGa hg)

theorem image_henselization_eq_of_isTorusAction {L : IntermediateField k Ω} {m N : ℕ} {bv : Fin m → Ω} {a : Fin N → Ω}
    {K' : IntermediateField k Ω} (hGa : IsGaussTuple (normValuation Ω) K'.val a 1) {g : Ω ≃ₐ[k] Ω}
    (hg : IsTorusAction (L : Set Ω) (Set.range bv) a g) :
    g '' Desingularization.henselization (normValuation Ω) (adjoinTuple (adjoinTuple L bv) a) = Desingularization.henselization (normValuation Ω) (adjoinTuple (adjoinTuple L bv) a) :=
  GaussTorusAction.image_henselization_adjoinTuple_eq hg.1 hg.2.1 (mem_henselization_of_isTorusAction hGa hg)

end TorusActionHenselization
end Desingularization.SemistableReduction.FormalFlows.PushedInductionDatum
