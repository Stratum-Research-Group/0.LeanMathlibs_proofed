import Desingularization.LogResolution.StableChartRefinement.ToricRefinementTower
import Desingularization.LogResolution.StableChartRefinement.ChartPointTower
import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.TranslationAction
import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.BallCriterion
import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.ToricStability
import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.ChartCriteria
import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.LogJacobian
import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.PositiveCharacteristicStability
import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.ChartTranslation
import Desingularization.LogResolution.ValuationCharts.PrimeSubfield
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.LargeHahnField
open Desingularization.LogResolution.LocalMonomialization
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] {L : IntermediateField k Ω}

def toFormalFlow (A : FormalFlow L) : Desingularization.LogResolution.FormalFlows.PowerSeriesFlow L :=
  ⟨A.τ, A.τ0, A.cap, A.cap_pos, A.cap_lt, A.Sg, A.Sg_aff, A.Sg_co, A.D, A.tt, A.tt_mem, A.pb, A.span, A.poly, A.lawc,
    A.law_le, A.expansion_groupLawConst, A.law⟩

def ofFormalFlow (A : Desingularization.LogResolution.FormalFlows.PowerSeriesFlow L) : FormalFlow L :=
  ⟨A.τ, A.τ0, A.cap, A.cap_pos, A.cap_lt, A.Sg, A.Sg_aff, A.Sg_co, A.D, A.tt, A.tt_mem, A.pb, A.span, A.poly, A.lawc,
    A.law_le, A.map_lawConst_eq_C, A.law⟩

def toAutomorphismFamily {κ : Subfield Ω} {N : ℕ} {a : Fin N → Ω} (Φ : AutomorphismFamily κ L a) : Desingularization.LogResolution.FormalFlows.TranslationAutomorphism.IsometricAutFixing L a := ⟨Φ.g, Φ.iso, Φ.apply_param_eq⟩

noncomputable def residueFieldCard (Ω : Type u) [NormedField Ω] [IsUltrametricDist Ω] : Cardinal.{u} :=
  Cardinal.mk (IsLocalRing.ResidueField (normValuation Ω).valuationSubring)

theorem isCardinalSaturated_residueFieldCard (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (hB : IsLargeHahnField k Ω) : Desingularization.LogResolution.FormalFlows.TranslationAutomorphism.IsCardinalSaturated k Ω (residueFieldCard Ω) := by
  have h0 : Cardinal.aleph0 < residueFieldCard Ω := (le_max_right _ _).trans_lt hB.sm0
  refine ⟨fun M hM σ hσ => ?_, fun M hM n r hr => hB.gauss M (max_lt hM h0) n r hr⟩
  let M' : IntermediateField k Ω := M.toIntermediateField fun c => (bot_le : (⊥ : Subfield Ω) ≤ M) (hk c)
  obtain ⟨j, hj, hjσ⟩ := hB.ext M' (max_lt hM h0) (Desingularization.LogResolution.FormalFlows.TranslationAutomorphism.algHomOfRingHom hk (L := M') σ) hσ
  exact ⟨j, hj, hjσ⟩

theorem isNormSurjective_of_isLargeHahnField (hB : IsLargeHahnField k Ω) : Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization.IsNormSurjective Ω := by
  intro ρ hρ
  rcases hρ.eq_or_lt with rfl | h
  · exact ⟨0, norm_zero⟩
  obtain ⟨b, hb, -⟩ := hB.gauss ⊥ hB.sm0 1 (fun _ => ⟨ρ, hρ⟩) fun _ => h
  exact ⟨b 0, congrArg (fun x : ℝ≥0 => (x : ℝ)) (hb 0)⟩

theorem corank_eq_numParamCoords (p : ℕ) [Fact p.Prime] [CharP Ω p] (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω))
    {κ : Subfield Ω} (C : ValuationChart (normValuation Ω) L) (hC : C.IsCenterOfFiniteType κ) : corank κ L = C.c := by
  have hκ : ∀ c ∈ κ, c ∈ L := by
    obtain ⟨B, hB, -⟩ := hC
    exact fun c hc => hB.le_toSubalgebra (hB.ground_subset c hc)
  have hL : ∀ f, f ∈ adjoin κ (L : Set Ω) ↔ f ∈ L := fun f =>
    ⟨fun hf => (adjoin_le_iff.2 (fun x hx => hx) :
      adjoin κ (L : Set Ω) ≤ L.toSubfield.toIntermediateField fun c : κ => hκ c c.2) hf, fun hf => subset_adjoin κ _ hf⟩
  exact (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.trdeg_eq_numCoords_add_residueTrdeg p hk C hC _ hL).2.2.symm

theorem isInUnitBall_normValuation_iff {S : Subalgebra k Ω} {r : ℕ} {x : Fin r → Ω} {π : S →ₐ[k] Ω} :
    IsInUnitBall (normValuation Ω) S x π ↔ Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization.IsInUnitBall S x π := by
  constructor
  · rintro ⟨⟨θ, h1, h2⟩, h3⟩
    exact ⟨⟨θ, h1, h2⟩, h3⟩
  · rintro ⟨⟨θ, h1, h2⟩, h3⟩
    exact ⟨⟨⟨θ, (norm_nonneg _).trans (h2 0)⟩, h1, h2⟩, h3⟩

theorem mem_henselizationOver_of_mem [CompleteSpace Ω] {κ : Subfield Ω} {F : IntermediateField k Ω} {f : Ω} (hf : f ∈ F) : f ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κ (normValuation Ω) F :=
  Desingularization.LogResolution.ThickLocalUniformization.NondegenerateZeros.mem_sharpClosure_of_mem hf

end Desingularization.LogResolution.PushedBall.LargeHahnField
