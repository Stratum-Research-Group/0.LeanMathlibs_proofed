import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.GaussTuples.NormSubOneLtOne
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.GaussTuples.BallMoveTransfer
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
namespace OneUnitNormBounds
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem mem_of_mem_axisRing {L : IntermediateField k Ω} (A : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FormalFlow L) {x : Ω} (hx : x ∈ A.Sg) : x ∈ L := by
  obtain ⟨B, hB, hS⟩ := A.Sg_aff
  have : x ∈ (A.Sg : Set Ω) := hx
  rw [hS] at this
  obtain ⟨g, hg, h, hh, -, rfl⟩ := this
  have hgL : g ∈ L := (hB.2.2 g).2 ⟨g, hg, 1, one_mem _, by simp⟩
  have hhL : h ∈ L := (hB.2.2 h).2 ⟨h, hh, 1, one_mem _, by simp⟩
  exact div_mem hgL hhL

theorem mem_centerSubalgebra_of_mem (B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω) {x : Ω} (hx : x ∈ B) : x ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenterSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) B := by
  show x ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.localizationAtCenter (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) B
  exact ⟨x, hx, 1, one_mem _, map_one _, (div_one x).symm⟩

theorem adjoin_image_axisRing_eq {L : IntermediateField k Ω} (A : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.FormalFlow L) :
    Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) ((fun f : L => L.val f) '' {f : L | (f : Ω) ∈ A.Sg}) = A.Sg := by
  have h : ((fun f : L => L.val f) '' {f : L | (f : Ω) ∈ A.Sg}) = (A.Sg : Set Ω) := by
    ext x; constructor
    · rintro ⟨f, hf, rfl⟩; exact hf
    · intro hx; exact ⟨⟨x, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.OneUnitNormBounds.mem_of_mem_axisRing A hx⟩, hx, rfl⟩
  rw [h, Algebra.adjoin_eq]

variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA} {Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X}

def liftBaseToDoubleAdjoin (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (f : K) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b :=
  ⟨f, (le_sup_left : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u] ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b) ((le_sup_left : K ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) f.2)⟩

theorem extensionEmbedding_liftBaseToDoubleAdjoin (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (f : K) : Z.Qb (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.OneUnitNormBounds.liftBaseToDoubleAdjoin Z f) = Y.Q (inclusion le_sup_left f) :=
  Z.Qb_Q _ _ rfl

theorem var_mem_fieldRange_extensionEmbedding (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) : Y.u ∈ Z.Qb.fieldRange := by
  let u' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u] := ⟨Y.u, (le_sup_right : adjoin k (Set.range ![Y.u]) ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) (subset_adjoin k _ ⟨0, rfl⟩)⟩
  let u'' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b := ⟨Y.u, (le_sup_left : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u] ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b) u'.2⟩
  exact AlgHom.mem_fieldRange.2 ⟨u'', by rw [Z.Qb_Q u' u'' rfl, Y.Q_u u' rfl]⟩

theorem gaussVar_mem_fieldRange_extensionEmbedding (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (j : Fin Z.m) : Z.b j ∈ Z.Qb.fieldRange := by
  let b' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b :=
    ⟨Z.b j, (le_sup_right : adjoin k (Set.range Z.b) ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b) (subset_adjoin k _ ⟨j, rfl⟩)⟩
  exact AlgHom.mem_fieldRange.2 ⟨b', Z.Qb_b j b' rfl⟩

theorem embedding_mem_chart_ring [CompleteSpace Ω] (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (f : K) (hf : (f : Ω) ∈ X.C₂.R) :
    Y.Q (inclusion le_sup_left f) ∈ Z.R₁.R ∧ (‖(f : Ω)‖ < 1 → ‖Y.Q (inclusion le_sup_left f)‖ < 1) := by
  have h3 : (f : Ω) ∈ X.C₃.R := (X.h₃ true).le.1.1 hf
  refine ⟨?_, fun hlt => ?_⟩
  · rw [← Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.OneUnitNormBounds.extensionEmbedding_liftBaseToDoubleAdjoin Z f]; exact (Z.above (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.OneUnitNormBounds.liftBaseToDoubleAdjoin Z f) h3).1
  · have h := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.IntegralAlmostInvariant.norm_embedding_sub_lt_one Y ⟨f, h3⟩ (inclusion le_sup_left f) rfl
    have h1 := IsUltrametricDist.norm_add_le_max (Y.Q (inclusion le_sup_left f) - (f : Ω)) (f : Ω)
    rw [sub_add_cancel] at h1
    exact h1.trans_lt (max_lt h hlt)

theorem isMonomial_embedding_and_norm_eq [CompleteSpace Ω] (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (f : K) (hf : X.C₂.IsMonomial (f : Ω)) :
    Z.R₁.IsMonomial (Y.Q (inclusion le_sup_left f)) ∧ ‖Y.Q (inclusion le_sup_left f)‖ = ‖(f : Ω)‖ := by
  refine ⟨?_, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.IntegralAlmostInvariant.norm_embedding_eq_of_isMonomial Y _ hf⟩
  obtain ⟨γ, hγ, e, he, he1, c, hfe⟩ := hf
  have heK : e ∈ K := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.mem_of_mem_chart_ring X.C₂ he
  have hxK : ∀ i, X.C₂.x i ∈ K := fun i => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.mem_of_mem_chart_ring X.C₂ (X.C₂.x_mem i).1
  let E : K := ⟨e, heK⟩
  let Xi : Fin X.C₂.r → K := fun i => ⟨X.C₂.x i, hxK i⟩
  have hcoe : ((algebraMap k K γ * E * ∏ i, Xi i ^ c i : K) : Ω) = algebraMap k Ω γ * e * ∏ i, X.C₂.x i ^ c i := by
    have h := map_mul K.val (algebraMap k K γ * E) (∏ i, Xi i ^ c i)
    rw [map_prod, map_mul] at h
    simp only [map_zpow₀] at h
    exact h
  have hF : f = algebraMap k K γ * E * ∏ i, Xi i ^ c i := Subtype.ext (hfe.trans hcoe.symm)
  rw [hF]
  simp only [map_mul, map_prod, map_zpow₀, AlgHom.commutes]
  refine Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.isMonomial_mul _ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.isMonomial_mul _ (Z.R₁.isMonomial_algebraMap hγ) ?_) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.isMonomial_prod _ _ _ fun i _ => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.isMonomial_zpow _ ?_ _)
  · have := (Z.above (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.OneUnitNormBounds.liftBaseToDoubleAdjoin Z E) ((X.h₃ true).le.1.1 he)).2.2 (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.isMonomial_of_norm_eq_one X.C₃ ((X.h₃ true).le.1.1 he) he1)
    rwa [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.OneUnitNormBounds.extensionEmbedding_liftBaseToDoubleAdjoin] at this
  · have := (Z.above (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.OneUnitNormBounds.liftBaseToDoubleAdjoin Z (Xi i)) ((X.h₃ true).le.1.1 (X.C₂.x_mem i).1)).2.2
      (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.isMonomial_of_isRefinedBy (X.h₃ true).le (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.isMonomial_boundaryCoord X.C₂ i))
    rwa [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction.OneUnitNormBounds.extensionEmbedding_liftBaseToDoubleAdjoin] at this

end OneUnitNormBounds
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.PushedValuationInduction
