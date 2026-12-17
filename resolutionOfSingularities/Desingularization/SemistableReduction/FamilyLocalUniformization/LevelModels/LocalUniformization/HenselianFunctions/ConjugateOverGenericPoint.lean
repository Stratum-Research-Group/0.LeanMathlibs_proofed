import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.ChartTwoRingHom
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics
namespace GenericPush
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA} {Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X}

theorem chartTower_level_subset_of_le (X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA) {m l : ℕ} (h : l ≤ m) : X.Lev m ⊆ X.Lev l := by
  induction m, h using Nat.le_induction with
  | base => exact subset_rfl
  | succ n _ ih => exact (X.lev_anti n).trans ih

theorem distinguishedVar_mem_adjoinParams_fieldRange_embedding (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X) : Y.u ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams Y.Q.fieldRange (Fin.append a Y.c) := by
  have hu : Y.u ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u] :=
    (le_sup_right : _ ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) (IntermediateField.subset_adjoin k _ ⟨0, by simp⟩)
  exact (le_sup_left : Y.Q.fieldRange ≤ _) ⟨⟨Y.u, hu⟩, Y.Q_u _ rfl⟩

theorem param_mem_adjoinParams_range_embedding (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X) (i : Fin N) : a i ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams Y.Q.fieldRange (Fin.append a Y.c) :=
  (le_sup_right : _ ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams Y.Q.fieldRange (Fin.append a Y.c))
    (IntermediateField.subset_adjoin k _ ⟨Fin.castAdd _ i, by simp⟩)

theorem distinguishedLetterFamily_aut_param (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X) (i : Fin N) : Y.Θp.g (a i) = a i := by
  have := Y.Θp.map_param (Fin.castAdd _ i)
  simpa using this

theorem isConjugateOverGenericPoint_theta_of_isometry [CompleteSpace Ω] [IsAlgClosed Ω] (hB : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsLargeExtension k Ω) (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y)
    (hGaussAdjoin : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b).val a 1) (hGQ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) Z.Qb.fieldRange.val a 1)
    (g : Ω ≃ₐ[k] Ω) (hgi : ∀ y, ‖g y‖ = ‖y‖)
    (hgΘ : ∀ f ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams Y.Q.fieldRange (Fin.append a Y.c), g f = Y.Θp.g f) (hgb : ∀ i, g (Z.b i) = Z.b i)
    (Q : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.ChartPoint Z) (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖) (hja : ∀ i, j (a i) = a i)
    (ho : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.LiesOver Z ((AlgHom.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (j : Ω →ₐ[k] Ω)).comp (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a).val) Q) (c : Fin X.e → Ω) (hc : ∀ i, ‖c i‖₊ ≤ X.ρ)
    (ι : Ω ≃ₐ[k] Ω) (hι : ∀ z, ‖ι z‖ = ‖z‖) (hιF : ∀ z ∈ Z.Qb.fieldRange, ι z = j z)
    (hιa : ∀ i, ι (a i) = a i) (hιc : ∀ i, ι (Y.c i) = c i * Q.2 0) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.IsConjugateOverGenericPoint Z (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.theta Z true c Q) := by
  have hQ0 : j Y.u = Q.2 0 := by
    have := ho.2 0 ⟨Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z 0, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.variables_mem_productChartRing Z 0⟩ rfl
    rw [← this]; show j Y.u = j (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z 0); rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.variables_zero]
  have hu0 : j Y.u ≠ 0 := by
    intro h; have := congrArg j.symm h; simp only [AlgEquiv.symm_apply_apply, map_zero] at this
    have hn := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.nnnorm_distinguishedVar Y; rw [this, nnnorm_zero] at hn; exact Y.ru_pos.ne hn
  have hgu : g Y.u = Y.u := by rw [hgΘ _ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.distinguishedVar_mem_adjoinParams_fieldRange_embedding Y)]; exact Y.pushedFamily_apply_pushedVar.2
  have hga : ∀ i, g (a i) = a i := fun i => by rw [hgΘ _ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.param_mem_adjoinParams_range_embedding Y i)]; exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.distinguishedLetterFamily_aut_param Y i
  have hgv : ∀ i, g (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i := by
    intro i; rcases Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.variables_eq_distinguishedVar_or_gaussVar Z i with h | ⟨l, h⟩ <;> rw [h]
    · exact hgu
    · exact hgb l
  have hvF : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i ∈ Z.Qb.fieldRange := by
    intro i; rcases Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.variables_eq_distinguishedVar_or_gaussVar Z i with h | ⟨l, h⟩ <;> rw [h]
    · exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.distinguishedVar_mem_fieldRange_extensionEmbedding Z
    · exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.gaussVar_mem_fieldRange_extensionEmbedding Z l
  refine ⟨g.trans ι, fun z => by simp [hι, hgi], fun i => by simp [hga, hιa], ⟨⟨?_, ?_⟩, ?_⟩⟩
  · intro f f₀ f₁ hf hf₀ hf₁
    have hK : (f : Ω) ∈ K := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.mem_of_mem_chart_ring X.C₁ hf
    let b : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.chartSubring X.C₁ := ⟨⟨f, hK⟩, hf⟩
    have e₀ : f₀ = ⟨((b : K) : Ω), Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.firstChart_ring_le_productChartRing X b.2⟩ := Subtype.ext hf₀.symm
    show X.mΘ true c Q.1 f₀ = ι (g f₁)
    rw [e₀, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.letterMove_eq_secondExtension_of_liesOver hB Z hGaussAdjoin hGQ Q j hj ho c hc b]
    let f' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u] := ⟨f, (le_sup_left : K ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) hK⟩
    have hQb : (f₁ : Ω) = Y.Q f' := hf₁.trans (Z.Qb_Q f' f rfl)
    have hgQ : g (Y.Q f') = Y.Θp.g (Y.Q f') :=
      hgΘ _ ((le_sup_left : Y.Q.fieldRange ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams Y.Q.fieldRange (Fin.append a Y.c)) ⟨f', rfl⟩)
    have hΘ := (Y.Θp_eq (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoRingHom Y) (fun b' f'' hf'' => by
      rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoRingHom_apply]; congr 1; exact Subtype.ext hf''.symm) b f' rfl).1
    rw [hQb, hgQ, hΘ]
    have hιr := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.secondExtension_comp_isometry X true ((ι : Ω →ₐ[k] Ω) : Ω →+* Ω) hι _ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.isAdmissiblePoint_evalPoint_chartTwoRingHom Z _ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.norm_secondScale_mul_shiftVar_div_le_one Y)) b
    rw [AlgHom.coe_toRingHom] at hιr
    rw [show ι (X.T₂ true (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.evalPoint (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoRingHom Y) fun i => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoRingHom Y X.ν₂ * (Y.c i / Y.u)) b) =
      (ι : Ω →ₐ[k] Ω) (X.T₂ true (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.evalPoint (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoRingHom Y) fun i => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoRingHom Y X.ν₂ * (Y.c i / Y.u)) b) from rfl,
      ← hιr, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.comp_evalPoint]
    have hρ : ((ι : Ω →ₐ[k] Ω) : Ω →+* Ω).comp (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoRingHom Y) = ((j : Ω →ₐ[k] Ω) : Ω →+* Ω).comp (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoRingHom Y) :=
      RingHom.ext fun r => hιF _ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoRingHom_mem_fieldRange Z r)
    have hιu : ι Y.u = j Y.u := hιF _ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.MonomialElements.distinguishedVar_mem_fieldRange_extensionEmbedding Z)
    have ht : (((ι : Ω →ₐ[k] Ω) : Ω →+* Ω) ∘ fun i => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoRingHom Y X.ν₂ * (Y.c i / Y.u)) =
        fun i => (((j : Ω →ₐ[k] Ω) : Ω →+* Ω).comp (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoRingHom Y)) X.ν₂ * c i := by
      funext i
      have e1 : ι (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoRingHom Y X.ν₂) = j (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoRingHom Y X.ν₂) := hιF _ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTwoRingHom_mem_fieldRange Z _)
      simp only [Function.comp_apply, RingHom.coe_comp, AlgHom.coe_toRingHom, AlgEquiv.coe_toAlgHom,
        map_mul, map_div₀, e1, hιc, hιu, ← hQ0]
      field_simp
    rw [hρ, ht]
  · intro i f₀ f₁ hf₀ hf₁
    have hL : Q.1 ∈ X.Lev 1 :=
      Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chartTower_level_subset_of_le X (by omega) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.pointUnderLiesInLevelSix_of_isGaussTuple hB Z hGaussAdjoin hGQ _ Q.1 (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.isCentredPoint_of_isometry hB Y Z.R₁ j hj) ho.1)
    show X.mΘ true c Q.1 f₀ = ι (g f₁)
    rw [(X.map_apply_eq_of_eq_param Q.1 hL i f₀ hf₀).1 true c hc, ho.1.2 i f₀ f₁ hf₀ hf₁]
    show j (f₁ : Ω) = ι (g (f₁ : Ω))
    rw [hf₁, hga, hιa, hja]
  · intro i f hf
    show ι (g f) = Q.2 i
    rw [hf, hgv, hιF _ (hvF i), ← ho.2 i ⟨Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.variables_mem_productChartRing Z i⟩ rfl]
    rfl

end
end GenericPush
end BallDynamics
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
