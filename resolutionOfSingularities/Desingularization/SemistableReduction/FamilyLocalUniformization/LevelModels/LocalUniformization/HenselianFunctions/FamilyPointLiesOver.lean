import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.IsometricFamilyExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.EquivarianceProperty
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.AutomorphismActionOnPoints
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.EqualizerSubalgebra
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallNormStability
namespace FamilyConjugation
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA} {Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationData X}

theorem productChartRing_le_append_shiftVar (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ (Fin.append a Y.c) := by
  rintro f ⟨p, hp, q, hq, h1, e⟩
  have hsub : Z.R₁.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (Set.range a) ≤
      Z.R₁.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (Set.range (Fin.append a Y.c)) :=
    sup_le_sup_left (Algebra.adjoin_mono (by
      rintro _ ⟨i, rfl⟩; exact ⟨Fin.castAdd X.e i, Fin.append_left _ _ _⟩)) _
  exact ⟨p, hsub hp, q, hsub hq, h1, e⟩

theorem liesOver_compAut_familyPoint (Z : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LaterGaussExtension Y) (t : Fin n) (bb : Bool) {g : Ω ≃ₐ[k] Ω} (E : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.AutStableHenselization Z g)
    (h₁ : Ω ≃ₐ[k] Ω) (hh : ∀ f ∈ E.S, h₁ f ∈ E.S)
    (hQh : ∀ f' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u], h₁ (Y.Q f') = (if bb then (Y.FF₁ t).g else (Y.FF₁ t).g.symm) (Y.Q f'))
    (ha : ∀ i, h₁ (a i) = a i) (hv : ∀ i, h₁ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.allVars Z i)
    (S₂ : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω) (hS₂ : (S₂ : Set Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.localHenselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a)) (hRa2 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₁ a ≤ S₂)
    (ρ : S₂ →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (hρ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsCentredPoint S₂ X.C₂.x ρ)
    (hρQ : ∀ (f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) (f' : S₂), (f : Ω) ∈ X.C₂.R → (f : Ω) = f' → ρ f' = Y.Q f)
    (hρa : ∀ i (f' : S₂), (f' : Ω) = a i → ρ f' = a i) (hρv : ∀ f, ρ f ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.localHenselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a))
    (σ : E.S →ₐ[(Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))] Ω) (hσ : E.IsPoint σ) (hσ' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsCentredPoint (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a) Z.R₁.x (E.restrictPoint σ))
    (P : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.ChartPoint Z) (hP : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.LiesOver Z (E.restrictPoint σ) P) (hl : P.1 ∈ X.Lev 1) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.LiesOver Z (E.restrictPoint (E.compAut h₁ hh σ)) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.familyPoint Z bb t P) := by
  have hC12 : ∀ f ∈ X.C₁.R, f ∈ X.C₂.R := fun f hf => (X.h₂ true).le.1.1 hf
  have hC23 : ∀ f ∈ X.C₂.R, f ∈ X.C₃.R := fun f hf => (X.h₃ true).le.1.1 hf
  have hρS : ∀ f : S₂, ρ f ∈ E.S := fun f => by
    rw [← SetLike.mem_coe, E.hS]; exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.localHenselization_mono _ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.productChartRing_le_append_shiftVar Z) (hρv f)
  let τ : S₂ →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω := σ.comp (AlgHom.codRestrict ρ E.S hρS)
  have hτv : ∀ f, τ f = σ ⟨ρ f, hρS f⟩ := fun f => rfl
  let eu : ∀ f₀ : Ω, f₀ ∈ X.C₂.R → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u] := fun f₀ hf =>
    ⟨f₀, (le_sup_left : K ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.mem_of_mem_valuationChart_ring X.C₂ f₀ hf)⟩
  let eb : ∀ f₀ : Ω, f₀ ∈ X.C₂.R → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b := fun f₀ hf =>
    ⟨f₀, (le_sup_left : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u] ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) Z.b) (eu f₀ hf).2⟩
  have hQb : ∀ f₀ (hf : f₀ ∈ X.C₂.R), Z.Qb (eb f₀ hf) = Y.Q (eu f₀ hf) := fun f₀ hf => Z.Qb_Q _ _ rfl
  have hR1 : ∀ f₀ (hf : f₀ ∈ X.C₂.R), Y.Q (eu f₀ hf) ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a := fun f₀ hf => by
    rw [← hQb f₀ hf]; exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.le_centerSubalgebra _ _ ((le_sup_left : Z.R₁.R ≤ _) (Z.above (eb f₀ hf) (hC23 _ hf)).1)
  have hτQ : ∀ (f : S₂) (hf : (f : Ω) ∈ X.C₂.R), τ f = E.restrictPoint σ ⟨_, hR1 _ hf⟩ := fun f hf => by
    rw [hτv, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.AutStableHenselization.restrictPoint_apply]; exact congrArg σ (Subtype.ext (hρQ (eu _ hf) f hf rfl))
  have hinv : ∀ e ∈ Z.R₁.R, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω e = 1 → e⁻¹ ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a := fun e he we =>
    ⟨1, one_mem _, e, le_sup_left (a := Z.R₁.R) he, we, by rw [one_div]⟩
  have hτ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsCentredPoint S₂ X.C₂.x τ := by
    refine ⟨fun f => ⟨(hσ.1 _).1, fun hf => (hσ.1 _).2 ((hρ.1 f).2 hf)⟩, fun i f hf => ?_⟩
    have hfx : (f : Ω) ∈ X.C₂.R := hf ▸ (X.C₂.x_mem i).1
    rw [hτQ f hfx]
    have hmono : Z.R₁.IsMonomial (Y.Q (eu _ hfx)) := by
      rw [← hQb (f : Ω) hfx]; exact (Z.above _ (hC23 _ hfx)).2.2 (by show X.C₃.IsMonomial (f : Ω); rw [hf]; exact (X.h₃ true).le.2 i)
    rw [Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.PointsUnderAutomorphisms.norm_apply_eq_of_isMonomial Z.R₁ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing Z.R₁ a) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.chart_ring_le_productChartRing Z) hinv (E.restrictPoint σ) hσ' ⟨_, hR1 _ hfx⟩ hmono]
    have := hρ.2 i f hf
    rw [hρQ (eu _ hfx) f hfx rfl] at this
    exact this
  have hQeq : P.1 = τ.comp (Subalgebra.inclusion hRa2) := by
    refine Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.productChartRing_algHom_ext X.C₁ a _ _ (fun f hf => ?_) (fun i f hf => ?_)
    · have hf2 := hC12 _ hf
      rw [hP.1.1 (eb _ hf2) f ⟨_, hR1 _ hf2⟩ hf rfl (hQb _ hf2).symm]
      show _ = τ (Subalgebra.inclusion hRa2 f)
      rw [hτQ _ hf2]
      rfl
    · rw [hP.1.2 i f ⟨a i, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.GenericPush.param_mem_productChartRing Z.R₁ i⟩ hf rfl]
      show _ = σ ⟨ρ (Subalgebra.inclusion hRa2 f), hρS _⟩
      rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.AutStableHenselization.restrictPoint_apply]
      exact congrArg σ (Subtype.ext (hρa i _ (by rw [Subalgebra.coe_inclusion]; exact hf)).symm)
  refine ⟨⟨fun f f₀ f₁ hf hf₀ hf₁ => ?_, fun i f₀ f₁ hf₀ hf₁ => ?_⟩, fun i f hf => ?_⟩
  · have hf' : (f₀ : Ω) ∈ X.C₁.R := hf₀ ▸ hf
    have hm : (if bb then (FF t).g else (FF t).g.symm) f₀ ∈ S₂ := by
      rw [← SetLike.mem_coe, hS₂]
      cases bb
      · exact (X.g_mem t f₀ hf').2
      · exact (X.g_mem t f₀ hf').1
    have e3 := X.mφ_eq S₂ hRa2 hS₂ τ hτ bb t f₀ ⟨_, hm⟩ rfl
    rw [← hQeq] at e3
    let fu : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u] := ⟨f₀, (le_sup_left : K ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K ![Y.u]) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.mem_of_mem_valuationChart_ring X.C₁ f₀ hf')⟩
    have hind := Y.ind S₂ hS₂ ρ hρ hρQ hρa t fu hf' ⟨_, hm⟩
    have e4 : (f₁ : Ω) = Y.Q fu := by rw [hf₁]; exact Z.Qb_Q fu f hf₀.symm
    show X.mφ bb t P.1 f₀ = E.restrictPoint (E.compAut h₁ hh σ) f₁
    rw [e3, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.AutStableHenselization.restrictPoint_apply, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.AutStableHenselization.compAut_apply, hτv]
    congr 1; apply Subtype.ext
    show ρ ⟨_, hm⟩ = h₁ (f₁ : Ω)
    rw [e4, hQh]
    cases bb
    · exact (hind.2 rfl).symm
    · exact (hind.1 rfl).symm
  · show X.mφ bb t P.1 f₀ = E.restrictPoint (E.compAut h₁ hh σ) f₁
    rw [(X.map_apply_eq_of_eq_param _ hl i f₀ hf₀).2.1 bb t, hP.1.2 i f₀ f₁ hf₀ hf₁, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.AutStableHenselization.restrictPoint_apply, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.AutStableHenselization.restrictPoint_apply,
      Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.AutStableHenselization.compAut_apply]
    congr 1; apply Subtype.ext
    show (f₁ : Ω) = h₁ (f₁ : Ω)
    rw [hf₁, ha]
  · show E.restrictPoint (E.compAut h₁ hh σ) f = P.2 i
    rw [← hP.2 i f hf, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.AutStableHenselization.restrictPoint_apply, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.AutStableHenselization.restrictPoint_apply, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.BallDynamics.CompatibleIsometry.AutStableHenselization.compAut_apply]
    congr 1; apply Subtype.ext
    show h₁ (f : Ω) = f
    rw [hf, hv]

end
end FamilyConjugation
end BallNormStability
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases
