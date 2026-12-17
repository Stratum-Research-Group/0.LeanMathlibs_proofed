import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ProductChartRingExtensionality
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.BallDomainDynamics
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ToricHenselizationProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselianFunctionIdentity
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.CoefficientSubstitution
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HenselizationSubalgebra
namespace BallDynamics
namespace BallPointCompatibility
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

theorem distinguishedVar_mem_adjoinParams : Y.u ∈ adjoinParams K ![Y.u] :=
  (le_sup_right : adjoin k (Set.range ![Y.u]) ≤ _) (IntermediateField.subset_adjoin k _ ⟨0, rfl⟩)

theorem variables_mem_adjoinParams (Z : LaterGaussExtension Y) (i : Fin (Z.m + 1)) : allVars Z i ∈ adjoinParams (adjoinParams K ![Y.u]) Z.b := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact (le_sup_left : adjoinParams K ![Y.u] ≤ _) distinguishedVar_mem_adjoinParams
  · exact (le_sup_right : adjoin k (Set.range Z.b) ≤ _) (IntermediateField.subset_adjoin k _ ⟨j, rfl⟩)

theorem extensionEmbedding_variables (Z : LaterGaussExtension Y) (i : Fin (Z.m + 1)) (f : adjoinParams (adjoinParams K ![Y.u]) Z.b) (hf : (f : Ω) = allVars Z i) :
    Z.Qb f = allVars Z i := by
  revert f
  refine Fin.cases ?_ (fun j => ?_) i
  · intro f hf
    rw [Z.Qb_Q ⟨Y.u, distinguishedVar_mem_adjoinParams⟩ f hf.symm, Y.Q_u _ rfl]; rfl
  · intro f hf
    exact Z.Qb_b j f hf

theorem eq_val_of_liesOver (Z : LaterGaussExtension Y) (π : productChartRing Z.R₁ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (P : ChartPoint Z) (h : LiesOver Z π P)
    (h' : LiesOver Z (productChartRing Z.R₁ a).val P) : π = (productChartRing Z.R₁ a).val := by
  let E : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω := (AlgHom.equalizer π (productChartRing Z.R₁ a).val).map (productChartRing Z.R₁ a).val
  have hE : ∀ g (hg : g ∈ productChartRing Z.R₁ a), g ∈ E → π ⟨g, hg⟩ = g := by
    rintro g hg ⟨y, hy, rfl⟩; exact hy
  have hden : ∀ z : adjoinParams (adjoinParams K ![Y.u]) Z.b,
      (z : Ω) ∈ Z.A₁ ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (insert Y.u (Set.range Z.b)) → Z.Qb z ∈ Z.R₁.R :=
    fun z hz => Z.den.1 ⟨z, hz, rfl⟩
  let G : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω := (E.comap (Z.Qb.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)))).map ((adjoinParams (adjoinParams K ![Y.u]) Z.b).val.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)))
  have hAG : Z.A₁ ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (insert Y.u (Set.range Z.b)) ≤ G := by
    refine sup_le (fun y hy => ?_) (Algebra.adjoin_le fun y hy => ?_)
    · have hyK : y ∈ K := (Z.hA₁.1.2.2 y).2 ⟨y, hy, 1, one_mem _, by simp⟩
      have hyC : y ∈ X.C₁.R := by
        have : y ∈ localizationAtCenter (normValuation Ω) Z.A₁ := le_centerSubalgebra Z.A₁ hy
        rw [← Z.hA₁.2] at this; exact this
      let z : adjoinParams (adjoinParams K ![Y.u]) Z.b := ⟨y, mem_adjoinParams_of_mem_base Z hyK⟩
      have hzR : Z.Qb z ∈ productChartRing Z.R₁ a := chart_ring_le_productChartRing Z (hden z ((le_sup_left : Z.A₁ ≤ _) hy))
      refine ⟨z, ?_, rfl⟩
      show Z.Qb z ∈ E
      refine ⟨⟨Z.Qb z, hzR⟩, ?_, rfl⟩
      have e1 := h.1.1 z ⟨y, firstChart_ring_le_productChartRing X hyC⟩ ⟨Z.Qb z, hzR⟩ hyC rfl rfl
      have e2 := h'.1.1 z ⟨y, firstChart_ring_le_productChartRing X hyC⟩ ⟨Z.Qb z, hzR⟩ hyC rfl rfl
      exact e1.symm.trans e2
    · obtain ⟨i, rfl⟩ := exists_variables_eq_of_mem Z hy
      let z : adjoinParams (adjoinParams K ![Y.u]) Z.b := ⟨allVars Z i, variables_mem_adjoinParams Z i⟩
      have hq : Z.Qb z = allVars Z i := extensionEmbedding_variables Z i z rfl
      refine ⟨z, ?_, rfl⟩
      show Z.Qb z ∈ E
      rw [hq]
      refine ⟨⟨allVars Z i, chart_ring_le_productChartRing Z (variables_mem_chart Z i)⟩, ?_, rfl⟩
      exact (h.2 i _ rfl).trans (h'.2 i _ rfl).symm
  have hA : ∀ z : adjoinParams (adjoinParams K ![Y.u]) Z.b,
      (z : Ω) ∈ Z.A₁ ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (insert Y.u (Set.range Z.b)) → Z.Qb z ∈ E := by
    intro z hz
    obtain ⟨z', hz', he⟩ := hAG hz
    have : z' = z := Subtype.ext he
    rw [← this]; exact hz'
  have hR : ∀ f (hf : f ∈ Z.R₁.R), π ⟨f, chart_ring_le_productChartRing Z hf⟩ = f := by
    intro f hf
    obtain ⟨b, ⟨zb, hzb, rfl⟩, hbM, ⟨zfb, hzfb, hfb0⟩⟩ := Z.den.2 f hf
    have hfb : Z.Qb zfb = f * Z.Qb zb := hfb0
    have hbM' : Z.R₁.IsMonomial (Z.Qb zb) := hbM
    have hbT : Z.Qb zb ∈ productChartRing Z.R₁ a := chart_ring_le_productChartRing Z (hden zb hzb)
    have hfbT : f * Z.Qb zb ∈ productChartRing Z.R₁ a := by rw [← hfb]; exact chart_ring_le_productChartRing Z (hden zfb hzfb)
    have eb := hE _ hbT (hA zb hzb)
    have efb := hE _ hfbT (by rw [← hfb]; exact hA zfb hzfb)
    have m : (⟨f, chart_ring_le_productChartRing Z hf⟩ : productChartRing Z.R₁ a) * ⟨Z.Qb zb, hbT⟩ = ⟨f * Z.Qb zb, hfbT⟩ := rfl
    have := congrArg π m
    rw [map_mul, eb, efb] at this
    exact mul_right_cancel₀ (ne_zero_of_isMonomial Z.R₁ hbM') this
  refine centerSubalgebra_sup_adjoin_algHom_ext π (productChartRing Z.R₁ a).val (fun f hf => (hR f hf).trans rfl) (fun f hf => ?_)
  obtain ⟨i, rfl⟩ := hf
  have hai : a i ∈ productChartRing X.C₁ a := le_centerSubalgebra _ ((le_sup_right : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a) ≤ _)
    (Algebra.subset_adjoin ⟨i, rfl⟩))
  exact (h.1.2 i ⟨a i, hai⟩ _ rfl rfl).symm.trans (h'.1.2 i ⟨a i, hai⟩ _ rfl rfl)

end
end BallPointCompatibility
end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
