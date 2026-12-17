import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.QOnChartRing
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.AdjoinParamsFieldRange
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.NormLtOneIdeal
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallNormStability
namespace FamilyConjugation
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

namespace SecondChartPoint

theorem exists_secondChart_point_extending_q [CompleteSpace Ω] (Z : LaterGaussExtension Y) (hGK : IsGaussTuple (normValuation Ω) K.val a 1) :
    ∃ ρ₀ : productChartRing X.C₂ a →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω, (∀ f : X.C₂.R, ρ₀ (Subalgebra.inclusion (MonomialElements.chart_ring_le_productChartRing X.C₂ a) f) = qOnChartRing Y f) ∧
      (∀ i (f : productChartRing X.C₂ a), (f : Ω) = a i → ρ₀ f = a i) ∧ IsCentredPoint (productChartRing X.C₂ a) X.C₂.x ρ₀ ∧
      ∀ f, ρ₀ f ∈ productChartRing Z.R₁ a := by
  obtain ⟨ρ₀, h1, h2, h3⟩ := ProductChartExtension.exists_productChartRing_hom_extend_near X.C₂ hGK (qOnChartRing Y) (norm_qOnChartRing_sub_lt_one Y) a (fun i => by simp)
  refine ⟨ρ₀, h1, h2, ⟨fun f => ⟨?_, fun hf => ?_⟩, fun i f hf => ?_⟩, fun f => ?_⟩
  · have e : ρ₀ f = (ρ₀ f - f) + f := by ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h3 f).le (ProductChartExtension.norm_le_one_of_mem_productChartRing X.C₂ hGK f f.2))
  · have e : ρ₀ f = (ρ₀ f - f) + f := by ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (h3 f) hf)
  · have hx : X.C₂.x i ∈ X.C₂.R := (X.C₂.x_mem i).1
    have e : f = Subalgebra.inclusion (MonomialElements.chart_ring_le_productChartRing X.C₂ a) ⟨X.C₂.x i, hx⟩ := Subtype.ext hf
    rw [e, h1]
    exact norm_qOnChartRing_boundaryCoord Y i _ rfl
  · set B' : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω := Z.R₁.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a) with hB'
    have hB : ∀ g (hg : g ∈ X.C₂.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a)), ρ₀ ⟨g, MonomialElements.le_centerSubalgebra _ hg⟩ ∈ B' := by
      intro g hg
      have hle : X.C₂.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a) ≤ (B'.comap ρ₀).map (productChartRing X.C₂ a).val := by
        refine sup_le (fun c hc => ?_) (Algebra.adjoin_le ?_)
        · refine ⟨Subalgebra.inclusion (MonomialElements.chart_ring_le_productChartRing X.C₂ a) ⟨c, hc⟩, ?_, rfl⟩
          show ρ₀ _ ∈ B'
          rw [h1, qOnChartRing_apply]
          have hcb : c ∈ adjoinParams (adjoinParams K ![Y.u]) Z.b := (le_sup_left : adjoinParams K ![Y.u] ≤ _) (mem_adjoinParams_distinguishedVar_of_mem_secondChart Y hc)
          rw [← Z.Qb_Q ⟨c, mem_adjoinParams_distinguishedVar_of_mem_secondChart Y hc⟩ ⟨c, hcb⟩ rfl]
          exact (le_sup_left : Z.R₁.R ≤ B') (Z.above ⟨c, hcb⟩ (mem_thirdChart_ring_of_mem_secondChart_ring hc)).1
        · rintro _ ⟨i, rfl⟩
          have haB : a i ∈ productChartRing X.C₂ a := MonomialElements.le_centerSubalgebra _
            ((le_sup_right : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a) ≤ _) (Algebra.subset_adjoin ⟨i, rfl⟩))
          refine ⟨⟨a i, haB⟩, ?_, rfl⟩
          show ρ₀ _ ∈ B'
          rw [h2 i _ rfl]
          exact (le_sup_right : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a) ≤ B') (Algebra.subset_adjoin ⟨i, rfl⟩)
      obtain ⟨x, hx, hxg⟩ := hle hg
      have : (⟨g, MonomialElements.le_centerSubalgebra _ hg⟩ : productChartRing X.C₂ a) = x := Subtype.ext hxg.symm
      rw [this]; exact hx
    have hf2 : (f : Ω) ∈ localizationAtCenter (normValuation Ω) (X.C₂.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a)) := f.2
    obtain ⟨g, hg, h, hh, hh1, hf⟩ := hf2
    let gR : productChartRing X.C₂ a := ⟨g, MonomialElements.le_centerSubalgebra _ hg⟩
    let hR : productChartRing X.C₂ a := ⟨h, MonomialElements.le_centerSubalgebra _ hh⟩
    have h0 : h ≠ 0 := by intro e; rw [e, map_zero] at hh1; exact zero_ne_one hh1
    have hfe : f * hR = gR := Subtype.ext (by
      show (f : Ω) * h = g
      rw [hf, div_mul_cancel₀ _ h0])
    have hhn : ‖h‖ = 1 := by
      have h1' : ‖h‖₊ = 1 := hh1
      rw [← coe_nnnorm, h1', NNReal.coe_one]
    have hn : ‖ρ₀ hR‖ = 1 := by
      rw [← hhn]; exact ExtensionTransfer.norm_eq_of_norm_sub_lt (by rw [hhn]; exact h3 hR)
    have hnn : normValuation Ω (ρ₀ hR) = 1 := by
      show ‖ρ₀ hR‖₊ = 1
      exact NNReal.eq (by rw [coe_nnnorm, hn, NNReal.coe_one])
    have hρ0 : ρ₀ hR ≠ 0 := by intro e; rw [e, norm_zero] at hn; exact zero_ne_one hn
    have e : ρ₀ f = ρ₀ gR / ρ₀ hR := by rw [eq_div_iff hρ0, ← map_mul, hfe]
    show ρ₀ f ∈ localizationAtCenter (normValuation Ω) B'
    exact ⟨ρ₀ gR, hB g hg, ρ₀ hR, hB h hh, hnn, e⟩

end SecondChartPoint

theorem existsHenselizationPointExtendingQ (hP1 : ExistsProductChart k Ω) (hPointsExtend : ChartPointsExtendToHenselization k Ω) (hHF : HenselianFunctionValuesMemHenselization k Ω) : ExistsHenselizationPointExtendingQ (X := X) (Y := Y) := by
  intro Z D J R₀ A₀ hH S₂ hS₂
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hCS, -, -, hGa, -⟩ := id hH
  have : CompleteSpace Ω := hCS
  have hGK : IsGaussTuple (normValuation Ω) K.val a 1 := isGaussTuple_mono (le_sup_left.trans le_sup_left) hGa
  obtain ⟨ρ₀, h1, h2, hpt, hval⟩ := SecondChartPoint.exists_secondChart_point_extending_q Z hGK
  obtain ⟨C', hC', -⟩ := hP1 K X.C₂ N a hGK
  have hle : C'.R ≤ S₂ := fun f hf => by
    rw [← SetLike.mem_coe, hS₂]; rw [hC'] at hf; exact mem_localHenselization_of_mem _ _ f hf
  have hS₂' : (S₂ : Set Ω) = localHenselization (normValuation Ω) C'.R := by rw [hC', hS₂]
  let π : C'.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω := ρ₀.comp (Subalgebra.inclusion hC'.le)
  have hπ : IsCentredPoint C'.R ![] π := ⟨fun f => hpt.1 (Subalgebra.inclusion hC'.le f), fun i => Fin.elim0 i⟩
  obtain ⟨hex, -, hrep⟩ := hPointsExtend (adjoinParams K a) C' S₂ hle hS₂'
  obtain ⟨ρ, ⟨hρpt, hρe⟩, -⟩ := hex π hπ
  have key : ∀ (f : S₂) (hf : (f : Ω) ∈ productChartRing X.C₂ a), ρ f = ρ₀ ⟨f, hf⟩ := by
    intro f hf
    have hf' : (f : Ω) ∈ C'.R := by rw [hC']; exact hf
    have e : ρ (Subalgebra.inclusion hle ⟨f, hf'⟩) = ρ₀ (Subalgebra.inclusion hC'.le ⟨f, hf'⟩) := by
      rw [← AlgHom.comp_apply, hρe]; rfl
    have e1 : Subalgebra.inclusion hle ⟨f, hf'⟩ = f := Subtype.ext rfl
    have e2 : Subalgebra.inclusion hC'.le ⟨f, hf'⟩ = ⟨f, hf⟩ := Subtype.ext rfl
    rw [e1, e2] at e; exact e
  have hRa : ∀ c ∈ X.C₂.R, c ∈ productChartRing X.C₂ a := fun c hc => MonomialElements.chart_ring_le_productChartRing X.C₂ a hc
  refine ⟨ρ, ⟨fun f => hρpt.1 f, fun i f hf => ?_⟩, fun f f' hf hff' => ?_, fun i f' hf' => ?_, fun f => ?_⟩
  · have hm : (f : Ω) ∈ productChartRing X.C₂ a := by rw [hf]; exact hRa _ (X.C₂.x_mem i).1
    rw [key f hm]; exact hpt.2 i _ hf
  · have hm : (f' : Ω) ∈ productChartRing X.C₂ a := by rw [← hff']; exact hRa _ hf
    rw [key f' hm]
    have e : (⟨f', hm⟩ : productChartRing X.C₂ a) = Subalgebra.inclusion (MonomialElements.chart_ring_le_productChartRing X.C₂ a) ⟨f, hf⟩ :=
      Subtype.ext hff'.symm
    rw [e, h1, SecondChartPoint.qOnChartRing_apply]
  · have hm : (f' : Ω) ∈ productChartRing X.C₂ a := by
      rw [hf']
      exact MonomialElements.le_centerSubalgebra _ ((le_sup_right : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (Set.range a) ≤ _) (Algebra.subset_adjoin ⟨i, rfl⟩))
    rw [key f' hm]; exact h2 i _ hf'
  · obtain ⟨F, z₀, -, hF, hFv⟩ := hrep f
    rw [← hFv ρ hρpt, hρe]
    obtain ⟨C'', hC'', -⟩ := hP1 Z.Qb.fieldRange Z.R₁ N a (MonomialElements.isGaussTuple_extensionEmbedding_fieldRange Z)
    have hvals : ∀ z : C'.R, (π : C'.R →+* Ω) z ∈ localHenselization (normValuation Ω) C''.R := fun z => by
      rw [hC'']; exact mem_localHenselization_of_mem _ _ _ (hval _)
    have hI : ∀ z ∈ Ideal.span {f : C'.R | ‖(f : Ω)‖ < 1}, ‖(π : C'.R →+* Ω) z‖ < 1 :=
      fun z hz => (LocalHenselianPoints.isAdmissiblePoint_of_norm_le_one (π : C'.R →+* Ω) (fun f => (hpt.1 (Subalgebra.inclusion hC'.le f)).1)
        (fun f hf => (hpt.1 (Subalgebra.inclusion hC'.le f)).2 hf)).2 z hz
    have := (hHF (adjoinParams Z.Qb.fieldRange a) C'' C'.R _ F z₀ (π : C'.R →+* Ω) hF hvals hI).1
    rwa [hC''] at this

end FamilyConjugation
end BallNormStability
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
