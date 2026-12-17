import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.CenteredExtensionOfProductChart
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA}

theorem mem_productChartRing_of_mem_secondChart_sup_adjoin (X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA) {z : Ω} (hz : z ∈ X.C₂.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (range a)) : z ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a :=
  ⟨z, hz, 1, Subalgebra.one_mem _, by simp, by simp⟩

theorem apply_eq_extension_of_isPointOfHenselization (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) (hY : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PreservesCenterAndLowersCorank Y) (hg1 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) Y.Q.fieldRange.val (Fin.append a Y.c) 1)
    (hga : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K.val a 1) (Qa : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a →ₐ[k] Ω)
    (hQK : ∀ f : K, Qa (IntermediateField.inclusion le_sup_left f) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y f) (hQa_a : ∀ i, Qa ⟨a i, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_adjoinParams i⟩ = a i)
    (hQa : ∀ q : MvPolynomial (Fin N) K, Qa (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction.evalTupleHom le_sup_left Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_adjoinParams q) = eval₂ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y : K →+* Ω) a q)
    (S : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω) (hRS : ∀ z ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a, z ∈ S) (π' : S →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω) (hπ : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.IsPointOfHenselization Y S π') :
    ∀ z (hz : z ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a), π' ⟨z, hRS z hz⟩ = Qa ⟨z, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.productChartRing_le_adjoinParams X hz⟩ := by
  let E' : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω :=
    { carrier := {z | ∃ (h1 : z ∈ S) (h2 : z ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a), π' ⟨z, h1⟩ = Qa ⟨z, h2⟩}
      mul_mem' := by
        rintro x y ⟨h1, h2, e⟩ ⟨h1', h2', e'⟩
        refine ⟨S.mul_mem h1 h1', (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a).mul_mem h2 h2', ?_⟩
        show π' (⟨x, h1⟩ * ⟨y, h1'⟩) = Qa (⟨x, h2⟩ * ⟨y, h2'⟩)
        rw [map_mul, map_mul, e, e']
      add_mem' := by
        rintro x y ⟨h1, h2, e⟩ ⟨h1', h2', e'⟩
        refine ⟨S.add_mem h1 h1', (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a).add_mem h2 h2', ?_⟩
        show π' (⟨x, h1⟩ + ⟨y, h1'⟩) = Qa (⟨x, h2⟩ + ⟨y, h2'⟩)
        rw [map_add, map_add, e, e']
      algebraMap_mem' := fun c => by
        refine ⟨S.algebraMap_mem c, (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a).algebraMap_mem (c : k), ?_⟩
        show π' (algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) S c) = Qa (algebraMap k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a) (c : k))
        rw [AlgHom.commutes, AlgHom.commutes]; rfl }
  have hC2 : X.C₂.R ≤ E' := fun z hz => by
    have zK := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_of_mem_chart_ring X.C₂ hz
    have hzB : z ∈ X.C₂.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (range a) := (le_sup_left : X.C₂.R ≤ _) hz
    refine ⟨hRS z (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_productChartRing_of_mem_secondChart_sup_adjoin X hzB), Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.secondChart_sup_adjoin_le_adjoinParams X hzB, ?_⟩
    rw [hπ.2.1 (IntermediateField.inclusion le_sup_left ⟨z, zK⟩) _ hz rfl]
    have : (⟨z, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.secondChart_sup_adjoin_le_adjoinParams X hzB⟩ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a) = IntermediateField.inclusion le_sup_left ⟨z, zK⟩ := rfl
    rw [this, hQK]; rfl
  have hA : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (range a) ≤ E' := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    have hzB : a i ∈ X.C₂.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (range a) :=
      (le_sup_right : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (range a) ≤ _) (Algebra.subset_adjoin ⟨i, rfl⟩)
    refine ⟨hRS _ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_productChartRing_of_mem_secondChart_sup_adjoin X hzB), Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_adjoinParams i, ?_⟩
    rw [hπ.2.2 i _ rfl, hQa_a]
  have hB : X.C₂.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (range a) ≤ E' := sup_le hC2 hA
  intro z hz
  obtain ⟨g, hg, h, hh, h1, rfl⟩ := hz
  obtain ⟨hgS, hgA, eg⟩ := hB hg
  obtain ⟨hhS, hhA, eh⟩ := hB hh
  have hQh : Qa ⟨h, hhA⟩ ≠ 0 := by
    intro h0
    have := (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.norm_extension_le_one_of_mem_secondChart_sup_adjoin Y hY hg1 hga Qa hQa ⟨h, hhA⟩ hh).2.2 (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.norm_eq_one_of_normValuation_eq_one h1)
    rw [h0, norm_zero] at this; exact zero_ne_one this
  have hh0 : h ≠ 0 := by rintro rfl; simp at h1
  have e1 : (⟨g / h, hRS _ ⟨g, hg, h, hh, h1, rfl⟩⟩ : S) * ⟨h, hhS⟩ = ⟨g, hgS⟩ :=
    Subtype.ext (by simp [div_mul_cancel₀ _ hh0])
  have e2 : (⟨g / h, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.productChartRing_le_adjoinParams X ⟨g, hg, h, hh, h1, rfl⟩⟩ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a) = ⟨g, hgA⟩ / ⟨h, hhA⟩ := Subtype.ext (by simp)
  have e3 := congrArg π' e1
  rw [map_mul, eg, eh] at e3
  rw [e2, map_div₀, ← e3, mul_div_cancel_right₀ _ hQh]

theorem existsUniquePoint_of_isGaussTuple (hP1 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExistsProductChart k Ω) (hLH : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartPointsExtendToHenselization k Ω) (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) (hY : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PreservesCenterAndLowersCorank Y)
    (hg1 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) Y.Q.fieldRange.val (Fin.append a Y.c) 1) (hga : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K.val a 1) : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.ExistsUniquePoint Y := by
  intro S hS
  obtain ⟨C', hC'R, -⟩ := hP1 K X.C₂ N a hga
  have hRS : ∀ z ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a, z ∈ S := fun z hz => by
    rw [← SetLike.mem_coe, hS]; exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HenselizationSubalgebra.mem_localHenselization hz
  have hS' : (S : Set Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.localHenselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) C'.R := by rw [hS, hC'R]
  have hle : C'.R ≤ S := fun z hz => hRS z (by rw [← hC'R]; exact hz)
  obtain ⟨hex, -, -⟩ := hLH (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K a) C' S hle hS'
  obtain ⟨Qa, hQK, hQa_a, hQa⟩ := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.exists_extend_restrictToBase_adjoinParams Y hg1 hga
  have hC'Ra : C'.R ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a := hC'R.le
  let π₀ : C'.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω := ((Qa.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))).comp (Subalgebra.inclusion (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.productChartRing_le_adjoinParams X))).comp (Subalgebra.inclusion hC'Ra)
  have hpt0 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsCentredPoint C'.R ![] π₀ :=
    ⟨fun f => (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.isCentredPoint_extension_productChartRing Y hY hg1 hga Qa hQa).1 (Subalgebra.inclusion hC'Ra f), fun i => Fin.elim0 i⟩
  obtain ⟨π, ⟨hπpt, hπc⟩, huniq⟩ := hex π₀ hpt0
  have hval : ∀ (f' : S) (hf : (f' : Ω) ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a), π f' = Qa ⟨f', Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.productChartRing_le_adjoinParams X hf⟩ := by
    intro f' hf
    have hf' : (f' : Ω) ∈ C'.R := by rw [hC'R]; exact hf
    have h2 : π (Subalgebra.inclusion hle ⟨f', hf'⟩) = π₀ ⟨f', hf'⟩ := by rw [← AlgHom.comp_apply, hπc]
    rw [show Subalgebra.inclusion hle ⟨f', hf'⟩ = f' from Subtype.ext rfl] at h2
    rw [h2]; rfl
  have hC2Ra : ∀ z ∈ X.C₂.R, z ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a := fun z hz => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_productChartRing_of_mem_secondChart_sup_adjoin X ((le_sup_left : X.C₂.R ≤ _) hz)
  have hK : ∀ z (hz : z ∈ X.C₂.R) (f' : S) (e : (f' : Ω) = z),
      π f' = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y ⟨z, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_of_mem_chart_ring X.C₂ hz⟩ := by
    intro z hz f' e
    rw [hval f' (e ▸ hC2Ra z hz), ← hQK]
    congr 1; exact Subtype.ext e
  have hptq : Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.IsPointOfHenselization Y S π := by
    refine ⟨⟨hπpt.1, fun i f hf => ?_⟩, fun f f' hf hff' => ?_, fun i f' hf' => ?_⟩
    · have hxR := (X.C₂.x_mem i).1
      rw [hK _ hxR f hf, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.norm_restrictToBase_boundaryCoord Y hY i _ rfl]
    · rw [hK _ hf f' hff'.symm]
      show Y.Q _ = Y.Q f
      congr 1
    · have ha : (f' : Ω) ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a := by
        rw [hf']; exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_productChartRing_of_mem_secondChart_sup_adjoin X ((le_sup_right : Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (range a) ≤ _) (Algebra.subset_adjoin ⟨i, rfl⟩))
      rw [hval f' ha, ← hQa_a i]
      congr 1; exact Subtype.ext hf'
  refine ⟨⟨π, hptq⟩, fun π₁ π₂ h₁ h₂ => ?_⟩
  have hc : ∀ π', Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.IsPointOfHenselization Y S π' → π'.comp (Subalgebra.inclusion hle) = π₀ := fun π' h' => by
    ext f
    have hf : (f : Ω) ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ a := by rw [← hC'R]; exact f.2
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.apply_eq_extension_of_isPointOfHenselization Y hY hg1 hga Qa hQK hQa_a hQa S hRS π' h' f hf
  have p1 := huniq π₁ ⟨⟨h₁.1.1, fun i => Fin.elim0 i⟩, hc π₁ h₁⟩
  have p2 := huniq π₂ ⟨⟨h₂.1.1, fun i => Fin.elim0 i⟩, hc π₂ h₂⟩
  rw [p1, p2]

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies
