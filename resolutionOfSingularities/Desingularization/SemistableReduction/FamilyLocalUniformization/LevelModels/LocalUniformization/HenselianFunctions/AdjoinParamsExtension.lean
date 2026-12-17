import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.UniquePointOfGaussTuple
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ParameterFamily K a}
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA} {M : ℕ}

theorem apply_mem_adjoinParams (b : Fin M → Ω) (i : Fin M) : b i ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K b :=
  (le_sup_right : adjoin k (range b) ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K b) (subset_adjoin k _ ⟨i, rfl⟩)

theorem exists_adjoinParams_algHom_extending_restrictToBase (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) {b b' : Fin M → Ω} (hgb : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K.val b 1)
    (hgb' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y) b' 1) :
    ∃ Qb : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K b →ₐ[k] Ω, (∀ f : K, Qb (IntermediateField.inclusion le_sup_left f) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y f) ∧
      (∀ i, Qb ⟨b i, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.apply_mem_adjoinParams b i⟩ = b' i) ∧
      ∀ q : MvPolynomial (Fin M) K, Qb (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction.evalTupleHom le_sup_left (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.apply_mem_adjoinParams b) q) = eval₂ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y : K →+* Ω) b' q :=
  Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.exists_algHom_extend_of_isGaussTuple le_sup_left (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.apply_mem_adjoinParams b) le_rfl (fun _ => zero_lt_one) hgb hgb'

theorem norm_adjoinParams_extension_le_one (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) (hY : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PreservesCenterAndLowersCorank Y) {b b' : Fin M → Ω} (hgb : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K.val b 1)
    (hgb' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y) b' 1) (Qb : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K b →ₐ[k] Ω)
    (hQb : ∀ q : MvPolynomial (Fin M) K, Qb (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction.evalTupleHom le_sup_left (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.apply_mem_adjoinParams b) q) = eval₂ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y : K →+* Ω) b' q)
    (g : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K b) (hg : (g : Ω) ∈ X.C₂.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (range b)) :
    ‖Qb g‖ ≤ 1 ∧ (‖(g : Ω)‖ < 1 → ‖Qb g‖ < 1) ∧ (‖(g : Ω)‖ = 1 → ‖Qb g‖ = 1) := by
  obtain ⟨q, hq, hgq⟩ := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.exists_mvPolynomial_eq_of_mem_sup_adjoin X.C₂ b hg
  have hg' : g = Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction.evalTupleHom le_sup_left (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.apply_mem_adjoinParams b) q := Subtype.ext (by rw [Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction.coe_evalTupleHom, hgq])
  have hb1 : ∀ i, ‖b' i‖ ≤ 1 := fun i => ((Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction.norm_le_norm_eval₂_of_isGaussTuple hgb').1 i).le
  have hb1K : ∀ i, ‖b i‖ ≤ 1 := fun i => ((Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction.norm_le_norm_eval₂_of_isGaussTuple hgb).1 i).le
  have hc := fun d => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.norm_restrictToBase_le_and_sub_lt Y hY (q.coeff d) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.secondChart_ring_le_thirdChart_ring X (hq d))
  have hGK := (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction.norm_le_norm_eval₂_of_isGaussTuple hgb).2 q
  have hGQ := (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction.norm_le_norm_eval₂_of_isGaussTuple hgb').2 q
  have hmon : ∀ d : Fin M →₀ ℕ, ‖∏ i, b i ^ d i‖ = 1 := fun d => by
    rw [norm_prod]; exact Finset.prod_eq_one fun i _ => by rw [norm_pow, (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction.norm_le_norm_eval₂_of_isGaussTuple hgb).1 i]; simp
  have hmon' : ∀ d : Fin M →₀ ℕ, ‖∏ i, b' i ^ d i‖ = 1 := fun d => by
    rw [norm_prod]; exact Finset.prod_eq_one fun i _ => by rw [norm_pow, (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction.norm_le_norm_eval₂_of_isGaussTuple hgb').1 i]; simp
  rw [hg', hQb]
  have hgv : ((Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction.evalTupleHom le_sup_left (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.apply_mem_adjoinParams b) q : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K b) : Ω) = eval₂ (K.val : K →+* Ω) b q := by
    rw [Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction.coe_evalTupleHom]
  rw [hgv]
  refine ⟨Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.norm_eval₂_le_one _ hb1 q fun d => (hc d).1, fun hlt => ?_, fun h1 => ?_⟩
  · refine Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.norm_eval₂_lt_one _ hb1 q fun d => (hc d).2.1 ?_
    have := hGK d; rw [hmon, mul_one] at this; exact lt_of_le_of_lt this hlt
  · refine le_antisymm (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.norm_eval₂_le_one _ hb1 q fun d => (hc d).1) ?_
    by_contra hcon
    push Not at hcon
    have : ∃ d, ‖((q.coeff d : K) : Ω)‖ = 1 := by
      by_contra hno
      push Not at hno
      have hlt : ∀ d, ‖K.val (q.coeff d)‖ < 1 := fun d => by
        have h2 := hGK d; rw [hmon, mul_one] at h2
        exact lt_of_le_of_ne (h2.trans h1.le) (hno d)
      have := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.norm_eval₂_lt_one K.val hb1K q hlt
      rw [h1] at this; exact lt_irrefl _ this
    obtain ⟨d, hd⟩ := this
    have hQd : ‖Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y (q.coeff d)‖ = 1 := by
      rw [← hd]; exact Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple.norm_eq_of_norm_sub_lt (by rw [hd]; exact (hc d).2.2)
    have := hGQ d
    rw [hmon', mul_one, hQd] at this
    exact absurd this (not_le.2 hcon)

theorem sup_adjoin_le_adjoinParams (X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA) (b : Fin M → Ω) :
    X.C₂.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (range b) ≤ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K b).toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) :=
  sup_le (fun f hf => (le_sup_left : K ≤ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K b) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_of_mem_chart_ring X.C₂ hf))
    (Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.apply_mem_adjoinParams b i))

theorem productChartRing_le_adjoinParams (X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA) (b : Fin M → Ω) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ b ≤ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K b).toSubalgebra.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) := by
  rintro _ ⟨g, hg, h, hh, -, rfl⟩
  exact (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K b).div_mem (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.sup_adjoin_le_adjoinParams X b hg) (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.sup_adjoin_le_adjoinParams X b hh)

theorem isCentredPoint_adjoinParams_extension (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) (hY : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PreservesCenterAndLowersCorank Y) {b b' : Fin M → Ω} (hgb : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K.val b 1)
    (hgb' : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsGaussTuple (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y) b' 1) (Qb : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K b →ₐ[k] Ω)
    (hQb : ∀ q : MvPolynomial (Fin M) K, Qb (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction.evalTupleHom le_sup_left (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.apply_mem_adjoinParams b) q) = eval₂ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y : K →+* Ω) b' q) :
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsCentredPoint (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ b) ![] ((Qb.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))).comp (Subalgebra.inclusion (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.productChartRing_le_adjoinParams X b))) := by
  refine ⟨fun f => ?_, fun i => Fin.elim0 i⟩
  obtain ⟨g, hg, h, hh, h1, hf⟩ := f.2
  have hgA := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.sup_adjoin_le_adjoinParams X b hg
  have hhA := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.sup_adjoin_le_adjoinParams X b hh
  have e : (Subalgebra.inclusion (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.productChartRing_le_adjoinParams X b) f : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K b) = (⟨g, hgA⟩ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K b) / (⟨h, hhA⟩ : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.adjoinParams K b) :=
    Subtype.ext (by simp only [Subalgebra.coe_inclusion]; rw [hf]; rfl)
  have Ng := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.norm_adjoinParams_extension_le_one Y hY hgb hgb' Qb hQb ⟨g, hgA⟩ hg
  have Nh := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.norm_adjoinParams_extension_le_one Y hY hgb hgb' Qb hQb ⟨h, hhA⟩ hh
  have hh1 : ‖h‖ = 1 := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.norm_eq_one_of_normValuation_eq_one h1
  have hQh : ‖Qb ⟨h, hhA⟩‖ = 1 := Nh.2.2 hh1
  have e' : ((Qb.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))).comp (Subalgebra.inclusion (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.productChartRing_le_adjoinParams X b))) f = Qb ⟨g, hgA⟩ / Qb ⟨h, hhA⟩ := by
    show Qb (Subalgebra.inclusion (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.productChartRing_le_adjoinParams X b) f) = _
    rw [e, map_div₀]
  rw [e', norm_div, hQh, div_one]
  refine ⟨Ng.1, fun hlt => Ng.2.1 ?_⟩
  have : ‖(f : Ω)‖ = ‖g‖ := by rw [hf, norm_div, hh1, div_one]
  rw [← this]; exact hlt

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw
