import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.MonomialUnitClasses
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.UniformizerFormFactorization
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.AdmissibleMonomialData
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.GordanLemma
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.SaturationNormalEtale
import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ResidueImage
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.UnitsAndRadicals
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.LiftOfPolytopeMonoid
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.LogSmoothChart
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.LocallyGoodNormalizedBlowup
import Desingularization.SemistableReduction.FormDescent.Dilatations.BlowupIdealForms
import Desingularization.SemistableReduction.FormDescent.DiscreteSubfields.DiscreteSubfieldLevels
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.GroundResidueMap
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FunctionFieldForms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.JacobianParametersOverIntegers
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.VertexValuations
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.NormalizationFiniteness
import Desingularization.SemistableReduction.LocalUniformizationMixedChar.LocalUniformizationMonomialDenominators
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormModels
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IdealFormsOnCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.PresentationFamilies
import Desingularization.SemistableReduction.FormDescent.Toroidalization.RelativeResolutionInduction
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
open scoped NNReal
universe u
noncomputable section
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.Dilatation
open Desingularization.SemistableReduction.LevelIdeals.Dilatation
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization

variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem existsMonoidData_of_logChartMonomialsUnitTimesTerm (hM : LogChartMonomialsUnitTimesTerm.{u}) : ExistsMonoidData g := by
  intro A L 𝔰 G Y ξ φ hset
  classical
  have hvert : L.uniformizerForm ∈ nonunitsIn ξ := hset.str.1
  have hpi0 : L.uniformizerForm ≠ 0 := fun h => by
    have := congrArg L.incl h
    rw [FunctionFieldFormOver.inclusion_uniformizerForm, map_zero] at this
    exact L.ne ((map_eq_zero_iff _ (algebraMap g.Eb A.K).injective).1 this)
  obtain ⟨A', ⟨r, s, m, t, e, z, hch⟩, hξA', -⟩ := hset.gok.lg ξ hset.memG
  obtain ⟨pA, hpA, hξeq⟩ := hξA'
  have hA'ξ : ∀ x ∈ A', x ∈ ξ := fun x hx => by rw [hξeq]; exact Algebra.subset_adjoin (Or.inl hx)
  have hNξ : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsNormal ξ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties.isNormal_of_mem_spec hch.1.2.2 ⟨pA, hpA, hξeq⟩
  have hloc : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra ξ := by rw [hξeq]; exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.isLocalSubalgebra_localizationAt hpA
  have hadd : ∀ a ∈ nonunitsIn ξ, ∀ b ∈ nonunitsIn ξ, a + b ∈ nonunitsIn ξ := fun a ha b hb => by
    rw [← Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.span_nonunitsIn hloc]
    exact Submodule.add_mem _ (Submodule.subset_span ha) (Submodule.subset_span hb)
  obtain ⟨hmax, -, -, -⟩ := isMaximalIdealOfLocalForm kk g A.K L ξ hvert hadd
  obtain ⟨R₀, hR₀X, -, hpt, hdn⟩ := hset.gok.good ξ hset.memG hvert
  have hR₀N : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsNormal R₀ := by
    obtain ⟨⟨sX, -, -, hsX, hX⟩, -⟩ := A.F.var
    have hR : R₀ ∈ A.F.X := hR₀X
    rw [hX] at hR
    obtain ⟨A₁, hA₁, hR₀A₁⟩ := Set.mem_iUnion₂.1 hR
    exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties.isNormal_of_mem_spec (hsX A₁ hA₁).2.2 hR₀A₁
  have hR₀eq : R₀ = L.baseChangePoint ξ := by rw [← hdn]; exact hpt
  have hprim : ∀ k : ℕ, 2 ≤ k → ∀ f u : L.FormField, IsUnitIn ξ u → f ^ k = u * L.uniformizerForm → False :=
    fun k hk f u hu hf => not_pow_eq_unit_mul_uniformizerForm L ξ R₀ hR₀eq hdn hR₀N hmax hvert hk hu hf
  have hLM := hM kk g g.E₀ A.K L A' r s m t e z hch ξ ⟨pA, hpA, hξeq⟩
  have hmi := mem_monomialsAtPoint_iff L ξ hvert.1
  by_cases hm : m = 0
  · refine exists_monomialData_isAdmissible L ξ hNξ hvert hpi0 hprim ∅ (by simp) ?_
    intro x hx
    obtain ⟨q, -, hq0, hqU⟩ := hLM x hx
    have hr0 : r = 0 := hch.2.1 hm
    subst hr0
    obtain ⟨n, -, hcl⟩ := exists_unitClass_constUnit_eq_zsmul L ξ hpi0 q.1 hq0
    have h1 : unitClass ξ x = unitClass ξ (termUnit L e q) := by
      rw [unitClass_eq_iff, coe_termUnit L e hq0]; exact hqU
    have h2 : unitClass ξ (termUnit L e q) = unitClass ξ (constUnit L q.1) := by
      rw [unitClass_termUnit]; simp
    have hclx : unitClass ξ x = n • unitClass ξ (Units.mk0 L.uniformizerForm hpi0) := h1.trans (h2.trans hcl)
    have hn0 := nonneg_of_unitClass_eq_zsmul L ξ hvert hpi0 x ((hmi _).1 hx).1 n hclx
    rw [hclx, ← Int.toNat_of_nonneg hn0, natCast_zsmul]
    exact nsmul_mem (AddSubmonoid.subset_closure (Set.mem_insert _ _)) _
  · obtain ⟨Gs, hGs, hGgen⟩ := polytopeMonoidFG g L.toDiscreteSubfieldOver r m t (Nat.pos_of_ne_zero hm)
    have htermξ : ∀ q ∈ polytopeMonoid L.toDiscreteSubfieldOver t, monomialTerm e q ∈ ξ := fun q hq =>
      hA'ξ _ (hch.2.2.1.1 (Algebra.subset_adjoin (Or.inl (Or.inl ⟨q, hq, rfl⟩))))
    have hGmono : ∀ s ∈ Gs, monomialTerm e s ∈ monomialsAtPoint L ξ := fun s hs => by
      obtain ⟨hsQ, hs0⟩ := hGs s hs
      obtain ⟨n, hn⟩ := exists_uniformizer_pow_mul_mem_polytopeMonoid L.toDiscreteSubfieldOver t (s.1⁻¹, -s.2)
      have hne : monomialTerm e s ≠ 0 := by rw [← coe_termUnit L e hs0]; exact Units.ne_zero _
      refine (hmi _).2 ⟨htermξ s hsQ, hne, n, _, htermξ _ hn, ?_⟩
      rw [monomialTerm_subfieldUniformizer_pow_mul, mul_assoc, monomialTerm_inv_neg_mul_self L e s.1 hs0 s.2, mul_one]
    refine exists_monomialData_isAdmissible L ξ hNξ hvert hpi0 hprim (Gs.image (termUnit L e)) ?_ ?_
    · intro su hsu
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hsu
      rw [coe_termUnit L e (hGs s hs).2]; exact hGmono s hs
    · intro x hx
      obtain ⟨q, hqQ, hq0, hqU⟩ := hLM x hx
      obtain ⟨nn, c, hc1, hq1, hq2⟩ := hGgen q hqQ
      have hG0 : ∀ s ∈ Gs, s.1 ≠ 0 := fun s hs => (hGs s hs).2
      have hc0 : c ≠ 0 := by rintro rfl; rw [zero_mul] at hq1; exact hq0 hq1
      have hclx : unitClass ξ x = unitClass ξ (termUnit L e q) := by
        rw [unitClass_eq_iff, coe_termUnit L e hq0]; exact hqU
      have hA : unitClass ξ (constUnit L q.1) = unitClass ξ (constUnit L c) + ∑ s ∈ Gs, nn s • unitClass ξ (constUnit L s.1) := by
        rw [hq1, unitClass_constUnit_mul L ξ hc0 (Finset.prod_ne_zero_iff.2 fun s hs => pow_ne_zero _ (hG0 s hs)),
          unitClass_constUnit_prod L ξ _ _ (fun s hs => pow_ne_zero _ (hG0 s hs))]
        congr 1
        exact Finset.sum_congr rfl fun s hs => unitClass_constUnit_pow L ξ (hG0 s hs) _
      have hB : ∑ i, q.2 i • unitClass ξ (e i) = ∑ s ∈ Gs, nn s • ∑ i, s.2 i • unitClass ξ (e i) := by
        rw [hq2]
        simp only [Finset.sum_apply, Pi.smul_apply, Finset.sum_smul, Finset.smul_sum, smul_assoc]
        exact Finset.sum_comm
      have hdec : unitClass ξ (termUnit L e q) =
          unitClass ξ (constUnit L c) + ∑ s ∈ Gs, nn s • unitClass ξ (termUnit L e s) := by
        rw [unitClass_termUnit, hA, hB]
        simp only [unitClass_termUnit, smul_add, Finset.sum_add_distrib]
        abel
      obtain ⟨n, hn, hcn⟩ := exists_unitClass_constUnit_eq_zsmul L ξ hpi0 c hc0
      have hn0 : 0 ≤ n := by
        have hv1 : L.valuation L.subfieldUniformizer ^ n ≤ 1 := hn ▸ hc1
        have hpiE : L.subfieldUniformizer ≠ 0 := fun h => hpi0 (by simp [FunctionFieldFormOver.uniformizerForm, h])
        exact (zpow_le_one_iff_right_of_lt_one₀ (show 0 < L.valuation L.subfieldUniformizer from pos_iff_ne_zero.2 ((map_ne_zero _).2 hpiE))
          (show L.valuation L.subfieldUniformizer < 1 from L.lt)).1 hv1
      rw [hclx, hdec, hcn, ← Int.toNat_of_nonneg hn0, natCast_zsmul]
      refine add_mem (nsmul_mem (AddSubmonoid.subset_closure (Set.mem_insert _ _)) _) (sum_mem fun s hs => nsmul_mem ?_ _)
      exact AddSubmonoid.subset_closure (Set.mem_insert_of_mem _ ⟨termUnit L e s, Finset.mem_coe.2 (Finset.mem_image_of_mem _ hs), rfl⟩)

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.Dilatation
