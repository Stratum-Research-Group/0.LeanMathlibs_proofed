import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.HenselianFunctions.CenteredPointIdentifyingTranslates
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
  {ℓA : Fin nA → Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.EntireLetter k (Desingularization.SemistableReduction.TerminalPresentations.restrictValuation (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) Ω 1} {X : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ChartTower p K a FF ℓA}

theorem exists_integral_num_den (γ : k) : ∃ gn gd : k, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω (algebraMap k Ω gn) ≤ 1 ∧ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω (algebraMap k Ω gd) ≤ 1 ∧ gd ≠ 0 ∧ γ * gd = gn := by
  by_cases hc : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω (algebraMap k Ω γ) ≤ 1
  · exact ⟨γ, 1, hc, by simp, one_ne_zero, mul_one _⟩
  · have h0 : γ ≠ 0 := by rintro rfl; exact hc (by simp)
    exact ⟨1, γ⁻¹, by simp, by rw [map_inv₀, map_inv₀]; exact inv_le_one_of_one_le₀ (not_le.1 hc).le, inv_ne_zero h0,
      mul_inv_cancel₀ h0⟩

theorem norm_restrictToBase_of_monomial (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) (hY : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PreservesCenterAndLowersCorank Y) (γ : k) (e : Ω) (he : e ∈ X.C₂.R) (he1 : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω e = 1)
    (β : Fin X.C₂.r → ℤ) (f : K) (hf : (f : Ω) = algebraMap k Ω γ * e * ∏ j, X.C₂.x j ^ β j) : ‖Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y f‖ = ‖(f : Ω)‖ := by
  have heK : e ∈ K := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_of_mem_chart_ring X.C₂ he
  have hxK : ∀ l, X.C₂.x l ∈ K := fun l => Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_of_mem_chart_ring X.C₂ (X.C₂.x_mem l).1
  have hfe : f = algebraMap k K γ * ⟨e, heK⟩ * ∏ l, (⟨X.C₂.x l, hxK l⟩ : K) ^ β l := Subtype.ext (by rw [hf]; push_cast; rfl)
  have hQe : ‖Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y ⟨e, heK⟩‖ = 1 := by
    have h1 : ‖e‖ = 1 := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.norm_eq_one_of_normValuation_eq_one he1
    have := (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.norm_restrictToBase_le_and_sub_lt Y hY ⟨e, heK⟩ (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.secondChart_ring_le_thirdChart_ring X he)).2.2
    rw [← h1]; exact Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple.norm_eq_of_norm_sub_lt (by rw [h1]; exact this)
  have hQx : ∀ l, ‖Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y ⟨X.C₂.x l, hxK l⟩‖ = ‖X.C₂.x l‖ := fun l => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.norm_restrictToBase_boundaryCoord Y hY l _ rfl
  rw [hfe, map_mul, map_mul, map_prod, norm_mul, norm_mul, norm_prod, hQe, mul_one, AlgHom.commutes]
  simp only [map_zpow₀, norm_zpow, hQx]
  rw [show ((algebraMap k K γ * ⟨e, heK⟩ * ∏ l, (⟨X.C₂.x l, hxK l⟩ : K) ^ β l : K) : Ω) = algebraMap k Ω γ * e * ∏ l, X.C₂.x l ^ β l by push_cast; rfl]
  rw [norm_mul, norm_mul, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.norm_eq_one_of_normValuation_eq_one he1, mul_one, norm_prod]
  simp only [norm_zpow]

theorem logScale_mem_ring_and_ne_zero (C : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) (i : C.CoordinateIndex) : C.logScale i ∈ C.R ∧ C.logScale i ≠ 0 := by
  rcases i with i | i
  · exact ⟨(C.x_mem i).1, C.boundaryCoord_ne_zero i⟩
  · exact ⟨by simp [Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart.logScale], by simp [Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart.logScale]⟩

theorem coord_mem_ring (C : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationChart (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) K) (i : C.CoordinateIndex) : C.coord i ∈ C.R := by
  rcases i with i | i | i
  · exact (C.x_mem i).1
  · exact (C.y_mem i).1
  · exact C.W_mem i

theorem norm_apply_le_monomialBound_mul_norm_logScale (Y : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedEmbedding X) (hY : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PreservesCenterAndLowersCorank Y) {M : ℕ} {b : Fin M → Ω} (S' : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω) (Pt : S' →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)] Ω)
    (hS' : (S' : Set Ω) = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.localHenselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ b)) (hPt : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsCentredPoint S' ![] Pt)
    (hPtK : ∀ (f : K) (f' : S'), (f : Ω) ∈ X.C₂.R → (f' : Ω) = f → Pt f' = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y f)
    (ϖ : Ω) (hϖ : X.C₂.IsMonomial ϖ) (hϖθ : ‖ϖ‖₊ ≤ X.θ) (i : X.C₁.CoordinateIndex) (ν : K) (hν : (ν : Ω) = X.C₁.logScale i) (D : S')
    (hD : (D : Ω) / (ϖ * X.C₁.logScale i) ∈ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.localHenselization (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.productChartRing X.C₂ b)) :
    ‖Pt D‖ ≤ X.θ * ‖Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y ν‖ := by
  obtain ⟨γ, hγ0, e, he, he1, α, hα⟩ := hϖ
  obtain ⟨gn, gd, hgn, hgd, hgd0, hγd⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.exists_integral_num_den (Ω := Ω) γ
  have hC12 : X.C₁.R ≤ X.C₂.R := (X.h₂ true).le.1.1
  have hx0 : ∀ j, X.C₂.x j ≠ 0 := X.C₂.boundaryCoord_ne_zero
  have he0 : e ≠ 0 := by rintro rfl; simp at he1
  have hϖ0 : ϖ ≠ 0 := by
    rw [hα]; exact mul_ne_zero (mul_ne_zero ((map_ne_zero _).2 hγ0) he0) (Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (hx0 j))
  obtain ⟨hνR, hν0⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.logScale_mem_ring_and_ne_zero X.C₁ i
  set q : Ω := algebraMap k Ω gd * ∏ j, X.C₂.x j ^ (-α j).toNat with hqdef
  have hq : q ∈ X.C₂.R := mul_mem (X.C₂.R.algebraMap_mem (⟨gd, hgd⟩ : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)))
    (prod_mem fun j _ => pow_mem (X.C₂.x_mem j).1 _)
  have hq0 : q ≠ 0 := mul_ne_zero ((map_ne_zero _).2 hgd0) (Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hx0 j))
  have hϖq : ϖ * q = algebraMap k Ω gn * e * ∏ j, X.C₂.x j ^ (α j).toNat := by
    have hP : (∏ j, X.C₂.x j ^ α j) * ∏ j, X.C₂.x j ^ (-α j).toNat = ∏ j, X.C₂.x j ^ (α j).toNat := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hx0 j)]
      congr 1
      have := Int.toNat_sub_toNat_neg (α j)
      omega
    rw [hα, hqdef, ← hγd, map_mul, ← hP]; ring
  have hϖqR : ϖ * q ∈ X.C₂.R := by
    rw [hϖq]; exact mul_mem (mul_mem (X.C₂.R.algebraMap_mem (⟨gn, hgn⟩ : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))) he)
      (prod_mem fun j _ => pow_mem (X.C₂.x_mem j).1 _)
  have hR' : ∀ z ∈ X.C₂.R, z ∈ S' := fun z hz => by
    rw [← SetLike.mem_coe, hS']; exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HenselizationSubalgebra.mem_localHenselization (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.mem_productChartRing_of_mem_ring X.C₂ b hz)
  have hh : (D : Ω) / (ϖ * X.C₁.logScale i) ∈ S' := by rw [← SetLike.mem_coe, hS']; exact hD
  have eq : D * ⟨q, hR' q hq⟩ = ⟨_, hh⟩ * ⟨ϖ * q, hR' _ hϖqR⟩ * ⟨X.C₁.logScale i, hR' _ (hC12 hνR)⟩ := Subtype.ext (by
    simp only [Subalgebra.coe_mul]
    field_simp)
  have eqn := congrArg (fun z => ‖Pt z‖) eq
  simp only [map_mul, norm_mul] at eqn
  have hqK : q ∈ K := Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_of_mem_chart_ring X.C₂ hq
  have hϖK : ϖ ∈ K := by
    have : ϖ = (ϖ * q) / q := by field_simp
    rw [this]; exact K.div_mem (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.mem_of_mem_chart_ring X.C₂ hϖqR) hqK
  have p1 : Pt ⟨q, hR' q hq⟩ = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y ⟨q, hqK⟩ := hPtK ⟨q, hqK⟩ _ hq rfl
  have p2 : Pt ⟨ϖ * q, hR' _ hϖqR⟩ = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y ⟨ϖ, hϖK⟩ * Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y ⟨q, hqK⟩ := by
    rw [← map_mul]; exact hPtK (⟨ϖ, hϖK⟩ * ⟨q, hqK⟩) ⟨ϖ * q, hR' _ hϖqR⟩ hϖqR rfl
  have p3 : Pt ⟨X.C₁.logScale i, hR' _ (hC12 hνR)⟩ = Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y ν := hPtK ν _ (hν ▸ hC12 hνR) hν.symm
  have nq : ‖Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y ⟨q, hqK⟩‖ = ‖q‖ :=
    Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.norm_restrictToBase_of_monomial Y hY gd 1 X.C₂.R.one_mem (by simp) (fun j => ((-α j).toNat : ℤ)) _ (by
      show q = algebraMap k Ω gd * 1 * ∏ j, X.C₂.x j ^ (((-α j).toNat : ℕ) : ℤ)
      rw [mul_one, hqdef]; simp only [zpow_natCast])
  have nϖ : ‖Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y ⟨ϖ, hϖK⟩‖ = ‖ϖ‖ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw.norm_restrictToBase_of_monomial Y hY γ e he he1 α _ hα
  rw [p1, p2, p3, norm_mul, nq, nϖ] at eqn
  have hqn : 0 < ‖q‖ := norm_pos_iff.2 hq0
  have key : ‖Pt D‖ = ‖Pt ⟨_, hh⟩‖ * ‖ϖ‖ * ‖Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y ν‖ := by
    have := eqn
    field_simp at this ⊢
    nlinarith [this]
  rw [key]
  have h1 : ‖Pt ⟨_, hh⟩‖ ≤ 1 := (hPt.1 _).1
  have h2 : ‖ϖ‖ ≤ X.θ := by exact_mod_cast hϖθ
  calc ‖Pt ⟨_, hh⟩‖ * ‖ϖ‖ * ‖Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y ν‖ ≤ 1 * X.θ * ‖Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y ν‖ := by gcongr
    _ = X.θ * ‖Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.CompatibleFamilies.restrictToBase Y ν‖ := by ring

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.ValuationAtlases.CompatibleFamilies.FamilyGroupLaw
