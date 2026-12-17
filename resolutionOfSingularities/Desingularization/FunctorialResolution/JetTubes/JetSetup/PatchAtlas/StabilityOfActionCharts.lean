import Desingularization.FunctorialResolution.JetTubes.JetSetup.PatchAtlas.ActionOnLevels
import Desingularization.Statements
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.JetTubes

open MvPolynomial Desingularization.SemistableReduction.BallPresentations Desingularization.FunctorialResolution.VectorExtensionGroup Desingularization.Functorial.StableCharts Desingularization.FunctorialResolution.JetTubes.CoefficientExtension Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes
open scoped Pointwise

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] {S : JetSetup k A K Q q m}

namespace PatchAtlas

variable {D : S.PatchAtlas}

private theorem stab_coord_le_loc {F₀ E₀ : Type u} [Field F₀] [Field E₀] [Algebra F₀ E₀] {r L : ℕ}
    (B : Subalgebra F₀ E₀) (h : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L E₀) :
    coordinateRing r L B ≤ localizedCoordinateRing r L B h := by
  intro x hx
  unfold localizedCoordinateRing
  exact Algebra.subset_adjoin (Or.inl hx)

private theorem stab_algebraMap_mem {F₀ E₀ : Type u} [Field F₀] [Field E₀] [Algebra F₀ E₀] {r L : ℕ}
    {B : Subalgebra F₀ E₀} {z : E₀} (hz : z ∈ B) :
    algebraMap E₀ (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L E₀) z ∈
      coordinateRing r L B := by
  unfold coordinateRing
  exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨z, hz, rfl⟩))

private theorem stab_field_identity {F₀ : Type u} [Field F₀] (n : ℕ) {Xv T φ μ φ' μ' : F₀}
    (hXv : Xv ≠ 0) (hT : T ≠ 0) (hφ : φ ≠ 0) (hμ : μ ≠ 0) (hφ' : φ' ≠ 0) (hμ' : μ' ≠ 0) :
    (Xv ^ n * T * φ' / μ' * (T * φ / μ)⁻¹)⁻¹ = Xv⁻¹ ^ n * (μ' * μ⁻¹) ^ 2 * (φ * μ * (φ' * μ')⁻¹) := by
  have hXn : Xv ^ n ≠ 0 := pow_ne_zero n hXv
  rw [inv_pow]
  field_simp

private theorem stab_ratio_unit (hD : D.IsAdmissible) {α : S.AmbientFunctionField →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField}
    (hT : α S.tCoordinate = algebraMap S.AmbientFunctionField (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) S.tCoordinate *
      algebraMap (MvPolynomial (Coordinate S.jetData.rank (S.L + S.jetData.rank)) S.AmbientFunctionField) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) (X Coordinate.firstTorus))
    (hG : D.IsActionStable α) (c c' : D.ChartIndex) (hh : _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField)
    (hloc : localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart c.1) (α (D.patchDenominator c'.1)) ≤
      localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.secondBlowupChart c) hh)
    (hrat : (α (D.productGenerator c') * (algebraMap S.AmbientFunctionField (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) (D.productGenerator c))⁻¹)⁻¹ ∈
      localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.secondBlowupChart c) hh) :
    ∃ ε, ε⁻¹ ∈ localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.secondBlowupChart c) hh ∧
      α (D.chartRatio c') = algebraMap S.AmbientFunctionField (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) (D.chartRatio c) * ε := by
  classical
  obtain ⟨a, j, e⟩ := c
  obtain ⟨a', j', e'⟩ := c'
  set R := localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.secondBlowupChart ⟨a, j, e⟩) hh with hR
  set ι := algebraMap S.AmbientFunctionField (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) with hι
  have hf : D.fittingGenerator a j ≠ 0 := hD.fittingGenerator_ne_zero a j
  have hf' : D.fittingGenerator a' j' ≠ 0 := hD.fittingGenerator_ne_zero a' j'
  have hm : D.mixedGenerator a e ≠ 0 := selected_ne_zero hD a e
  have hm' : D.mixedGenerator a' e' ≠ 0 := selected_ne_zero hD a' e'
  have htf : S.tCoordinate ^ S.M * D.fittingGenerator a j ≠ 0 := by
    have h0 := selected_ne_zero hD a (Sum.inr j)
    rwa [mixedGenerator.eq_1, Sum.elim_inr] at h0
  have ht : S.tCoordinate ^ S.M ≠ 0 := left_ne_zero_of_mul htf
  have hX : (ofPolynomial S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) (X Coordinate.firstTorus) ≠ 0 :=
    unit_variable_ne_zero
  have hcr : D.chartRatio ⟨a, j, e⟩ ≠ 0 := by
    unfold chartRatio
    exact div_ne_zero htf hm
  have hιcr : ι (D.chartRatio ⟨a, j, e⟩) ≠ 0 := (map_ne_zero ι).mpr hcr
  refine ⟨α (D.chartRatio ⟨a', j', e'⟩) * (ι (D.chartRatio ⟨a, j, e⟩))⁻¹, ?_, ?_⟩
  · 
    have hXinv : ((ofPolynomial S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) (X Coordinate.firstTorus))⁻¹ ∈ R :=
      stab_coord_le_loc _ _ (inv_unit_variable_mem _)
    have hrat' : ι (D.productGenerator ⟨a, j, e⟩) * (α (D.productGenerator ⟨a', j', e'⟩))⁻¹ ∈ R := by
      have e0 : (α (D.productGenerator ⟨a', j', e'⟩) * (ι (D.productGenerator ⟨a, j, e⟩))⁻¹)⁻¹ =
          ι (D.productGenerator ⟨a, j, e⟩) * (α (D.productGenerator ⟨a', j', e'⟩))⁻¹ := by
        rw [mul_inv, inv_inv, mul_comm]
      rw [← e0]
      exact hrat
    have hmix : α (D.mixedGenerator a' e') * (ι (D.mixedGenerator a e))⁻¹ ∈ R := by
      obtain ⟨E, hE, y, d, hy, hd, hsum⟩ :=
        action_right_factor hT hG a a' (D.mixedGenerator a' e') (selected_mem_right_factor a' e')
      rw [hsum, Finset.sum_mul]
      refine R.sum_mem fun i _ => ?_
      rw [mul_assoc]
      refine R.mul_mem (hloc (hd i)) ?_
      have e1 : ι (y i) * (ι (D.mixedGenerator a e))⁻¹ =
          ι (D.fittingGenerator a j * y i / (D.fittingGenerator a j * D.mixedGenerator a e)) := by
        rw [mul_div_mul_left _ _ hf, map_div₀, div_eq_mul_inv]
      rw [e1]
      refine stab_coord_le_loc _ _ (stab_algebraMap_mem ?_)
      show D.fittingGenerator a j * y i / (D.fittingGenerator a j * D.mixedGenerator a e) ∈
        SemistableReduction.BirationalAlgebra.normalizedBlowupChart (D.blowupChart a) (D.productSet a)
          (D.fittingGenerator a j * D.mixedGenerator a e)
      exact div_mem_blowupChart _ _ _ (Set.mul_mem_mul ⟨j, rfl⟩ (hy i))
    have key : (α (D.chartRatio ⟨a', j', e'⟩) * (ι (D.chartRatio ⟨a, j, e⟩))⁻¹)⁻¹ =
        ((ofPolynomial S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) (X Coordinate.firstTorus))⁻¹ ^ S.M *
          (α (D.mixedGenerator a' e') * (ι (D.mixedGenerator a e))⁻¹) ^ 2 *
          (ι (D.productGenerator ⟨a, j, e⟩) * (α (D.productGenerator ⟨a', j', e'⟩))⁻¹) := by
      have hαt := action_parameter_pow hT S.M
      have h1 : α (D.mixedGenerator a' e') ≠ 0 := (map_ne_zero α).mpr hm'
      have h2 : α (D.fittingGenerator a' j') ≠ 0 := (map_ne_zero α).mpr hf'
      have h3 : ι (D.mixedGenerator a e) ≠ 0 := (map_ne_zero ι).mpr hm
      have h4 : ι (D.fittingGenerator a j) ≠ 0 := (map_ne_zero ι).mpr hf
      have h5 : ι (S.tCoordinate ^ S.M) ≠ 0 := (map_ne_zero ι).mpr ht
      have eA : α (D.chartRatio ⟨a', j', e'⟩) =
          (ofPolynomial S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) (X Coordinate.firstTorus) ^ S.M *
            ι (S.tCoordinate ^ S.M) * α (D.fittingGenerator a' j') / α (D.mixedGenerator a' e') := by
        unfold chartRatio
        rw [map_div₀, map_mul, hαt]
      have eB : ι (D.chartRatio ⟨a, j, e⟩) =
          ι (S.tCoordinate ^ S.M) * ι (D.fittingGenerator a j) / ι (D.mixedGenerator a e) := by
        unfold chartRatio
        rw [map_div₀, map_mul]
      have eC : α (D.productGenerator ⟨a', j', e'⟩) = α (D.fittingGenerator a' j') * α (D.mixedGenerator a' e') := by
        unfold productGenerator
        exact map_mul _ _ _
      have eD : ι (D.productGenerator ⟨a, j, e⟩) = ι (D.fittingGenerator a j) * ι (D.mixedGenerator a e) := by
        unfold productGenerator
        exact map_mul _ _ _
      rw [eA, eB, eC, eD]
      exact stab_field_identity S.M hX h5 h4 h3 h2 h1
    rw [key]
    exact R.mul_mem (R.mul_mem (R.pow_mem hXinv _) (R.pow_mem hmix _)) hrat'
  · rw [mul_comm, mul_assoc, inv_mul_cancel₀ hιcr, mul_one]

theorem stable_fourth_level (hD : D.IsAdmissible) {α : S.AmbientFunctionField →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField}
    (hT : α S.tCoordinate = algebraMap S.AmbientFunctionField (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) S.tCoordinate *
      algebraMap (MvPolynomial (Coordinate S.jetData.rank (S.L + S.jetData.rank)) S.AmbientFunctionField) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) (X Coordinate.firstTorus))
    (hG : D.IsActionStable α) {Λ3 : Type} [Fintype Λ3] {ci3 cj3 : Λ3 → D.ChartIndex}
    {h3 : Λ3 → _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField} (hS3 : IsNearOneChartSystem α D.secondBlowupChart ci3 cj3 h3)
    (hloc3 : ∀ q, localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart (ci3 q).1) (α (D.patchDenominator (cj3 q).1)) ≤
      localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.secondBlowupChart (ci3 q)) (h3 q))
    (hrat : ∀ q, (α (D.productGenerator (cj3 q)) * (algebraMap S.AmbientFunctionField (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) (D.productGenerator (ci3 q)))⁻¹)⁻¹ ∈
      localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.secondBlowupChart (ci3 q)) (h3 q)) :
    IsNearOneChartSystem α D.affineChart ci3 cj3 h3 := by
  show IsNearOneChartSystem α
    (fun i => SemistableReduction.BirationalAlgebra.away (D.secondBlowupChart i) (D.chartRatio i)) ci3 cj3 h3
  exact away_chart_step hS3 D.chartRatio fun w => stab_ratio_unit hD hT hG (ci3 w) (cj3 w) (h3 w) (hloc3 w) (hrat w)

theorem isChart_action_charts (hD : D.IsAdmissible) {ρ : LinearRepresentationData k S.jetData.rank (S.L + S.jetData.rank)}
    {α : S.AmbientFunctionField →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField} (hact : IsRationalAction ρ α)
    (hT : α S.tCoordinate = algebraMap S.AmbientFunctionField (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) S.tCoordinate *
      algebraMap (MvPolynomial (Coordinate S.jetData.rank (S.L + S.jetData.rank)) S.AmbientFunctionField) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) (X Coordinate.firstTorus))
    (hG : D.IsActionStable α) :
    ∃ (Λ : Type) (_ : Fintype Λ) (ci cj : Λ → D.ChartIndex) (hh : Λ → _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField),
      IsChartCover α D.affineChart ci cj hh ∧
      ∀ i, ∃ w, ci w = i ∧ cj w = i ∧ ∃ (Sx : Finset (Coordinate S.jetData.rank (S.L + S.jetData.rank)))
        (cx : Coordinate S.jetData.rank (S.L + S.jetData.rank) → _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField),
        (∀ x, cx x ∈ coordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.affineChart i)) ∧
        hh w = 1 + ∑ x ∈ Sx, (algebraMap (MvPolynomial (Coordinate S.jetData.rank (S.L + S.jetData.rank)) S.AmbientFunctionField)
          (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) (X x - C (identityValue x))) * cx x := by
  obtain ⟨Λ2, hΛ2, ci2, cj2, h2, hS2, hloc2⟩ := stable_second_level hD hact hT hG
  obtain ⟨Λ3, hΛ3, ci3, cj3, h3, hS3, hloc3⟩ := stable_third_level hD hact hT hG hS2 hloc2
  have hS4 := stable_fourth_level hD hT hG hS3 (fun p => (hloc3 p).1) (fun p => (hloc3 p).2)
  exact ⟨Λ3, hΛ3, ci3, cj3, h3, hS4.isCharts, fun i => hS4.exists_near_one_expansion i⟩

end PatchAtlas

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
