import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdealProduct
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtension
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorUnitValue
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ComapBaseDomination
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightIdealProductDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K']

def TorsorDescentHypotheses {j : ℕ} (F : EquivariantBoundaryVariety k K j) (W V' : PointSpace k K) (Nn Dd : IdealSheaf k K) (r : ℕ) (T : K')
    (F' : EquivariantBoundaryVariety k K' (j + 1)) (Wp Vp : PointSpace k K') : Prop :=
  F.IsBlowupModel W ∧ IsOpenSubspace V' W ∧ V'.Nonempty ∧ F.G.IsCoveredByHomogeneousCharts V' ∧ 0 < r ∧ RadiusTorsorHypotheses F V' Nn Dd ∧
  IsRadiusTorsorFrame F V' Nn Dd r T F' ∧ F'.IsBlowupModel Wp ∧ IsOpenSubspace Vp Wp ∧ Vp.Nonempty ∧ F'.G.IsCoveredByHomogeneousCharts Vp

theorem snoc_zero_one_eq_single {j : ℕ} : (Fin.snoc (0 : Fin j → ℤ) 1 : Fin (j + 1) → ℤ) = Pi.single (Fin.last j) 1 := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp
  · simp [Fin.castSucc_ne_last]

theorem exists_dominates_of_isOpenSubspace {j : ℕ} {F' : EquivariantBoundaryVariety k K' j} {Wp Vp : PointSpace k K'} (hWp : F'.IsBlowupModel Wp) (hVp : IsOpenSubspace Vp Wp)
    {R : Subalgebra k K'} (hR : R ∈ Vp) : ∃ R₀ ∈ F'.X, Dominates R R₀ := by
  obtain ⟨J, -, rfl⟩ := hWp
  obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd⟩ := hVp.1 hR
  exact ⟨R₀, hR₀, hd⟩

theorem exists_radiusTorsorChart_isUnitIn {j : ℕ} {F : EquivariantBoundaryVariety k K j} {V' : PointSpace k K} {Nn Dd : IdealSheaf k K} {r : ℕ} {T : K'}
    {F' : EquivariantBoundaryVariety k K' (j + 1)} (hTO : IsRadiusTorsorFrame F V' Nn Dd r T F') {R₀ : Subalgebra k K'} (hR₀ : R₀ ∈ F'.X) :
    ∃ A m₁ m₂, IsRadiusTorsorChartData F.G V' Nn Dd A m₁ m₂ ∧ R₀ ∈ spec (radiusTorsorChart A m₁ m₂ r T) ∧
      IsUnitIn R₀ (algebraMap K K' (m₂ / m₁) * T ^ r) ∧ m₁ ≠ 0 ∧ m₂ ≠ 0 := by
  obtain ⟨-, -, hX, -, -, -, -, hU⟩ := hTO
  rw [hX] at hR₀
  obtain ⟨A, m₁, m₂, hRadiusTorsorChartData, hRA⟩ := hR₀
  have hu := hU A m₁ m₂ hRadiusTorsorChartData R₀ hRA
  have hm : m₂ / m₁ ≠ 0 := by intro h; apply hu.2.1; rw [h, map_zero, zero_mul]
  exact ⟨A, m₁, m₂, hRadiusTorsorChartData, hRA, hu, fun h => hm (by rw [h, div_zero]), fun h => hm (by rw [h, zero_div])⟩

theorem exists_mem_piece_of_isRadiusTorsorChartData {j : ℕ} {F : EquivariantBoundaryVariety k K j} {V' : PointSpace k K} {Nn Dd : IdealSheaf k K} {r : ℕ} {T : K'}
    {F' : EquivariantBoundaryVariety k K' (j + 1)} (hTO : IsRadiusTorsorFrame F V' Nn Dd r T F') {A : Subalgebra k K} {m₁ m₂ : K}
    (hRadiusTorsorChartData : IsRadiusTorsorChartData F.G V' Nn Dd A m₁ m₂) :
    ∃ m : Fin (j + 1) → ℤ, algebraMap K K' (m₂ / m₁) * T ^ r ∈ F'.G.pc m ∧ m (Fin.last j) = r := by
  obtain ⟨-, -, -, -, -, hK, hTw, -⟩ := hTO
  obtain ⟨d1, hd1⟩ := hRadiusTorsorChartData.2.2.2.2.2.1
  obtain ⟨d2, hd2⟩ := hRadiusTorsorChartData.2.2.2.2.2.2.1
  refine ⟨Fin.snoc (d2 + -d1) 0 + r • Fin.snoc 0 1, ?_, ?_⟩
  · refine F'.G.mul _ _ _ _ (hK _ _ ?_) (TorsorBlowupDescent.pow_mem_piece F'.G hTw r)
    rw [div_eq_mul_inv]; exact F.G.mul _ _ _ _ hd2 (F.G.inv _ _ hd1)
  · simp [Fin.snoc_last]

theorem le_comapBase_of_mem_spec_radiusTorsorChart {A : Subalgebra k K} {m₁ m₂ : K} {r : ℕ} {T : K'} {R₀ : Subalgebra k K'}
    (hRA : R₀ ∈ spec (radiusTorsorChart A m₁ m₂ r T)) : A ≤ comapBase (K := K) R₀ :=
  fun a ha => (RadiusTorsor.le_of_mem_spec hRA) (RadiusTorsor.mapToExtensionField_le_radiusTorsorChart A m₁ m₂ r T ⟨a, ha, rfl⟩)

theorem transcendental_mem_of_isRadiusTorsorFrame (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hV : VarietyProperties k) {j : ℕ} {F : EquivariantBoundaryVariety k K j} {V' : PointSpace k K} {Nn Dd : IdealSheaf k K} {r : ℕ}
    {T : K'} {F' : EquivariantBoundaryVariety k K' (j + 1)} (hr : 0 < r) (hTH : RadiusTorsorHypotheses F V' Nn Dd) (hTO : IsRadiusTorsorFrame F V' Nn Dd r T F')
    {R₀ : Subalgebra k K'} (hR₀ : R₀ ∈ F'.X) : T ∈ R₀ := by
  obtain ⟨A, m₁, m₂, hRadiusTorsorChartData, hRA, hu, hm₁, hm₂⟩ := exists_radiusTorsorChart_isUnitIn hTO hR₀
  have hnorm : ∀ x : K', IsIntegral R₀ x → x ∈ R₀ := by
    obtain ⟨A', hA', hRA', -⟩ := hV.pt F'.var hR₀
    exact (hB.pt ⟨A', hA', hRA'⟩).2.1
  have hdiv : m₁ / m₂ ∈ A := by
    refine hB.mem_local.2 fun R hR => ?_
    have h1 := hRadiusTorsorChartData.2.2.2.2.2.2.2 R hR
    have hsub := hTH.2.2.2.2.1 R (hRadiusTorsorChartData.2.2.1 hR)
    have : m₁ ∈ Dd R := hsub (by rw [h1.1]; exact Submodule.subset_span rfl)
    rw [h1.2] at this
    exact RadiusTorsor.div_mem_of_mem_spanIn hm₂ this
  exact RadiusTorsor.mem_of_radiusTorsorUnit_mem hnorm hm₁ hm₂ hr hu.1 (le_comapBase_of_mem_spec_radiusTorsorChart hRA hdiv)

variable {j : ℕ} {F : EquivariantBoundaryVariety k K j} {W V' : PointSpace k K} {Nn Dd : IdealSheaf k K} {r : ℕ} {T : K'}
  {F' : EquivariantBoundaryVariety k K' (j + 1)} {Wp Vp : PointSpace k K'}

theorem mem_and_exists_homogeneous_isUnitIn (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hV : VarietyProperties k) (H : TorsorDescentHypotheses F W V' Nn Dd r T F' Wp Vp) {R : Subalgebra k K'}
    (hR : R ∈ Vp) : T ∈ R ∧ ∃ (u : K') (m : Fin (j + 1) → ℤ), IsUnitIn R u ∧ u ∈ F'.G.pc m ∧ m (Fin.last j) = r := by
  obtain ⟨-, -, -, -, hr, hTH, hTO, hWp, hVp, -, -⟩ := H
  obtain ⟨R₀, hR₀, hd⟩ := exists_dominates_of_isOpenSubspace hWp hVp hR
  refine ⟨hd.1 (transcendental_mem_of_isRadiusTorsorFrame hB hV hr hTH hTO hR₀), ?_⟩
  obtain ⟨A, m₁, m₂, hRadiusTorsorChartData, -, hu, -, -⟩ := exists_radiusTorsorChart_isUnitIn hTO hR₀
  obtain ⟨m, hm, hml⟩ := exists_mem_piece_of_isRadiusTorsorChartData hTO hRadiusTorsorChartData
  exact ⟨_, m, ⟨hd.1 hu.1, hu.2.1, hd.1 hu.2.2⟩, hm, hml⟩

theorem weightIdealProduct_isCoherentIdeal_isHomogeneousIdeal (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hV : VarietyProperties k) (hG : GradingProperties k) (hI : IdealSheafProperties k) (H : TorsorDescentHypotheses F W V' Nn Dd r T F' Wp Vp) :
    IsCoherentIdeal Vp (weightIdealProduct F'.G r) ∧ F'.G.IsHomogeneousIdeal Vp (weightIdealProduct F'.G r) := by
  have H' := H
  obtain ⟨-, -, -, -, hr, -, hTO, -, -, -, hinv⟩ := H
  have hT : T ∈ F'.G.pc (Pi.single (Fin.last j) 1) := snoc_zero_one_eq_single ▸ hTO.2.2.2.2.2.2.1
  have hT0 : T ≠ 0 := RadiusTorsor.ne_zero_of_transcendental hTO.1
  have hIw : ∀ lw : ℕ, IsCoherentIdeal Vp (weightIdeal F'.G lw) ∧ F'.G.IsHomogeneousIdeal Vp (weightIdeal F'.G lw) := by
    intro lw
    have key : ∀ R ∈ Vp, ∃ A : Subalgebra k K', Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ F'.G.IsHomogeneous A ∧ R ∈ spec A ∧
        IsGeneratedOn A (weightIdeal F'.G lw) (WeightIdealGenerators.homogeneousGeneratorsOfWeightMod F'.G A r lw) ∧ T ^ lw ∈ WeightIdealGenerators.homogeneousGeneratorsOfWeightMod F'.G A r lw := by
      intro R hR
      obtain ⟨A, hA, hAi, hRA, hAV⟩ := hinv R hR
      have hTA : T ∈ A := hB.mem_local.2 fun R' hR' => (mem_and_exists_homogeneous_isUnitIn hB hV H' (hAV hR')).1
      refine ⟨A, hA, hAi, hRA, WeightIdealGenerators.isGeneratedOn_weightIdeal hG F'.G hAi hr (fun R' hR' => (mem_and_exists_homogeneous_isUnitIn hB hV H' (hAV hR')).2) lw,
        pow_mem hTA lw, lw • Pi.single (Fin.last j) 1, 0, WeightIdealGenerators.pow_mem_piece_nsmul _ hT lw, by simp⟩
    constructor
    · exact hI.loc fun R hR => by
        obtain ⟨A, hA, -, hRA, hg, hT'⟩ := key R hR
        exact ⟨A, _, hA, hRA, hg, _, hT', pow_ne_zero _ hT0⟩
    · exact hI.inv_loc fun R hR => by
        obtain ⟨A, hA, hAi, hRA, hg, -⟩ := key R hR
        exact ⟨A, _, hA, hAi, hRA, hg, fun f hf => by obtain ⟨-, m, -, hm, -⟩ := hf; exact ⟨m, hm⟩⟩
  refine MonomialIdealLocalization.weightIdealProduct_induction F'.G r (fun J => IsCoherentIdeal Vp J ∧ F'.G.IsHomogeneousIdeal Vp J) ?_ ?_
  · rw [WeightIdealGenerators.spanIn_singleton_one_eq_unitIdeal]
    exact ⟨(hI.ops (hIw 0).1 (hIw 0).1).2.2.2.2, (hI.ops_inv (hIw 0).1 (hIw 0).2 (hIw 0).2).2.2.2.2⟩
  · rintro lw J ⟨h1, h2⟩
    exact ⟨(hI.ops (hIw lw).1 h1).1, (hI.ops_inv (hIw lw).1 (hIw lw).2 h2).1⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightIdealProductDescent
