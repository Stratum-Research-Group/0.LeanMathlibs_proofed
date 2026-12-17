import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.ExtensionFieldMap
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.BihomogeneousDegreePieces
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm
universe u

variable {k : Type u} [CommRing k]

section
variable {K K' : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K'] [FaithfulSMul k K']
  [Algebra K K'] [IsScalarTower k K K']

theorem isNormalVariety_and_isCoherentIdeal_of_isOpenSubspace (hVar : VarietyProperties k) (hIdealSheafProperties : IdealSheafProperties k) (hNormalizedBlowupProperties : NormalizedBlowupProperties k) {j : ℕ} {F : EquivariantBoundaryVariety k K j} {W Vt : PointSpace k K}
    (hW : F.IsBlowupModel W) (hVt : IsOpenSubspace Vt W) (hne : Vt.Nonempty) :
    IsNormalVariety Vt ∧ IsCoherentIdeal Vt (pullback F.X F.π) := by
  obtain ⟨J0, hJ0, hWeq⟩ := hW
  have hWv := hNormalizedBlowupProperties.var F.var hJ0.1
  rw [← hWeq] at hWv
  have hVtvar : IsNormalVariety Vt := hVar.openVar K Vt W hWv.1 hVt hne
  have hOv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver Vt F.X := fun R hR => hWv.2.1.1 R (hVt.1 hR)
  exact ⟨hVtvar, (hIdealSheafProperties.pull_idl F.var ⟨subset_rfl, fun R hR => hVar.pt hVtvar hR⟩ hOv F.idl).1⟩

theorem exists_radiusTorsorChartData_of_mem_normalizedBlowup (hVar : VarietyProperties k) (hIdealSheafProperties : IdealSheafProperties k) (hNormalizedBlowupProperties : NormalizedBlowupProperties k) {j : ℕ} {F : EquivariantBoundaryVariety k K j} {W Vt : PointSpace k K}
    {Nn Dd : IdealSheaf k K} {r : ℕ} {T : K'} {F' : EquivariantBoundaryVariety k K' (j + 1)} {mp : IdealSheaf k K'}
    (hS : IsTorsorBlowupOverLogRegular F W Vt Nn Dd r T F' mp) {R' : Subalgebra k K'} (hR' : R' ∈ normalizedBlowup F'.X mp) :
    IsLocalSubalgebra R' ∧ IsChartPoint R' ∧ ∃ R₂ ∈ Vt, Dominates (comapBase (K := K) R') R₂ ∧
      pullback F'.X F'.π R' ⊆ spanIn R' ((algebraMap K K') '' pullback F.X F.π R₂) ∧
      ∃ A m₁ m₂, IsRadiusTorsorChartData F.G Vt Nn Dd A m₁ m₂ ∧ R₂ ∈ spec A ∧ mapToExtensionField (K' := K') A ≤ R' ∧
        IsUnitIn R' (algebraMap K K' (m₂ / m₁) * T ^ r) := by
  obtain ⟨hW, hVt, hne, -, -, -, -, hisT, hmpI, -, -⟩ := hS
  have hY := hNormalizedBlowupProperties.var F'.var hmpI
  obtain ⟨R'', hR''X, hdom⟩ := hY.2.1.1 R' hR'
  obtain ⟨baseChart, hA0, hRA0, -⟩ := hVar.pt hY.1 hR'
  have hLoc : IsLocalSubalgebra R' := (NormalAffineChart.mem_spec_iff.1 hRA0).1
  have e1 := hIdealSheafProperties.pull_at (J := F'.π) F'.var hR''X hLoc hdom
  obtain ⟨-, -, hXeq, hπeq, -, -, -, hunit⟩ := hisT
  have hR''T : R'' ∈ radiusTorsorOfIdeals F.G Vt Nn Dd r T := hXeq ▸ hR''X
  obtain ⟨A, m₁, m₂, hRadiusTorsorChartData, hR''A⟩ := hR''T
  have hAup : mapToExtensionField (K' := K') A ≤ R'' := (mapToExtensionField_le_radiusTorsorChart A m₁ m₂ r T).trans (NormalAffineChart.le_of_mem_spec hR''A)
  have hLocD : IsLocalSubalgebra (comapBase (K := K) R'') := isLocalSubalgebra_comapBase (NormalAffineChart.mem_spec_iff.1 hR''A).1
  obtain ⟨R₂, ⟨hR₂A, hdom2⟩, -⟩ := NormalAffineChart.existsUnique_mem_spec_dominates hLocD (le_comapBase_of_mapToExtensionField_le hAup)
  have hR₂ : R₂ ∈ Vt := hRadiusTorsorChartData.2.2.1 hR₂A
  have hVtvar := (isNormalVariety_and_isCoherentIdeal_of_isOpenSubspace hVar hIdealSheafProperties hNormalizedBlowupProperties hW hVt hne).1
  have hsub : pullToExtension Vt (pullback F.X F.π) R'' ⊆ spanIn R'' ((algebraMap K K') '' pullback F.X F.π R₂) := by
    intro x hx
    refine (Submodule.span_mono (Set.image_mono ?_)) hx
    rintro f ⟨R₁, hR₁, hd, hf⟩
    rwa [hVar.dom_eq hVtvar hR₁ hR₂ hLocD hd hdom2] at hf
  refine ⟨hLoc, ⟨baseChart, hA0, hRA0⟩, R₂, hR₂, NormalAffineChart.dominates_trans (dominates_comapBase hdom) hdom2, ?_, A, m₁, m₂, hRadiusTorsorChartData, hR₂A,
    hAup.trans hdom.1, NormalAffineChart.IsUnitIn.mono hdom.1 (hunit A m₁ m₂ hRadiusTorsorChartData R'' hR''A)⟩
  rw [e1, hπeq R'' hR''X]
  intro x hx
  refine spanIn_spanIn_subset_of_le hdom.1 ?_
  exact (Submodule.span_mono hsub) hx
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.BihomogeneousDegreePieces
