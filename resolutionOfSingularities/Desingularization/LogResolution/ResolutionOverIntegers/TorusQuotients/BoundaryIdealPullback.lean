import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.RadiusTorsorDomination
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorModelIdeal
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.CubeDomination
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K'] [FaithfulSMul k K] [FaithfulSMul k K']
variable {j : ℕ} {F : EquivariantBoundaryVariety k K j}

theorem pullback_boundaryIdeal_eq_spanIn_image_of_isCubeFrame (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hv : VarietyProperties k) (hI : IdealSheafProperties k) {c₀ : ℕ} {T : K'}
    {F'' : EquivariantBoundaryVariety k K' (j + 1)} (hcube : IsCubeFrame F c₀ T F'') {R R₁ : Subalgebra k K'} (hl : IsLocalSubalgebra R)
    (hR₁ : R₁ ∈ F''.X) (hd : Dominates R R₁) {Rx : Subalgebra k K} (hRx : Rx ∈ F.X)
    (hdx : Dominates (comapBase (K := K) R₁) Rx) :
    pullback F''.X F''.π R = spanIn R (algebraMap K K' '' F.π Rx) := by
  have hl₁ : IsLocalSubalgebra R₁ := (isLocalSubalgebra_isNormal_isChartPoint_of_mem hb hv F''.var hR₁).1
  rw [hI.pull_at F''.var hR₁ hl hd, hcube.2.2.2.1 R₁ hR₁, pullToExtension_eq_spanIn_image_of_isNormalVariety hv F.var hl₁ hRx hdx,
    spanIn_spanIn_of_le hd.1]

theorem pullback_boundaryIdeal_eq_spanIn_image_of_torsor (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hv : VarietyProperties k) (hI : IdealSheafProperties k) {W : PointSpace k K} (hW : IsNormalVariety W)
    (hWX : ∀ R ∈ W, ∃ Rx ∈ F.X, Dominates R Rx) {Fp : EquivariantBoundaryVariety k K' (j + 1)}
    (hπp : ∀ Rt ∈ Fp.X, Fp.π Rt = pullToExtension W (pullback F.X F.π) Rt) (htr : ∀ Rt ∈ Fp.X, comapBase (K := K) Rt ∈ W)
    {R R₀ : Subalgebra k K'} (hl : IsLocalSubalgebra R) (hR₀ : R₀ ∈ Fp.X) (hd : Dominates R R₀)
    {Rx : Subalgebra k K} (hRx : Rx ∈ F.X) (hdx : Dominates (comapBase (K := K) R) Rx) :
    pullback Fp.X Fp.π R = spanIn R (algebraMap K K' '' F.π Rx) := by
  have hl₀ : IsLocalSubalgebra R₀ := (isLocalSubalgebra_isNormal_isChartPoint_of_mem hb hv Fp.var hR₀).1
  have hW₀ := htr R₀ hR₀
  obtain ⟨Rx', hRx', hd'⟩ := hWX _ hW₀
  have hlW : IsLocalSubalgebra (comapBase (K := K) R₀) := (isLocalSubalgebra_isNormal_isChartPoint_of_mem hb hv hW hW₀).1
  have e : Rx' = Rx := hv.dom_eq F.var hRx' hRx (CubeExtension.isLocalSubalgebra_comapBase hl)
    (dominates_trans (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorsorChart.dominates_comapBase hd) hd') hdx
  subst e
  rw [hI.pull_at Fp.var hR₀ hl hd, hπp R₀ hR₀, pullToExtension_eq_spanIn_image_of_isNormalVariety hv hW hl₀ hW₀ (dominates_refl _),
    hI.pull_at F.var hRx' hlW hd', spanIn_image_spanIn_eq_spanIn_image le_rfl, spanIn_spanIn_of_le hd.1]
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorModelIdeal
