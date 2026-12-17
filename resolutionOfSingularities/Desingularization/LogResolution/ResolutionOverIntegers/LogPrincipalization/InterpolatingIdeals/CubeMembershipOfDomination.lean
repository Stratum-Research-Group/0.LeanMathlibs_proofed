import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.NormalizedBlowupLocalToricForm
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.LocalToricFormPreservation
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.RadiusTorsorData
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.TorsorLogBlowupDescent
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StableBlowupDefs
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.WindowDictionaries.ChartDistance
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.WindowDictionaries.PowerMatchedWindowDictionary
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LevelWindowDefs
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.GaussNormOfMoves
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UntiltPointLift
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SeminormPoint
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverBaseCriteria
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ChartLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.RegularLocusAndIndependence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussNormLaurent
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.UnitBall
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.UntiltFieldNormSeparation
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.LocalToricForm
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.PullToExtensionInvertibility
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.DominationComapBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.RestrictionToSubfield
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TowerLevelZero
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.RadiusTorsorEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LogCoordinatesUnit
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.UnitDenominatorFractions
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.LocalToricForm
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K']

theorem dominates_trans {R R' R'' : Subalgebra k K} (h1 : Dominates R'' R') (h2 : Dominates R' R) : Dominates R'' R :=
  ⟨h2.1.trans h1.1, fun _ h => h1.2 (h2.2 h)⟩

theorem mem_or_inv_mem_comapBase {W' : Subalgebra k K'} (hW' : ∀ x : K', x ∈ W' ∨ x⁻¹ ∈ W') :
    ∀ x : K, x ∈ comapBase (K := K) W' ∨ x⁻¹ ∈ comapBase (K := K) W' := by
  intro x
  rcases hW' (algebraMap K K' x) with h | h
  · exact Or.inl h
  · right
    show algebraMap K K' x⁻¹ ∈ W'
    rw [map_inv₀]
    exact h

theorem pullToExtension_eq_of_subset {U W : PointSpace k K} (hUW : U ⊆ W) (hW : IsNormalVariety W) (J : IdealSheaf k K) {R' : Subalgebra k K'}
    {O : Subalgebra k K} (hO : ∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) (hOd : Dominates O (comapBase R')) {z₀ : Subalgebra k K}
    (hz₀ : z₀ ∈ U) (hd : Dominates (comapBase R') z₀) : pullToExtension U J R' = pullToExtension W J R' := by
  unfold pullToExtension
  congr 2
  ext f
  constructor
  · rintro ⟨R, hR, hdR, hf⟩
    exact ⟨R, hUW hR, hdR, hf⟩
  · rintro ⟨R, hR, hdR, hf⟩
    have : R = z₀ := hW.2 R hR z₀ (hUW hz₀) O hO (dominates_trans hOd hdR) (dominates_trans hOd hd)
    subst this
    exact ⟨R, hz₀, hdR, hf⟩

theorem mem_cube_of_subset_of_dominates [FaithfulSMul k K] [FaithfulSMul k K'] (hB : ChartAxioms k) {U W : PointSpace k K} (hUW : U ⊆ W) (hW : IsNormalVariety W) {π : IdealSheaf k K}
    {c₀ : ℕ} {μ : K'} {R₁ : Subalgebra k K'} (hR₁ : R₁ ∈ cube U π c₀ μ) {W' : Subalgebra k K'}
    (hW' : ∀ x : K', x ∈ W' ∨ x⁻¹ ∈ W') (hd' : Dominates W' R₁) : R₁ ∈ cube W π c₀ μ := by
  obtain ⟨⟨R₂, ⟨A₂, hA₂, hA₂U, hR₂⟩, jj, hjj, hj0, N, hN, hspec, hdom⟩, hsub⟩ := hR₁
  have hloc₂ : IsLocalSubalgebra R₂ := (hB.spec_iff.1 hR₂).1
  have hA₂R : A₂ ≤ comapBase (K := K) R₂ := fun a ha =>
    RadiusTorsor.le_of_mem_spec hR₂ (CubeVariety.mapToExtensionField_le_adjoinElement A₂ μ (CubeVariety.algebraMap_mem_mapToExtensionField ha))
  obtain ⟨z₀, ⟨hz₀, hdz₀⟩, -⟩ := hB.centre (LaurentAdjoin.isLocalSubalgebra_comapBase hloc₂) hA₂R
  have hz₀U : z₀ ∈ U := hA₂U hz₀
  have hO := mem_or_inv_mem_comapBase (K := K) hW'
  have hO₁ : Dominates (comapBase (K := K) W') (comapBase R₁) := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension.dominates_comapBase hd'
  have h12 : Dominates (comapBase (K := K) R₁) (comapBase R₂) := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension.dominates_comapBase hdom
  have hO₂ : Dominates (comapBase (K := K) W') (comapBase R₂) := dominates_trans hO₁ h12
  have e2 : ∀ J : IdealSheaf k K, pullToExtension U J R₂ = pullToExtension W J R₂ := fun J =>
    pullToExtension_eq_of_subset hUW hW J hO hO₂ hz₀U hdz₀
  have e1 : ∀ J : IdealSheaf k K, pullToExtension U J R₁ = pullToExtension W J R₁ := fun J =>
    pullToExtension_eq_of_subset hUW hW J hO hO₁ hz₀U (dominates_trans h12 hdz₀)
  have hc : cubeIdeal U π c₀ μ R₂ = cubeIdeal W π c₀ μ R₂ := by
    unfold cubeIdeal
    rw [e2]
  refine ⟨⟨R₂, ⟨A₂, hA₂, hA₂U.trans hUW, hR₂⟩, jj, hc ▸ hjj, hj0, N, by rw [← hc]; exact hN, hspec, hdom⟩, ?_⟩
  rw [← e1]
  exact hsub

theorem map_mem_laurentMonomials (ι : K →+* K') {S : Set K} {χ : K} (hχ : χ ∈ laurentMonomials S) : ι χ ∈ laurentMonomials (ι '' S) := by
  obtain ⟨n, hn, d, hd, hd0, rfl⟩ := hχ
  have hcl : ∀ x ∈ Submonoid.closure S, ι x ∈ Submonoid.closure (ι '' S) := by
    intro x hx
    induction hx using Submonoid.closure_induction with
    | mem x hx => exact Submonoid.subset_closure ⟨x, hx, rfl⟩
    | one => rw [map_one]; exact Submonoid.one_mem _
    | mul x y _ _ hx hy => rw [map_mul]; exact Submonoid.mul_mem _ hx hy
  exact ⟨ι n, hcl n hn, ι d, hcl d hd, (map_ne_zero ι).2 hd0, map_div₀ ι n d⟩

theorem mem_laurentMonomials_of_subset {S S' : Set K} (h : S ⊆ S') {χ : K} (hχ : χ ∈ laurentMonomials S) : χ ∈ laurentMonomials S' := by
  obtain ⟨n, hn, d, hd, hd0, rfl⟩ := hχ
  exact ⟨n, Submonoid.closure_mono h hn, d, Submonoid.closure_mono h hd, hd0, rfl⟩

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isLocalToricForm_self_of_eq_top [FaithfulSMul k K] (B : Subalgebra k K) (G : Set K) : IsLocalToricForm B G (fun R => (R : Set K)) B := by
  refine ⟨fun f hf => ⟨f, Algebra.subset_adjoin (Or.inl hf), 1, Subalgebra.one_mem _, isUnitIn_one B, by simp⟩,
    fun m hm => ⟨m, 1, ?_, one_mem_laurentMonomials G, by simp⟩⟩
  exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid.isUnitIn_of_one_mem_radicalIn hm.1 (hm.2.2 B.one_mem)

end
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.UnitDenominatorFractions
