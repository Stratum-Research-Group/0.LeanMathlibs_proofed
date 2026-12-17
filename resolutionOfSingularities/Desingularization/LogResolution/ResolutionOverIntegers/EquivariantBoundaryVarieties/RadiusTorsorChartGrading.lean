import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorHomogeneousCharts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsorChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsor
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K'] [FaithfulSMul k K]

theorem radiusTorsorChart_isHomogeneous (hgr : GradingProperties k) (hni : NormalizationInvariant k) {j : ℕ} {G : TorusGrading k K j} {V' : PointSpace k K} {N D : IdealSheaf k K}
    {A : Subalgebra k K} {m₁ m₂ : K} {r : ℕ} {T : K'} (hD : IsRadiusTorsorChartData G V' N D A m₁ m₂) (h₁ : m₁ ≠ 0)
    (h₂ : m₂ ≠ 0) (hr : 0 < r) (hq : m₁ / m₂ ∈ A) (hTK : IntermediateField.adjoin K {T} = ⊤)
    {G' : TorusGrading k K' (j + 1)} (hG' : G'.pc = extendedGradingPiece G T) : G'.IsHomogeneous (radiusTorsorChart A m₁ m₂ r T) := by
  have : FaithfulSMul k K' := faithfulSMul_of_faithfulSMul (k := k) (K := K) (K' := K')
  obtain ⟨d₁, hd₁⟩ := hD.2.2.2.2.2.1
  obtain ⟨d₂, hd₂⟩ := hD.2.2.2.2.2.2.1
  have hu : IsHomogeneous G' (radiusTorsorUnit m₁ m₂ r T) := by
    refine ⟨Fin.snoc (d₂ + -d₁) (r : ℤ), ?_⟩
    rw [hG']
    have h := pow_mul_algebraMap_mem_extendedGradingPiece (T := T) r (G.mul _ _ _ _ hd₂ (G.inv _ _ hd₁))
    unfold radiusTorsorUnit
    rw [div_eq_mul_inv, mul_comm]
    exact h
  have hui : IsHomogeneous G' (radiusTorsorUnit m₁ m₂ r T)⁻¹ := by
    obtain ⟨l, hl⟩ := hu
    exact ⟨-l, G'.inv _ _ hl⟩
  have hT : IsHomogeneous G' T := by
    refine ⟨Fin.snoc 0 ((1 : ℕ) : ℤ), ?_⟩
    rw [hG']
    have h := pow_mul_algebraMap_mem_extendedGradingPiece (T := T) 1 G.one
    simpa using h
  have hBi : G'.IsHomogeneous (laurentAdjoinWithVariable A m₁ m₂ r T) := hgr.adjoin (isHomogeneous_mapToExtensionField hgr hG' hD.2.1) (by
    rintro x (hx | hx | hx)
    · rw [hx]; exact hu
    · rw [hx]; exact hui
    · rw [Set.mem_singleton_iff.1 hx]; exact hT)
  have hfr : IsFractionField (laurentAdjoinWithVariable A m₁ m₂ r T) :=
    isFractionField_of_le hD.1.2.1 hTK (fun x hx => Algebra.subset_adjoin (Or.inl hx))
      (Algebra.subset_adjoin (Or.inr (Or.inr (Or.inr rfl))))
  have hinv := hni hBi (laurentAdjoinWithVariable_fg hD.1.1 m₁ m₂ r T) hfr
  rw [normalization_laurentAdjoinWithVariable h₁ h₂ hr hq] at hinv
  exact hinv

theorem radiusTorsorChart_mono {A B : Subalgebra k K} (h : A ≤ B) (m₁ m₂ : K) (r : ℕ) (T : K') :
    radiusTorsorChart A m₁ m₂ r T ≤ radiusTorsorChart B m₁ m₂ r T := by
  apply normalization_mono
  apply Algebra.adjoin_mono
  exact Set.union_subset_union_left _
    (fun x hx => Subalgebra.map_mono (f := IsScalarTower.toAlgHom k K K') h hx)

theorem radiusTorsorChart_le_of_isIntegrallyClosed {A : Subalgebra k K} {m₁ m₂ : K} {r : ℕ} {T : K'} {R' : Subalgebra k K'}
    (hR : ∀ x : K', IsIntegral R' x → x ∈ R') (hA : A ≤ comapBase R') (hu : radiusTorsorUnit m₁ m₂ r T ∈ R')
    (hui : (radiusTorsorUnit m₁ m₂ r T)⁻¹ ∈ R') : radiusTorsorChart A m₁ m₂ r T ≤ R' := by
  apply normalization_le_of_le _ hR
  rw [Algebra.adjoin_le_iff]
  refine Set.union_subset (mapToExtensionField_le_of_le_comapBase hA) ?_
  rintro x (hx | hx)
  · rw [hx]; exact hu
  · rw [Set.mem_singleton_iff.1 hx]; exact hui

theorem algebraMap_mem_extendedGradingPiece_zero {j : ℕ} {G : TorusGrading k K j} {T : K'} {G' : TorusGrading k K' (j + 1)} (hG' : G'.pc = extendedGradingPiece G T)
    {f : K} (hf : f ∈ G.pc 0) : algebraMap K K' f ∈ G'.pc 0 := by
  rw [hG']
  refine Submodule.mem_map.2 ⟨algebraMap K K' f, Submodule.mem_map.2 ⟨f, ?_, rfl⟩, ?_⟩
  · exact hf
  · simp
end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsorChart
