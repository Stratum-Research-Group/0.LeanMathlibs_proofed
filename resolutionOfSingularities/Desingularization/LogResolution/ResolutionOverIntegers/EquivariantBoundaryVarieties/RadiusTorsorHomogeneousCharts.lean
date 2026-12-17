import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorCover
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsor
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K']

theorem pow_mul_algebraMap_mem_extendedGradingPiece {j : ℕ} {G : TorusGrading k K j} {T : K'} {l : Fin j → ℤ} (n : ℕ) {f : K} (hf : f ∈ G.pc l) :
    T ^ n * algebraMap K K' f ∈ extendedGradingPiece G T (Fin.snoc l (n : ℤ)) := by
  simp only [extendedGradingPiece, Fin.init_snoc, Fin.snoc_last]
  exact ⟨_, ⟨f, hf, rfl⟩, by simp⟩

theorem laurentAdjoinWithVariable_fg {A : Subalgebra k K} (hA : A.FG) (m₁ m₂ : K) (r : ℕ) (T : K') : (laurentAdjoinWithVariable A m₁ m₂ r T).FG := by
  classical
  unfold laurentAdjoinWithVariable
  rw [Algebra.adjoin_union, Algebra.adjoin_eq]
  refine (hA.map _).sup ⟨{radiusTorsorUnit m₁ m₂ r T, (radiusTorsorUnit m₁ m₂ r T)⁻¹, T}, ?_⟩
  simp

variable [FaithfulSMul k K]

theorem isHomogeneous_mapToExtensionField (hgr : GradingProperties k) {j : ℕ} {G : TorusGrading k K j} {G' : TorusGrading k K' (j + 1)} {T : K'}
    (hG' : G'.pc = extendedGradingPiece G T) {A : Subalgebra k K} (hA : G.IsHomogeneous A) : G'.IsHomogeneous (mapToExtensionField A) := by
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨s, c, hc, rfl⟩ := hgr.decomp hA ha
  rw [map_sum]
  refine Submodule.sum_mem _ (fun l _ => ?_)
  apply Submodule.mem_iSup_of_mem (Fin.snoc l 0)
  refine Submodule.mem_inf.2 ⟨?_, ⟨c l, (hc l).2, rfl⟩⟩
  rw [hG']
  have h := pow_mul_algebraMap_mem_extendedGradingPiece (T := T) 0 (hc l).1
  simpa using h

theorem isCoveredByHomogeneousCharts_radiusTorsorOfIdeals (hb : ChartAxioms k) (hgr : GradingProperties k) (hnf : NormalizationFinite k) (hni : NormalizationInvariant k) {j : ℕ} {F : EquivariantBoundaryVariety k K j}
    {W V' : PointSpace k K} {N D : IdealSheaf k K} {r : ℕ} (hH : RadiusTorsorHypotheses F W V' N D r) {T : K'}
    (hTK : IntermediateField.adjoin K {T} = ⊤) {G' : TorusGrading k K' (j + 1)} (hG' : G'.pc = extendedGradingPiece F.G T) :
    G'.IsCoveredByHomogeneousCharts (radiusTorsorOfIdeals F.G V' N D r T) := by
  have : FaithfulSMul k K' := faithfulSMul_of_faithfulSMul (k := k) (K := K) (K' := K')
  intro R' hR'
  obtain ⟨-, -, -, -, hr, -, -, -, -, hND, hMono⟩ := id hH
  obtain ⟨A, m₁, m₂, hD, hRA⟩ := hR'
  obtain ⟨h₁, h₂, -, -⟩ := ne_zero_and_div_mem_of_isRadiusTorsorChartData hMono hND hD (hb.top hD.1.2.1)
  have hq : m₁ / m₂ ∈ A := hb.mem_local.2 (fun R hR => (ne_zero_and_div_mem_of_isRadiusTorsorChartData hMono hND hD hR).2.2.1)
  obtain ⟨d₁, hd₁⟩ := hD.2.2.2.2.2.1
  obtain ⟨d₂, hd₂⟩ := hD.2.2.2.2.2.2.1
  have hu : IsHomogeneous G' (radiusTorsorUnit m₁ m₂ r T) := by
    refine ⟨Fin.snoc (d₂ + -d₁) (r : ℤ), ?_⟩
    rw [hG']
    have h := pow_mul_algebraMap_mem_extendedGradingPiece (T := T) r (F.G.mul _ _ _ _ hd₂ (F.G.inv _ _ hd₁))
    unfold radiusTorsorUnit
    rw [div_eq_mul_inv, mul_comm]
    exact h
  have hui : IsHomogeneous G' (radiusTorsorUnit m₁ m₂ r T)⁻¹ := by
    obtain ⟨l, hl⟩ := hu; exact ⟨-l, G'.inv _ _ hl⟩
  have hT : IsHomogeneous G' T := by
    refine ⟨Fin.snoc 0 ((1 : ℕ) : ℤ), ?_⟩
    rw [hG']
    have h := pow_mul_algebraMap_mem_extendedGradingPiece (T := T) 1 F.G.one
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
  exact ⟨radiusTorsorChart A m₁ m₂ r T, isNormalAffineChart_radiusTorsorChart hnf hD.1 h₁ h₂ hr hq hTK, hinv, hRA,
    fun R'' h => ⟨A, m₁, m₂, hD, h⟩⟩
end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsor
