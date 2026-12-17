import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorHomogeneousCharts
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.RadiusTorsorOpen
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.NormalizedBlowupImagePoint
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsor
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K'] [FaithfulSMul k K]

theorem isHomogeneous_mapToExtensionField (hgr : GradingProperties k) {j : ℕ} {G : TorusGrading k K j} {G' : TorusGrading k K' (j + 1)}
    (hK : ∀ l f, f ∈ G.pc l → algebraMap K K' f ∈ G'.pc (Fin.snoc l 0)) {A : Subalgebra k K} (hA : G.IsHomogeneous A) :
    G'.IsHomogeneous (mapToExtensionField A) := by
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨s, c, hc, rfl⟩ := hgr.decomp hA ha
  rw [map_sum]
  refine Submodule.sum_mem _ (fun l _ => ?_)
  apply Submodule.mem_iSup_of_mem (Fin.snoc l 0)
  exact Submodule.mem_inf.2 ⟨hK l _ (hc l).1, ⟨c l, (hc l).2, rfl⟩⟩

theorem isNormalAffineChart_and_isHomogeneous_radiusTorsorChart (hgr : GradingProperties k) (hnf : NormalizationFinite k) (hni : NormalizationInvariant k) {j : ℕ} {G : TorusGrading k K j}
    {G' : TorusGrading k K' (j + 1)} {T : K'}
    (hK : ∀ l f, f ∈ G.pc l → algebraMap K K' f ∈ G'.pc (Fin.snoc l 0)) (hT : T ∈ G'.pc (Fin.snoc 0 1))
    (hTK : IntermediateField.adjoin K {T} = ⊤) {A : Subalgebra k K} (hA : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) (hAi : G.IsHomogeneous A)
    {m₁ m₂ : K} (hd₁ : ∃ d, m₁ ∈ G.pc d) (hd₂ : ∃ d, m₂ ∈ G.pc d) {r : ℕ} (h₁ : m₁ ≠ 0) (h₂ : m₂ ≠ 0)
    (hr : 0 < r) (hq : m₁ / m₂ ∈ A) :
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (radiusTorsorChart A m₁ m₂ r T) ∧ G'.IsHomogeneous (radiusTorsorChart A m₁ m₂ r T) := by
  have : FaithfulSMul k K' := faithfulSMul_of_faithfulSMul (k := k) (K := K) (K' := K')
  obtain ⟨d₁, hd₁⟩ := hd₁
  obtain ⟨d₂, hd₂⟩ := hd₂
  have hu : IsHomogeneous G' (radiusTorsorUnit m₁ m₂ r T) := by
    refine ⟨Fin.snoc (d₂ + -d₁) (r : ℤ), ?_⟩
    have hm := hK _ _ (G.mul _ _ _ _ hd₂ (G.inv _ _ hd₁))
    have hTr : ∀ n : ℕ, T ^ n ∈ G'.pc (Fin.snoc 0 (n : ℤ)) := by
      intro n
      induction n with
      | zero =>
        have hz : (Fin.snoc (0 : Fin j → ℤ) ((0 : ℕ) : ℤ) : Fin (j + 1) → ℤ) = 0 := by
          ext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
        rw [hz, pow_zero]; exact G'.one
      | succ n ih =>
        have h := G'.mul _ _ _ _ ih hT
        have he : (Fin.snoc (0 : Fin j → ℤ) (n : ℤ) : Fin (j + 1) → ℤ) + Fin.snoc 0 1 =
            Fin.snoc 0 ((n + 1 : ℕ) : ℤ) := by
          ext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
        rw [he] at h; rwa [pow_succ]
    have hl : (Fin.snoc (d₂ + -d₁) 0 : Fin (j + 1) → ℤ) + Fin.snoc 0 (r : ℤ) = Fin.snoc (d₂ + -d₁) (r : ℤ) := by
      ext i; refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    have h := G'.mul _ _ _ _ hm (hTr r)
    rw [hl] at h
    unfold radiusTorsorUnit
    rw [div_eq_mul_inv]
    exact h
  have hui : IsHomogeneous G' (radiusTorsorUnit m₁ m₂ r T)⁻¹ := by
    obtain ⟨l, hl⟩ := hu; exact ⟨-l, G'.inv _ _ hl⟩
  have hBi : G'.IsHomogeneous (laurentAdjoinWithVariable A m₁ m₂ r T) := hgr.adjoin (isHomogeneous_mapToExtensionField hgr hK hAi) (by
    rintro x (hx | hx | hx)
    · rw [hx]; exact hu
    · rw [hx]; exact hui
    · rw [Set.mem_singleton_iff.1 hx]; exact ⟨_, hT⟩)
  have hfr : IsFractionField (laurentAdjoinWithVariable A m₁ m₂ r T) :=
    isFractionField_of_le hA.2.1 hTK (fun x hx => Algebra.subset_adjoin (Or.inl hx))
      (Algebra.subset_adjoin (Or.inr (Or.inr (Or.inr rfl))))
  have hinv := hni hBi (laurentAdjoinWithVariable_fg hA.1 m₁ m₂ r T) hfr
  rw [normalization_laurentAdjoinWithVariable h₁ h₂ hr hq] at hinv
  exact ⟨isNormalAffineChart_radiusTorsorChart hnf hA h₁ h₂ hr hq hTK, hinv⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.NormalizedBlowupImagePoint
