import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CubeSliceGeometry
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CubeDescentConditions
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CommonCentersOfLogBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.FrameOfOpenConditions
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.GermBaseInvariance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.HomogeneousCubeCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {k : Type u} [CommRing k]

theorem isHomogeneous_of_piece_le {K' : Type u} [Field K'] [Algebra k K'] {j : ℕ} {G G' : TorusGrading k K' j} (h : ∀ m, G.pc m ≤ G'.pc m)
    {A : Subalgebra k K'} (hA : G.IsHomogeneous A) : G'.IsHomogeneous A :=
  hA.trans (iSup_mono fun l => inf_le_inf_right _ (h l))

theorem cube_isOpenSubspace_and_isCoveredByHomogeneousCharts (hV : VarietyProperties k) (hM : ModelProperties k) (hFO : FrameOfHomogeneousOpen k) (hCV : ToricExtensionIsVariety k) (hCOv : ToricExtensionDominatesUnique k)
    (hCG : ToricExtensionGradingExists k) {K K' : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra K K']
    [Algebra k K'] [IsScalarTower k K K'] {j : ℕ} (F : EquivariantBoundaryVariety k K j) (μ : K') (G₁ : TorusGrading k K' (j + 1))
    (hG₁ : ∀ l f, f ∈ F.G.pc l → algebraMap K K' f ∈ G₁.pc (Fin.snoc l 0)) (hμ : μ ∈ G₁.pc (Fin.snoc 0 1))
    (htr : Transcendental K μ) (hadj : IntermediateField.adjoin K {μ} = ⊤) {I : IdealSheaf k K} (hI : F.IsAdmissibleIdeal F.X I)
    {U : PointSpace k K} (hUo : IsOpenSubspace U (normalizedBlowup F.X I)) (hUne : U.Nonempty) (hUinv : F.G.IsCoveredByHomogeneousCharts U) :
    (∀ R' ∈ cube (normalizedBlowup F.X I) (pullback F.X F.π) 1 μ, IsLocalSubalgebra R' ∧ ∃ R ∈ normalizedBlowup F.X I,
      Dominates (comapBase (K := K) R') R ∧ ∀ R₁ ∈ normalizedBlowup F.X I, Dominates (comapBase (K := K) R') R₁ → R₁ = R) ∧
    (∀ R', R' ∈ cube U (pullback F.X F.π) 1 μ ↔
      R' ∈ cube (normalizedBlowup F.X I) (pullback F.X F.π) 1 μ ∧ ∃ R ∈ U, Dominates (comapBase (K := K) R') R) ∧
    IsOpenSubspace (cube U (pullback F.X F.π) 1 μ) (cube (normalizedBlowup F.X I) (pullback F.X F.π) 1 μ) ∧
    G₁.IsCoveredByHomogeneousCharts (cube U (pullback F.X F.π) 1 μ) := by
  have hW : F.IsBlowupModel (normalizedBlowup F.X I) := ⟨I, hI, rfl⟩
  obtain ⟨hWv, hWinv, -⟩ := hM.var hW
  obtain ⟨R₀, hR₀⟩ := hUne
  have hWW : IsOpenSubspace (normalizedBlowup F.X I) (normalizedBlowup F.X I) := ⟨subset_rfl, fun R hR => hV.pt hWv hR⟩
  obtain ⟨FW, hFWX, hFWG, hFWπ, -⟩ := hFO K j F (normalizedBlowup F.X I) (normalizedBlowup F.X I) hW hWW ⟨R₀, hUo.1 hR₀⟩ hWinv
  obtain ⟨FU, hFUX, hFUG, hFUπ, -⟩ := hFO K j F (normalizedBlowup F.X I) U hW hUo ⟨R₀, hR₀⟩ hUinv
  obtain ⟨G', hG'⟩ := hCG K j F.G K' μ htr hadj
  obtain ⟨-, -, hChW⟩ := hCV K j FW 1 one_pos K' μ G' htr hadj (by rw [hFWG]; exact hG')
  obtain ⟨-, -, hChU⟩ := hCV K j FU 1 one_pos K' μ G' htr hadj (by rw [hFUG]; exact hG')
  rw [hFWX, hFWπ] at hChW
  rw [hFUX, hFUπ] at hChU
  have hOW := hCOv K j FW 1 one_pos K' μ htr hadj
  have hOU := hCOv K j FU 1 one_pos K' μ htr hadj
  rw [hFWX, hFWπ] at hOW
  rw [hFUX, hFUπ] at hOU
  have hch : ∀ R ∈ U, ∃ A S, R ∈ spec A ∧ spec A ⊆ U ∧ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (toricExtensionChart A S 1 μ) ∧ G'.IsHomogeneous (toricExtensionChart A S 1 μ) ∧
      spec (toricExtensionChart A S 1 μ) = {R' | R' ∈ cube U (pullback F.X F.π) 1 μ ∧ mapToExtensionField A ≤ R'} ∧
      spec (toricExtensionChart A S 1 μ) = {R' | R' ∈ cube (normalizedBlowup F.X I) (pullback F.X F.π) 1 μ ∧ mapToExtensionField A ≤ R'} := by
    intro R hR
    obtain ⟨A, hA, hAi, hRA, hAU, S, hSA, hS0, hSπ⟩ := FU.πdeg0 R (by rw [hFUX]; exact hR)
    rw [hFUX] at hAU
    obtain ⟨hc1, hc2, hc3, -⟩ := hChU A S hA hAi hAU hSA hS0 (by rw [← hFUπ]; exact hSπ)
    obtain ⟨-, -, hc4, -⟩ := hChW A S hA (by rw [hFWG, ← hFUG]; exact hAi) (hAU.trans hUo.1) hSA
      (by rw [hFWG, ← hFUG]; exact hS0) (by rw [← hFUπ]; exact hSπ)
    exact ⟨A, S, hRA, hAU, hc1, hc2, hc3, hc4⟩
  have hup : ∀ {A R : Subalgebra k K} {R' : Subalgebra k K'}, R ∈ spec A → Dominates (comapBase (K := K) R') R →
      mapToExtensionField A ≤ R' := by
    intro A R R' hRA hd
    have hAR : A ≤ R := by
      obtain ⟨P, -, rfl⟩ := hRA
      intro x hx; exact Algebra.subset_adjoin (Or.inl hx)
    exact Subalgebra.map_le.2 (hAR.trans hd.1)
  have hiff : ∀ R', R' ∈ cube U (pullback F.X F.π) 1 μ ↔
      R' ∈ cube (normalizedBlowup F.X I) (pullback F.X F.π) 1 μ ∧ ∃ R ∈ U, Dominates (comapBase (K := K) R') R := by
    intro R'
    constructor
    · intro h
      obtain ⟨-, R, hR, hd, -⟩ := hOU R' h
      obtain ⟨A, S, hRA, -, -, -, e1, e2⟩ := hch R hR
      have : R' ∈ spec (toricExtensionChart A S 1 μ) := by rw [e1]; exact ⟨h, hup hRA hd⟩
      rw [e2] at this
      exact ⟨this.1, R, hR, hd⟩
    · rintro ⟨h, R, hR, hd⟩
      obtain ⟨A, S, hRA, -, -, -, e1, e2⟩ := hch R hR
      have : R' ∈ spec (toricExtensionChart A S 1 μ) := by rw [e2]; exact ⟨h, hup hRA hd⟩
      rw [e1] at this
      exact this.1
  have hchart : ∀ R' ∈ cube U (pullback F.X F.π) 1 μ, ∃ A', Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A' ∧ G'.IsHomogeneous A' ∧ R' ∈ spec A' ∧
      spec A' ⊆ cube U (pullback F.X F.π) 1 μ := by
    intro R' h
    obtain ⟨-, R, hR, hd, -⟩ := hOU R' h
    obtain ⟨A, S, hRA, -, hc1, hc2, e1, -⟩ := hch R hR
    refine ⟨_, hc1, hc2, by rw [e1]; exact ⟨h, hup hRA hd⟩, ?_⟩
    rw [e1]; exact fun x hx => hx.1
  have hle : ∀ m, G'.pc m ≤ G₁.pc m := fun m => by
    rw [hG']; exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.BaseRestriction.extendedGradingPiece_le F.G μ G₁ hG₁ hμ m
  refine ⟨hOW, hiff, ⟨fun R' h => ((hiff R').1 h).1, fun R' h => ?_⟩, fun R' h => ?_⟩
  · obtain ⟨A', hA', -, hR', hsub⟩ := hchart R' h
    exact ⟨A', hA', hR', hsub⟩
  · obtain ⟨A', hA', hA'i, hR', hsub⟩ := hchart R' h
    exact ⟨A', hA', isHomogeneous_of_piece_le hle hA'i, hR', hsub⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.HomogeneousCubeCharts
