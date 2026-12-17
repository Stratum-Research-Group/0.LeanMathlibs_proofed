import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.RegularLogBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.MutuallyBoundedCenters
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelAxioms
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.RegularLogBlowup
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.InvariantMonomialIdeal
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem normalizedBlowup_empty (J : IdealSheaf k K) : normalizedBlowup (∅ : PointSpace k K) J = ∅ := by
  ext R'; simp [normalizedBlowup]

theorem dominatesSpace_refl (Y : PointSpace k K) : DominatesSpace Y Y := fun R hR => ⟨R, hR, le_rfl, subset_rfl⟩

theorem dominatesSpace_trans {Y₁ Y₂ Y₃ : PointSpace k K} (h1 : DominatesSpace Y₁ Y₂) (h2 : DominatesSpace Y₂ Y₃) : DominatesSpace Y₁ Y₃ := fun R hR => by
  obtain ⟨R₂, hR₂, d1⟩ := h1 R hR
  obtain ⟨R₃, hR₃, d2⟩ := h2 R₂ hR₂
  exact ⟨R₃, hR₃, d2.1.trans d1.1, d2.2.trans d1.2⟩

theorem isLogBlowup_of_isRegularLogBlowup {j : ℕ} {F : EquivariantBoundaryVariety k K j} {V Y : PointSpace k K} (h : IsRegularLogBlowup F V Y) : IsLogBlowup F V Y := by
  obtain ⟨mm, hmm, e, -⟩ := h
  exact ⟨mm, hmm, e⟩
end

variable (k : Type u) [CommRing k]

theorem blowupOfInvariantOpenIsOpenInModel_of_modelProperties (hM : ModelProperties k) (hN : NormalizedBlowupProperties k) : BlowupOfInvariantOpenIsOpenInModel k := by
  intro K _ _ _ j F I V m hI hVo hne hinv hm
  have hW : F.IsBlowupModel (normalizedBlowup F.X I) := ⟨I, hI, rfl⟩
  obtain ⟨hJ', heq⟩ := hM.closeUp K j F (normalizedBlowup F.X I) V m hW hVo hne hinv hm
  obtain ⟨J'', d, hJ'', e, -⟩ := hM.blowupBlowup K j F I (extendByClosure V m) hI hJ'
  refine ⟨J'', hJ'', ?_⟩
  rw [e, hN.congr (fun R hR => (heq R hR).symm)]
  exact (hN.res (hM.var hW).1 hJ'.1 hVo).2

theorem isCoveredByHomogeneousCharts_normalizedBlowup (hNV : NormalizedBlowupIsVariety k) (hOV : OpenSubsetIsVariety k) {K : Type u} [Field K] [Algebra k K]
    [FaithfulSMul k K] {j : ℕ} {F : EquivariantBoundaryVariety k K j} {I : IdealSheaf k K} {V : PointSpace k K} {m : IdealSheaf k K}
    (hI : F.IsAdmissibleIdeal F.X I) (hVo : IsOpenSubspace V (normalizedBlowup F.X I)) (hinv : F.G.IsCoveredByHomogeneousCharts V) (hm : F.IsAdmissibleIdeal V m) :
    F.G.IsCoveredByHomogeneousCharts (normalizedBlowup V m) := by
  rcases V.eq_empty_or_nonempty with h | hne
  · subst h; rw [normalizedBlowup_empty]; intro R hR; simp at hR
  · have hWv := (hNV K j F F.X I F.var F.inv hI.1 hI.2.1).1
    have hVv := hOV K V (normalizedBlowup F.X I) hWv hVo hne
    exact (hNV K j F V m hVv hinv hm.1 hm.2.1).2.1

theorem blowupIntersectionIsCommonOpen_of_invariantInter (hNV : NormalizedBlowupIsVariety k) (hOV : OpenSubsetIsVariety k) (hII : InvariantInter k) : BlowupIntersectionIsCommonOpen k := by
  intro K _ _ _ j F I₁ I₂ V₁ V₂ m₁ m₂ hI₁ hV₁ hi₁ hm₁ hI₂ hV₂ hi₂ hm₂
  have h1 := isCoveredByHomogeneousCharts_normalizedBlowup k hNV hOV hI₁ hV₁ hi₁ hm₁
  have h2 := isCoveredByHomogeneousCharts_normalizedBlowup k hNV hOV hI₂ hV₂ hi₂ hm₂
  have h12 := hII K j F.G _ _ h1 h2
  refine ⟨⟨Set.inter_subset_left, fun R hR => ?_⟩, ⟨Set.inter_subset_right, fun R hR => ?_⟩, h12⟩
  · obtain ⟨A, hA, -, hRA, hAs⟩ := h12 R hR; exact ⟨A, hA, hRA, hAs⟩
  · obtain ⟨A, hA, -, hRA, hAs⟩ := h12 R hR; exact ⟨A, hA, hRA, hAs⟩

section
variable {k}
variable {K : Type u} [Field K] [Algebra k K] {j : ℕ} (F : EquivariantBoundaryVariety k K j) {m : ℕ}
  (Vs : Fin (m + 1) → PointSpace k K) (a b : Fin (m + 1) → IdealSheaf k K)

def IsStableBlowup (Y : PointSpace k K) (l : Fin (m + 1)) : Prop :=
  ∀ Y', IsRegularLogBlowup F (Vs 0) Y' → DominatesSpace Y' Y → ∃ Y'', IsRegularLogBlowup F (Vs l) Y'' ∧
    ∀ w ∈ F.normSphere, w ∈ F.tube (Vs 0) → w ∈ F.tube (Vs l) →
      (∃ R ∈ normalizedBlowup (Vs 0) (a l) ∩ normalizedBlowup (Vs l) (b l), w.IsCentredAt R) → ∃ R ∈ Y' ∩ Y'', w.IsCentredAt R

theorem isStableBlowup_of_dominatesSpace {Y Y' : PointSpace k K} {l : Fin (m + 1)} (h : IsStableBlowup F Vs a b Y l) (hd : DominatesSpace Y' Y) :
    IsStableBlowup F Vs a b Y' l := fun Y'' hr hd' => h Y'' hr (dominatesSpace_trans hd' hd)
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.RegularLogBlowup
