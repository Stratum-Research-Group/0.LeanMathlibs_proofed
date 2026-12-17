import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StalkSpan
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GluedSumIdeal
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Set
universe u
variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K]

theorem isChartPoint_of_mem (hV : VarietyProperties Λ) {W : PointSpace Λ K} (hW : IsNormalVariety W) {R : Subalgebra Λ K} (hR : R ∈ W) : IsChartPoint R := by
  obtain ⟨A, hA, hRA, -⟩ := hV.pt hW hR
  exact ⟨A, hA, hRA⟩

theorem dominates_trans {A B C : Subalgebra Λ K} (h1 : Dominates A B) (h2 : Dominates B C) : Dominates A C :=
  ⟨le_trans h2.1 h1.1, fun _ hx => h1.2 (h2.2 hx)⟩

theorem dominates_of_isCentredAt (hP : ValuativePointProperties Λ) {X : PointSpace Λ K} (hX : IsNormalVariety X) {w : LocalSeminorm Λ K} {R0 S : Subalgebra Λ K}
    (hR0 : R0 ∈ X) (hc0 : w.IsCentredAt R0) (hcS : w.IsCentredAt S) (hS : ∃ R1 ∈ X, Dominates S R1) : Dominates S R0 := by
  obtain ⟨R1, hR1, hd⟩ := hS
  obtain rfl := hP.cen_uniq hX hR1 hR0 (EmptyNormSphere.isCentredAt_of_dominates hcS hd) hc0
  exact hd

theorem pullback_subset_of_dominates {X : PointSpace Λ K} {J : IdealSheaf Λ K} {S R : Subalgebra Λ K} (hd : Dominates R S) :
    pullback X J S ⊆ pullback X J R := by
  refine NormSphereGermAxioms.spanIn_subset_spanIn_of_le hd.1 ?_
  rintro f ⟨R0, hR0, hd0, hf⟩
  exact NormSphereGermAxioms.mem_pullback_of_dominates hR0 (dominates_trans hd hd0) hf

theorem idealNorm_le_of_pullback_subset (hP : ValuativePointProperties Λ) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) {J1 J2 : IdealSheaf Λ K} (hJ2 : ∀ R0 ∈ F.X, J2 R0 ⊆ R0)
    {w : LocalSeminorm Λ K} {R : Subalgebra Λ K} (hc : w.IsCentredAt R) (hRX : ∃ R0 ∈ F.X, Dominates R R0)
    (h : pullback F.X J1 R ⊆ pullback F.X J2 R) : idealNorm F.X J1 w ≤ idealNorm F.X J2 w := by
  obtain ⟨R0, hR0, hd⟩ := hRX
  refine Real.sSup_le (fun t ht => ?_) (EmptyNormSphere.idealNorm_nonneg _ _ _)
  obtain ⟨R1, hR1, hc1, f, hf, rfl⟩ := ht
  obtain rfl := hP.cen_uniq F.var hR1 hR0 hc1 (EmptyNormSphere.isCentredAt_of_dominates hc hd)
  exact EmptyNormSphere.toFun_le_idealNorm_of_mem_pullback F hJ2 hc (h (NormSphereGermAxioms.mem_pullback_of_dominates hR1 hd hf))

theorem exists_mem_normalizedBlowup_dominates_of_isPrincipalAt (hN2 : NormalizedBlowupCalculus Λ) {W : PointSpace Λ K} {I : IdealSheaf Λ K} (hW : IsNormalVariety W) (hI : IsCoherentIdeal W I)
    {R : Subalgebra Λ K} (hpt : IsChartPoint R) (hRW : ∃ R0 ∈ W, Dominates R R0) (hpr : IsPrincipalAt (pullback W I) R) :
    ∃ S ∈ normalizedBlowup W I, Dominates R S := by
  have h := (hN2.over_iff (W' := {R}) hW hI (fun R' h => by rw [mem_singleton_iff.1 h]; exact hpt)
    (fun R' h => by rw [mem_singleton_iff.1 h]; exact hRW)).1 (fun R' h => by rw [mem_singleton_iff.1 h]; exact hpr)
  exact h R rfl

theorem mem_normalizedBlowup_of_isPrincipalAt (hN2 : NormalizedBlowupCalculus Λ) (hP : ValuativePointProperties Λ) {X W2 : PointSpace Λ K} {r : IdealSheaf Λ K} (hX : IsNormalVariety X)
    (hr : IsCoherentIdeal X r) (hW2 : IsNormalVariety W2) {w : LocalSeminorm Λ K} {R : Subalgebra Λ K} (hR : R ∈ W2) (hpt : IsChartPoint R)
    (hc : w.IsCentredAt R) (hRX : ∃ R0 ∈ X, Dominates R R0) (hpr : IsPrincipalAt (pullback X r) R)
    (H : ∀ S ∈ normalizedBlowup X r, w.IsCentredAt S → Dominates R S → ∃ R2 ∈ W2, Dominates S R2) : R ∈ normalizedBlowup X r := by
  obtain ⟨S, hS, hRS⟩ := exists_mem_normalizedBlowup_dominates_of_isPrincipalAt hN2 hX hr hpt hRX hpr
  have hcS := EmptyNormSphere.isCentredAt_of_dominates hc hRS
  obtain ⟨R2, hR2, hSR2⟩ := H S hS hcS hRS
  obtain rfl : R = R2 := hP.cen_uniq hW2 hR hR2 hc (EmptyNormSphere.isCentredAt_of_dominates hcS hSR2)
  have : S = R := le_antisymm hRS.1 hSR2.1
  rw [← this]
  exact hS

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GluedSumIdeal
