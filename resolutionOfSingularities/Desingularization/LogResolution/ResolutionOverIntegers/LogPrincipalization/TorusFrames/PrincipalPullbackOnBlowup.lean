import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.LevelConditions
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.PrincipalizingTower
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.DominatingIdealsOnTower
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ExtensionFields.ListProductPrincipalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LevelConditions
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isDominatedByMonomials_of_isSeenMonomiallyAt {j : ℕ} {F : EquivariantBoundaryVariety k K j} {I J : IdealSheaf k K} {w : LocalSeminorm k K} (h : IsSeenMonomiallyAt F I J w) : IsDominatedByMonomials F I J w := by
  obtain ⟨R, ⟨hR, hG⟩, hc, T, hT⟩ := h
  exact ⟨R, hR, hG, hc, T, hT⟩

theorem isOpenSubspace_empty (W : PointSpace k K) : IsOpenSubspace (∅ : PointSpace k K) W :=
  ⟨Set.empty_subset _, fun _ h => by simp at h⟩

theorem isCoveredByHomogeneousCharts_empty {j : ℕ} (G : TorusGrading k K j) : G.IsCoveredByHomogeneousCharts (∅ : PointSpace k K) := fun _ h => by simp at h

theorem isPrincipalAt_pullback_of_dominates (hI : IdealSheafProperties k) [FaithfulSMul k K] {X : PointSpace k K} (hX : IsNormalVariety X) {J : IdealSheaf k K}
    {RX R₀ R : Subalgebra k K} (hRX : RX ∈ X) (h0 : IsLocalSubalgebra R₀) (hd0 : Dominates R₀ RX) (hR : IsLocalSubalgebra R)
    (hd : Dominates R R₀) (hp : IsPrincipalAt (pullback X J) R₀) : IsPrincipalAt (pullback X J) R := by
  obtain ⟨g, hg⟩ := hp
  refine ⟨g, ?_⟩
  rw [hI.pull_at hX hRX hR (TorusFrameDescent.dominates_trans hd hd0)]
  rw [hI.pull_at hX hRX h0 hd0] at hg
  rw [← TorusFrameDescent.spanIn_spanIn_of_le hd.1, hg, TorusFrameDescent.spanIn_spanIn_of_le hd.1]

theorem isPrincipalAt_pullback_of_idealMul (hI : IdealSheafProperties k) [FaithfulSMul k K] {X : PointSpace k K} (hX : IsNormalVariety X) {a b : IdealSheaf k K}
    (ha : IsCoherentIdeal X a) (hb : IsCoherentIdeal X b) {RX R : Subalgebra k K} (hRX : RX ∈ X) (hR : IsLocalSubalgebra R) (hd : Dominates R RX)
    (hp : IsPrincipalAt (pullback X (idealMul a b)) R) : IsPrincipalAt (pullback X a) R ∧ IsPrincipalAt (pullback X b) R := by
  obtain ⟨g, hg⟩ := hp
  have hg0 := (MonomialBoundedness.mem_and_ne_zero_of_pullback_eq_spanIn_singleton hX (hI.ops ha hb).1 hRX hd hg).2
  rw [(hI.pull_ops hX hR ⟨RX, hRX, hd⟩).1] at hg
  obtain ⟨⟨x, -, hx⟩, ⟨y, -, hy⟩⟩ := ReductionToBase.IdealListProducts.pullback_principal_of_idealMul_eq_spanIn hR hg0 hg
  exact ⟨⟨x, hx⟩, ⟨y, hy⟩⟩

theorem exists_isBlowupModel_isOpenSubspace_normalizedBlowup (hN : NormalizedBlowupProperties k) (hM : ModelProperties k) [FaithfulSMul k K] {j : ℕ} {F : EquivariantBoundaryVariety k K j} {W D : PointSpace k K}
    {mm : IdealSheaf k K} (hW : F.IsBlowupModel W) (hD : IsOpenSubspace D W) (hne : D.Nonempty) (hinv : F.G.IsCoveredByHomogeneousCharts D)
    (hq : F.IsAdmissibleIdeal D mm) : ∃ W', F.IsBlowupModel W' ∧ IsOpenSubspace (normalizedBlowup D mm) W' := by
  have hcu := hM.closeUp K j F W D mm hW hD hne hinv hq
  have hres := hN.res (hM.var hW).1 hcu.1.1 hD
  have hcg : normalizedBlowup D (extendByClosure D mm) = normalizedBlowup D mm := hN.congr (fun R hR => hcu.2 R hR)
  exact ⟨_, hM.isModel_blowup hW hcu.1, hcg ▸ hres.2⟩

theorem exists_isCentredAt_normalizedBlowup_dominates (hV : VarietyProperties k) (hN : NormalizedBlowupProperties k) (hM : ModelProperties k) (hPt : ValuativePointProperties k) [FaithfulSMul k K] {j : ℕ}
    {F : EquivariantBoundaryVariety k K j} {W D : PointSpace k K} {mm : IdealSheaf k K} {w : LocalSeminorm k K} {R : Subalgebra k K} (hW : F.IsBlowupModel W)
    (hDW : IsOpenSubspace D W) (hinv : F.G.IsCoveredByHomogeneousCharts D) (hq : F.IsAdmissibleIdeal D mm) (hw : w ∈ F.tube F.X) (hR : R ∈ D)
    (hc : w.IsCentredAt R) : ∃ R' ∈ normalizedBlowup D mm, w.IsCentredAt R' ∧ Dominates R' R := by
  obtain ⟨R', hR', hc'⟩ := TorusFrameDescent.exists_isCentredAt_normalizedBlowup hN hM hW hDW hinv hq hw hR hc
  obtain ⟨R₁, hR₁, hd⟩ := TorusFrameDescent.exists_dominates_of_mem_normalizedBlowup hR'
  have hDv : IsNormalVariety D := hV.openVar K D W (hM.var hW).1 hDW ⟨R, hR⟩
  have e := hPt.cen_uniq hDv hR₁ hR (TorusFrameDescent.isCentredAt_of_dominates hc' hd) hc
  exact ⟨R', hR', hc', e ▸ hd⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LevelConditions
