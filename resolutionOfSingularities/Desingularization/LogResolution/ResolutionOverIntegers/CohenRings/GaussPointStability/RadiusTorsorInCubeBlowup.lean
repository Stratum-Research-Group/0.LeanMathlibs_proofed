import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryIdealPullback
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.OpenModelOfCube
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.TorusGrading
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.CubeDomination end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.CubeDomination

namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorModelIdeal end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorModelIdeal
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.DominatingBoundaryPullback end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.DominatingBoundaryPullback
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.CubeDomination Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorModelIdeal
universe u

namespace DominatingBoundaryPullback
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorModelIdeal
section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K'] [FaithfulSMul k K] [FaithfulSMul k K']
variable {j : ℕ} {F : EquivariantBoundaryVariety k K j}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.DominatingBoundaryPullback.pullback_boundaryIdeal_eq_of_dominates (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hv : VarietyProperties k) (hI : IdealSheafProperties k) (hCO : ToricExtensionDominatesUnique k) {c₀ : ℕ} (hc₀ : 0 < c₀)
    {T : K'} {F'' : EquivariantBoundaryVariety k K' (j + 1)} (hcube : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCubeFrame F c₀ T F'') {W : PointSpace k K} (hW : IsNormalVariety W)
    (hWX : ∀ R ∈ W, ∃ Rx ∈ F.X, Dominates R Rx) {Fp : EquivariantBoundaryVariety k K' (j + 1)}
    (hπp : ∀ Rt ∈ Fp.X, Fp.π Rt = pullToExtension W (pullback F.X F.π) Rt) (htr : ∀ Rt ∈ Fp.X, comapBase (K := K) Rt ∈ W)
    {R R₀ R₁ : Subalgebra k K'} (hl : IsLocalSubalgebra R) (hR₀ : R₀ ∈ Fp.X) (hd₀ : Dominates R R₀)
    (hR₁ : R₁ ∈ F''.X) (hd₁ : Dominates R R₁) :
    pullback Fp.X Fp.π R = pullback F''.X F''.π R := by
  have hR₁c : R₁ ∈ cube F.X F.π c₀ T := by rw [← hcube.2.2.1]; exact hR₁
  obtain ⟨-, Rx, hRx, hdx₁, -⟩ := hCO K j F c₀ hc₀ K' T hcube.1 hcube.2.1 R₁ hR₁c
  have hdx : Dominates (comapBase (K := K) R) Rx := dominates_trans (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorsorChart.dominates_comapBase hd₁) hdx₁
  rw [pullback_boundaryIdeal_eq_spanIn_image_of_torsor hb hv hI hW hWX hπp htr hl hR₀ hd₀ hRx hdx, pullback_boundaryIdeal_eq_spanIn_image_of_isCubeFrame hb hv hI hcube hl hR₁ hd₁ hRx hdx₁]
end
end DominatingBoundaryPullback

variable (k : Type u) [CommRing k] [IsLocalRing k]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.existsRadiusTorsorModelOfCube_of_radiusTorsorSubsetCubeBlowup (hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hv : VarietyProperties k) (hI : IdealSheafProperties k) (hN : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties k)
    (hN2 : NormalizedBlowupCalculus k) (hM : ModelProperties k) (hgr : GradingProperties k) (hk : KrullDomainProperty k) (hnf : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationFinite k) (hCO : ToricExtensionDominatesUnique k)
    (hRadiusTorsorFrame : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ExistsRadiusTorsorFrame k) (hTC : RadiusTorsorSubsetCubeBlowup k) : ExistsRadiusTorsorModelOfCube k := by
  intro K K' K'' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red e mt s t φ F₀ N l X' X'' Nn Dd r T Wp Vp c₀ H hc₀ hcube
  obtain ⟨-, -, -, -, -, -, -, hr, -, hNnQ, hDdQ, hWp, hVpo, hVpne, -, hVpu, -, -⟩ := H
  obtain ⟨J'', hJ''Q, rfl⟩ := hWp
  have hWpv : IsNormalVariety (normalizedBlowup X''.F.X J'') := (hM.var ⟨J'', hJ''Q, rfl⟩).1
  have trace : ∀ R ∈ Vp, IsLocalSubalgebra R ∧ IsNormal R ∧ ∃ R₁ ∈ X''.F.X, Dominates R R₁ ∧ ∃ m₁ m₂ : K',
      IsUnitIn R (algebraMap K' K'' (m₂ / m₁) * T ^ r) ∧ m₁ ≠ 0 ∧ m₂ ≠ 0 ∧ ∃ Rx ∈ X'.F.X,
      Dominates (comapBase (K := K') R) Rx ∧
      spanIn (comapBase (K := K') R) (torsorNumeratorIdeal X'.F Nn Dd (r * c₀) Rx) = spanIn (comapBase (K := K') R) {m₁} ∧
      spanIn (comapBase (K := K') R) (torsorDenominatorIdeal Nn Dd Rx) = spanIn (comapBase (K := K') R) {m₂} ∧
      ∃ RW ∈ normalizedBlowup X'.F.X (torsorModelIdeal X'.F Nn Dd (r * c₀)), Dominates (comapBase (K := K') R) RW := by
    intro R hR
    obtain ⟨hl, hn, -⟩ := isLocalSubalgebra_isNormal_isChartPoint_of_mem hb hv hWpv (hVpo.1 hR)
    obtain ⟨R₁, hR₁, hd₁⟩ := (normalizedBlowup_liesOver : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver (normalizedBlowup X''.F.X J'') X''.F.X) R (hVpo.1 hR)
    have hR₁c : R₁ ∈ cube X'.F.X X'.F.π c₀ T := by rw [← hcube.2.2.1]; exact hR₁
    obtain ⟨-, Rx, hRx, hdx₁, -⟩ := hCO K' l X'.F c₀ hc₀ K'' T hcube.1 hcube.2.1 R₁ hR₁c
    obtain ⟨m₁, m₂, h₁, h₂, hu⟩ := hVpu R hR
    obtain ⟨hdx, hm₁, hm₂, e₁, e₂, RW, hRW, hdW⟩ :=
      exists_mem_normalizedBlowup_dominates_comapBase hb hv hN hM hNnQ hDdQ hl hn hR₁c hd₁ hRx hdx₁ h₁ h₂ hu
    exact ⟨hl, hn, R₁, hR₁, hd₁, m₁, m₂, hu, hm₁, hm₂, Rx, hRx, hdx, e₁, e₂, RW, hRW, hdW⟩
  have hne : (normalizedBlowup X'.F.X (torsorModelIdeal X'.F Nn Dd (r * c₀))).Nonempty := by
    obtain ⟨R, hR⟩ := hVpne
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, RW, hRW, -⟩ := trace R hR
    exact ⟨RW, hRW⟩
  have hH := radiusTorsorHypotheses_normalizedBlowup_torsorModelIdeal X'.F Nn Dd (r * c₀) hb hv hI hN hM hNnQ hDdQ hr hne
  have hH' := hH
  obtain ⟨hWm, hWo, -, hinvW, -, hNi, hDi, hNinv, hDinv, hsub, hmono⟩ := hH'
  obtain ⟨F', hFX, hFπ, hFp, hpc, hTpc, hTDc⟩ :=
    hRadiusTorsorFrame K' l X'.F _ _ _ _ r hWm hWo hne hinvW hr hNi hDi hNinv hDinv hsub hmono K'' T hcube.1 hcube.2.1
  have hT : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsRadiusTorsorFrame X'.F (normalizedBlowup X'.F.X (torsorModelIdeal X'.F Nn Dd (r * c₀))) (pullback X'.F.X (torsorNumeratorIdeal X'.F Nn Dd (r * c₀)))
      (pullback X'.F.X (torsorDenominatorIdeal Nn Dd)) r T F' :=
    ⟨hcube.1, hcube.2.1, hFX, hFπ, hFp, hpc, hTpc, hTDc⟩
  have hGeq : F'.G = X''.F.G :=
    ExtendedTorusGrading.torusGrading_eq_of_extends_of_transcendental hpc hTpc hcube.2.2.2.2.2.1 hcube.2.2.2.2.2.2 hcube.1 hcube.2.1
  obtain ⟨It, hItQ, hsubIt⟩ := hTC K' K'' l X'.F _ _ _ _ r c₀ T X''.F hH hc₀ hcube
    (idealMul_pullback_subset_pullback_torsorNumeratorIdeal X'.F Nn Dd (r * c₀) hb hv hI hM hNnQ hDdQ)
  rw [← hFX] at hsubIt
  have hWmv : IsNormalVariety (normalizedBlowup X'.F.X (torsorModelIdeal X'.F Nn Dd (r * c₀))) := (hM.var hWm).1
  have hWtv : IsNormalVariety (normalizedBlowup X''.F.X It) := (hM.var ⟨It, hItQ, rfl⟩).1
  have hFv : IsNormalVariety F'.X := isNormalVariety_space hb hgr hM hk hnf hH hT
  have htr : ∀ Rt ∈ F'.X, comapBase (K := K') Rt ∈ normalizedBlowup X'.F.X (torsorModelIdeal X'.F Nn Dd (r * c₀)) := fun Rt h => by
    obtain ⟨-, -, -, -, -, -, h', -⟩ := exists_torsorChart_of_mem hb hk hnf hH hT h; exact h'
  have hWX : ∀ R ∈ normalizedBlowup X'.F.X (torsorModelIdeal X'.F Nn Dd (r * c₀)), ∃ Rx ∈ X'.F.X, Dominates R Rx := normalizedBlowup_liesOver
  have hovF : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver F'.X X''.F.X := fun R hR => normalizedBlowup_liesOver R (hsubIt hR)
  have pj := hI.pull_idl X''.F.var (NumeratorDenominatorIdeals.isOpenSubspace_self hv hFv) hovF hJ''Q.1
  have hinv'' : F'.G.IsCoveredByHomogeneousCharts X''.F.X := by rw [hGeq]; exact X''.F.inv
  have hJinv : F'.G.IsHomogeneousIdeal X''.F.X J'' := by rw [hGeq]; exact hJ''Q.2.1
  have hJp : F'.IsAdmissibleIdeal F'.X (pullback X''.F.X J'') := by
    refine ⟨pj.1, pj.2.2 F'.G hinv'' F'.inv hJinv, fun R hR => ?_⟩
    obtain ⟨R₁, hR₁, hd₁⟩ := (normalizedBlowup_liesOver : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver (normalizedBlowup X''.F.X It) X''.F.X) R (hsubIt hR)
    rw [DominatingBoundaryPullback.pullback_boundaryIdeal_eq_of_dominates hb hv hI hCO hc₀ hcube hWmv hWX hFπ htr (isLocalSubalgebra_isNormal_isChartPoint_of_mem hb hv hFv hR).1 hR (dominates_refl R) hR₁ hd₁]
    exact pj.2.1 X''.F.π (isCosupportedIn_boundaryIdeal_of_isAdmissibleIdeal hI hJ''Q) R hR
  have hVpInBlowup : ∀ R ∈ Vp, R ∈ normalizedBlowup F'.X (pullback X''.F.X J'') ∧ pullback F'.X F'.π R = pullback X''.F.X X''.F.π R := by
    intro R hR
    obtain ⟨hl, hn, R₁, hR₁, hd₁, m₁, m₂, hu, hm₁, hm₂, Rx, hRx, hdx, e₁, e₂, RW, hRW, hdW⟩ := trace R hR
    have hlW : IsLocalSubalgebra RW := (isLocalSubalgebra_isNormal_isChartPoint_of_mem hb hv hWmv hRW).1
    obtain ⟨Rx', hRx', hdx'⟩ := hWX RW hRW
    have ex : Rx' = Rx := hv.dom_eq X'.F.var hRx' hRx (CubeExtension.isLocalSubalgebra_comapBase hl) (dominates_trans hdW hdx') hdx
    subst ex
    have e₁' : spanIn (comapBase (K := K') R) (pullback X'.F.X (torsorNumeratorIdeal X'.F Nn Dd (r * c₀)) RW) =
        spanIn (comapBase (K := K') R) {m₁} := by
      rw [hI.pull_at X'.F.var hRx' hlW hdx', spanIn_spanIn_of_le hdW.1, e₁]
    have e₂' : spanIn (comapBase (K := K') R) (pullback X'.F.X (torsorDenominatorIdeal Nn Dd) RW) = spanIn (comapBase (K := K') R) {m₂} := by
      rw [hI.pull_at X'.F.var hRx' hlW hdx', spanIn_spanIn_of_le hdW.1, e₂]
    obtain ⟨R₀, hR₀, hd₀⟩ := exists_mem_radiusTorsorOfIdeals_dominates hb hv hI hgr hH hl hn hRW hdW hm₁ hm₂ e₁' e₂' hu
    rw [← hFX] at hR₀
    refine ⟨?_, DominatingBoundaryPullback.pullback_boundaryIdeal_eq_of_dominates hb hv hI hCO hc₀ hcube hWmv hWX hFπ htr hl hR₀ hd₀ hR₁ hd₁⟩
    have hR₀t := hsubIt hR₀
    have hpr : IsPrincipalAt (pullback X''.F.X It) R := by
      refine (hN2.over_iff (W' := {R}) X''.F.var hItQ.1 (fun R' hR' => ?_) ?_).2 ?_ R rfl
      · rw [Set.mem_singleton_iff.1 hR']; exact (isLocalSubalgebra_isNormal_isChartPoint_of_mem hb hv hWpv (hVpo.1 hR)).2.2
      · intro R' hR'; rw [Set.mem_singleton_iff.1 hR']; exact ⟨R₁, hR₁, hd₁⟩
      · intro R' hR'; rw [Set.mem_singleton_iff.1 hR']; exact ⟨R₀, hR₀t, hd₀⟩
    have hidl : IsCoherentIdeal (normalizedBlowup X''.F.X J'') (pullback X''.F.X It) :=
      (hI.pull_idl X''.F.var (NumeratorDenominatorIdeals.isOpenSubspace_self hv hWpv) normalizedBlowup_liesOver hItQ.1).1
    have h1 : R ∈ normalizedBlowup (normalizedBlowup X''.F.X J'') (pullback X''.F.X It) := (hN.of_princ hWpv hidl (hVpo.1 hR)).2 hpr
    have m1 := hN2.mul X''.F.var hJ''Q.1 hItQ.1
    have m2 := (hN2.mul X''.F.var hItQ.1 hJ''Q.1).1
    have h2 : R ∈ normalizedBlowup (normalizedBlowup X''.F.X It) (pullback X''.F.X J'') := by
      rw [← m2, ← m1.2, m1.1]; exact h1
    obtain ⟨Rt, hRt, jj, hjj, hjj0, A, hA, hRA, hdt⟩ := h2
    have et : Rt = R₀ := hv.dom_eq hWtv hRt hR₀t hl hdt hd₀
    subst et
    exact ⟨Rt, hR₀, jj, hjj, hjj0, A, hA, hRA, hdt⟩
  refine ⟨_, _, _, _, F', pullback X''.F.X J'', hWm, hWo, hne, hinvW, ⟨hNi, hDi, hNinv, hDinv, hsub, hmono⟩, hT, hJp,
    ⟨fun R hR => (hVpInBlowup R hR).1, fun R hR => hVpo.2 R hR⟩, hGeq, fun R hR => (hVpInBlowup R hR).2⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
