import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.RegularInvariantOpenPowMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.TorsorBlowupDescent.LevelIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.CubeChartConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionConditions
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CubeSlices
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.SubfieldRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricClosingProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.RadiusTorsorBoundaryPrincipal
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.SideLevelIdeal.CubeStableModel
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LevelUnitLocus Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PrincipalPullbackProducts Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness
  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.HomogeneousCubeCharts
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {m : ℕ}

structure CubeProperties (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (t : Fin m → k) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K) (T : CubeTower B.F) (i : ℕ)
    (a b : StableRationalIdeal V t B T i) (sU : CubeStableModel V t B T i) (Ut : PointSpace k (T.Kf i)) : Prop where
  model : (T.X' (i+1)).F.IsBlowupModel (normalizedBlowup (T.X' (i+1)).F.X (pullToExtension (T.X' i).F.X sU.1))
  upQ : (T.X' (i+1)).F.IsAdmissibleIdeal (T.X' (i+1)).F.X (pullToExtension (T.X' i).F.X sU.1)
  op : IsOpenSubspace (cube Ut (pullback (T.X' i).F.X (T.X' i).F.π) 1 (T.μ i))
    (normalizedBlowup (T.X' (i+1)).F.X (pullToExtension (T.X' i).F.X sU.1))
  ne : (cube Ut (pullback (T.X' i).F.X (T.X' i).F.π) 1 (T.μ i)).Nonempty
  inv : (T.X' (i+1)).F.G.IsCoveredByHomogeneousCharts (cube Ut (pullback (T.X' i).F.X (T.X' i).F.π) 1 (T.μ i))
  good : ∀ R' ∈ cube Ut (pullback (T.X' i).F.X (T.X' i).F.π) 1 (T.μ i),
    IsLogRegular (pullback (T.X' (i+1)).F.X (T.X' (i+1)).F.π) R' ∧ IsPrincipalAt (pullback (T.X' (i+1)).F.X (T.X' (i+1)).F.π) R' ∧
    IsMonomialIdealAt (pullback (T.X' (i+1)).F.X (T.X' (i+1)).F.π) (pullback (T.X' (i+1)).F.X (T.X' (i+1)).F.π) R'
  eqv : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsEquivariant V t (some B.N) (T.X' (i+1)) (cube Ut (pullback (T.X' i).F.X (T.X' i).F.π) 1 (T.μ i))
  cen : ∀ (u : CubeNormSphere T (i+1)) (R : Subalgebra k (T.Kf i)), R ∈ Ut → (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.restrictToSubfield (K := T.Kf i) u.1).IsCentredAt R →
    ∃ R' ∈ cube Ut (pullback (T.X' i).F.X (T.X' i).F.π) 1 (T.μ i), u.1.IsCentredAt R'
  lev : IsCoherentIdeal (cube Ut (pullback (T.X' i).F.X (T.X' i).F.π) 1 (T.μ i)) (Slices.levelIdeal (T.X' i).F (rationalPowerRatio a b) (T.μ i)) ∧
    ∀ R' ∈ cube Ut (pullback (T.X' i).F.X (T.X' i).F.π) 1 (T.μ i),
      IsMonomialIdealAt (pullback (T.X' (i+1)).F.X (T.X' (i+1)).F.π) (Slices.levelIdeal (T.X' i).F (rationalPowerRatio a b) (T.μ i)) R'
  above : ∀ R' ∈ cube Ut (pullback (T.X' i).F.X (T.X' i).F.π) 1 (T.μ i), ∀ S : Subalgebra k (T.Kf (i+1)), IsLocalSubalgebra S →
    Dominates S R' → IsLocalSubalgebra (comapBase (K := T.Kf i) S) ∧ ∃ R₀ ∈ (T.X' (i+1)).F.X, Dominates S R₀ ∧
      IsLocalSubalgebra (comapBase (K := T.Kf i) R₀) ∧ ∃ R₃ ∈ Ut, Dominates (comapBase (K := T.Kf i) S) R₃ ∧
      ∃ R₁ ∈ (T.X' i).F.X, Dominates (comapBase (K := T.Kf i) R₀) R₁ ∧ Dominates R₃ R₁ ∧ IsLocalSubalgebra R₃

theorem cubeProperties_of_isRegularInvariantOpenOfModel [FaithfulSMul k K] [IsLocalRing k] {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ} {e : ℕ}
    {s : Fin e → k} {φ : k →+* k} {V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {t : Fin m → k} {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} {T : CubeTower B.F}
    (H : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogBlowupEquivariance.EquivarianceFromGeometry.GeometricInputs k t) (hFO : FrameOfHomogeneousOpen k) (hCV : ToricExtensionIsVariety k) (hCOv : ToricExtensionDominatesUnique k) (hCG : ToricExtensionGradingExists k) (hCN : ToricExtensionBlowupComm k)
    (hCG2 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.LogRegularOfCube k t) (hEquivClosedMonomialBlowup : EquivariantClosedUnderOpenAndMonomialBlowupOverBase k) (hCL : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Slices.ExistsCubeLiftWithNorm k) (hk : FrobeniusLiftBase k p κ red s t φ)
    (hV : IsGoodPerfectValuation k p κ t V B) (hB : IsAdmissibleBase k p t B) (hG : BaseGermAxioms V t B T) {i : ℕ} (a b : StableRationalIdeal V t B T i) (sU : CubeStableModel V t B T i)
    (Ut : PointSpace k (T.Kf i)) (hU : InvariantMonomialIdeal.IsRegularInvariantOpenOfModel (T.X' i).F sU.1 Ut)
    (hmono : ∀ R ∈ Ut, (∃ m₁ ∈ boundaryMonoid (pullback (T.X' i).F.X (T.X' i).F.π) R,
        pullback (T.X' i).F.X (idealPow a.J b.D) R = spanIn R {m₁}) ∧
      ∃ m₂ ∈ boundaryMonoid (pullback (T.X' i).F.X (T.X' i).F.π) R, pullback (T.X' i).F.X (idealPow b.J a.D) R = spanIn R {m₂})
    (w0 : CubeNormSphere T i) (R0 : Subalgebra k (T.Kf i)) (hR0 : R0 ∈ Ut) (hc0 : w0.1.IsCentredAt R0) :
    CubeProperties V t B T i a b sU Ut := by
  have := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.DescentUnitLocus.faithfulSMul_field T i
  have := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.DescentUnitLocus.faithfulSMul_field T (i+1)
  obtain ⟨htr, hadj, hX1, hπ1, -, hG1, hμ1⟩ := T.isCubeOf i
  have hsUQ : (T.X' i).F.IsAdmissibleIdeal (T.X' i).F.X sU.1 := ⟨sU.2.1, sU.2.2.1, sU.2.2.2.1⟩
  have hupS : IsStableOnCube V t B T (i+1) (pullToExtension (T.X' i).F.X sU.1) := hG.stab_pull i _ sU.2
  have hupQ : (T.X' (i+1)).F.IsAdmissibleIdeal (T.X' (i+1)).F.X (pullToExtension (T.X' i).F.X sU.1) := ⟨hupS.1, hupS.2.1, hupS.2.2.1⟩
  have hW1 : (T.X' (i+1)).F.IsBlowupModel (normalizedBlowup (T.X' (i+1)).F.X (pullToExtension (T.X' i).F.X sU.1)) := ⟨_, hupQ, rfl⟩
  have hW1v := (H.model.var hW1).1
  have hWs : (T.X' i).F.IsBlowupModel (normalizedBlowup (T.X' i).F.X sU.1) := ⟨sU.1, hsUQ, rfl⟩
  have hWv := (H.model.var hWs).1
  have hCW : normalizedBlowup (T.X' (i+1)).F.X (pullToExtension (T.X' i).F.X sU.1) =
      cube (normalizedBlowup (T.X' i).F.X sU.1) (pullback (T.X' i).F.X (T.X' i).F.π) 1 (T.μ i) := by
    rw [hX1]; exact hCN (T.Kf i) i (T.X' i).F 1 one_pos (T.Kf (i+1)) (T.μ i) htr hadj sU.1 hsUQ
  obtain ⟨hOW, hiff, hCuo, hCuinv⟩ := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.HomogeneousCubeCharts.cube_isOpenSubspace_and_isCoveredByHomogeneousCharts H.var H.model hFO hCV hCOv hCG (T.X' i).F (T.μ i)
    (T.X' (i+1)).F.G hG1 hμ1 htr hadj hsUQ hU.2.1 hU.2.2.1 hU.2.2.2.1
  have hCuo' : IsOpenSubspace (cube Ut (pullback (T.X' i).F.X (T.X' i).F.π) 1 (T.μ i))
      (normalizedBlowup (T.X' (i+1)).F.X (pullToExtension (T.X' i).F.X sU.1)) := by rw [hCW]; exact hCuo
  have hsnc : ∀ R ∈ B.F.X, IsPrincipalAt B.F.π R := fun R hR => (B.snc R hR).2
  have hcen : ∀ (u : CubeNormSphere T (i+1)) (R : Subalgebra k (T.Kf i)), R ∈ Ut → (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.restrictToSubfield (K := T.Kf i) u.1).IsCentredAt R →
      ∃ R' ∈ cube Ut (pullback (T.X' i).F.X (T.X' i).F.π) 1 (T.μ i), u.1.IsCentredAt R' := by
    intro u R hRU c
    obtain ⟨R', ⟨hR'W, cR'⟩, -⟩ := H.model.centre hW1 u.2.1
    rw [hCW] at hR'W
    obtain ⟨-, R₁, hR₁, hd, -⟩ := hOW R' hR'W
    have c1 := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SliceLifting.isCenteredAt_of_dominates (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.restrictToSubfield (K := T.Kf i) u.1) _ _ (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SliceLifting.isCenteredAt_comapBase_restrictToSubfield (K := T.Kf i) u.1 R' cR') hd
    have e : R₁ = R := H.valuation_point.cen_uniq hWv hR₁ (hU.2.1.1 hRU) c1 c
    subst e
    exact ⟨R', (hiff R').2 ⟨hR'W, R₁, hRU, hd⟩, cR'⟩
  have hne : (cube Ut (pullback (T.X' i).F.X (T.X' i).F.π) 1 (T.μ i)).Nonempty := by
    obtain ⟨w', hw'L, hres, -⟩ := hCL (T.Kf i) (T.Kf (i+1)) i (T.X' i).F 1 (T.μ i) (T.X' (i+1)).F one_pos
      (T.isCubeOf i) w0.1 w0.2 1 (by simp) le_rfl
    have e := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SliceLifting.restrictToSubfield_eq_of_restrictsTo (K := T.Kf i) w' w0.1 hres
    obtain ⟨R', hR', -⟩ := hcen ⟨w', hw'L⟩ R0 hR0 (by rw [e]; exact hc0)
    exact ⟨R', hR'⟩
  have hCuCu : IsOpenSubspace (cube Ut (pullback (T.X' i).F.X (T.X' i).F.π) 1 (T.μ i))
      (cube Ut (pullback (T.X' i).F.X (T.X' i).F.π) 1 (T.μ i)) := ⟨subset_rfl, hCuo.2⟩
  have hOvCu : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver (cube Ut (pullback (T.X' i).F.X (T.X' i).F.π) 1 (T.μ i)) (T.X' (i+1)).F.X :=
    fun R h => exists_dominates_mem_space_of_isBlowupModel H.model hW1 (hCuo'.1 h)
  have habove : ∀ R' ∈ cube Ut (pullback (T.X' i).F.X (T.X' i).F.π) 1 (T.μ i), ∀ S : Subalgebra k (T.Kf (i+1)),
      IsLocalSubalgebra S → Dominates S R' → IsLocalSubalgebra (comapBase (K := T.Kf i) S) ∧ ∃ R₀ ∈ (T.X' (i+1)).F.X, Dominates S R₀ ∧
        IsLocalSubalgebra (comapBase (K := T.Kf i) R₀) ∧ ∃ R₃ ∈ Ut, Dominates (comapBase (K := T.Kf i) S) R₃ ∧
        ∃ R₁ ∈ (T.X' i).F.X, Dominates (comapBase (K := T.Kf i) R₀) R₁ ∧ Dominates R₃ R₁ ∧ IsLocalSubalgebra R₃ := by
    intro R' hR' S hS hSd
    obtain ⟨-, R₃, hR₃, hd3⟩ := (hiff R').1 hR'
    have hlS := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.isLocalSubalgebra_comapBase (K := T.Kf i) hS
    obtain ⟨R₀, hR₀, hd0⟩ := exists_dominates_mem_space_of_isBlowupModel H.model hW1 (hCuo'.1 hR')
    obtain ⟨hloc0, R₁, hR₁, hd1, -⟩ := hCOv (T.Kf i) i (T.X' i).F 1 one_pos (T.Kf (i+1)) (T.μ i) htr hadj R₀
      (by rw [← hX1]; exact hR₀)
    have hS0 : Dominates S R₀ := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.HomogeneousCubeCharts.dominates_trans hSd hd0
    have hdS3 : Dominates (comapBase (K := T.Kf i) S) R₃ :=
      Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.HomogeneousCubeCharts.dominates_trans (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.dominates_comapBase (K := T.Kf i) hSd) hd3
    obtain ⟨R₁', hR₁', hd31⟩ := exists_dominates_mem_space_of_isBlowupModel H.model hWs (hU.2.1.1 hR₃)
    have e : R₁' = R₁ := H.var.dom_eq (T.X' i).F.var hR₁' hR₁ hlS (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.HomogeneousCubeCharts.dominates_trans hdS3 hd31)
      (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.HomogeneousCubeCharts.dominates_trans (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.dominates_comapBase (K := T.Kf i) hS0) hd1)
    subst e
    exact ⟨hlS, R₀, hR₀, hS0, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.isLocalSubalgebra_comapBase (K := T.Kf i) hloc0, R₃, hR₃, hdS3, R₁', hR₁', hd1, hd31,
      isLocalRing_of_mem_isNormalVariety H.base hWv (hU.2.1.1 hR₃)⟩
  have hloc : ∀ R ∈ cube Ut (pullback (T.X' i).F.X (T.X' i).F.π) 1 (T.μ i), IsLocalSubalgebra R :=
    fun R h => isLocalRing_of_mem_isNormalVariety H.base hW1v (hCuo'.1 h)
  have hgood : ∀ R' ∈ cube Ut (pullback (T.X' i).F.X (T.X' i).F.π) 1 (T.μ i),
      IsLogRegular (pullback (T.X' (i+1)).F.X (T.X' (i+1)).F.π) R' ∧ IsPrincipalAt (pullback (T.X' (i+1)).F.X (T.X' (i+1)).F.π) R' ∧
      IsMonomialIdealAt (pullback (T.X' (i+1)).F.X (T.X' (i+1)).F.π) (pullback (T.X' (i+1)).F.X (T.X' (i+1)).F.π) R' := by
    intro R' hR'
    obtain ⟨-, R₃, hR₃, hd3⟩ := (hiff R').1 hR'
    have hg := hCG2 (T.Kf i) i (T.X' i).F (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PrincipalBoundaryIdeal.boundaryContainsParameters_frameOverBase H.base hB.2.1 (T.X' i)) 1 one_pos (T.Kf (i+1)) (T.μ i) htr hadj sU.1 hsUQ R₃ (hU.2.1.1 hR₃)
      (good_of_snc (hU.2.2.2.2 R₃ hR₃)) (hU.2.2.2.2 R₃ hR₃).2 R' (by rw [← hX1]; exact hCuo'.1 hR') hd3
    rw [← hX1, ← Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.HomogeneousCubeCharts.pullback_congr (fun R hR => hπ1 R hR)] at hg
    exact ⟨hg, pullback_boundaryIdeal_principal_monomial_of_isModel H.base H.var H.idls H.model hsnc (T.X' (i+1)) hW1 (hCuo'.1 hR')⟩
  have hGE := H.goodLoc K (T.Kf (i+1)) p O V κ red e m s t φ hk hV.1 hV.2.2.1 ⟨B.F, hB.1, hB.2.1, fun R hR => (B.snc R hR).2⟩ B.N (i+1)
    (T.X' (i+1)) ⟨B.N_pos, B.snc⟩ (hV.2.2.2.2 (i+1) (T.Kf (i+1)) (T.X' (i+1))) (pullToExtension (T.X' i).F.X sU.1) ⟨hupQ, hupS⟩
  have hGo : IsOpenSubspace (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.blowupLogRegularLocus (T.X' (i+1)).F (pullToExtension (T.X' i).F.X sU.1))
      (normalizedBlowup (T.X' (i+1)).F.X (pullToExtension (T.X' i).F.X sU.1)) := by
    have e : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.blowupLogRegularLocus (T.X' (i+1)).F (pullToExtension (T.X' i).F.X sU.1) =
        {R ∈ normalizedBlowup (T.X' (i+1)).F.X (pullToExtension (T.X' i).F.X sU.1) | IsLogRegularPrincipal (pullback (T.X' (i+1)).F.X (T.X' (i+1)).F.π) R} := by
      ext R
      exact ⟨fun h => ⟨h.1, h.2, (pullback_boundaryIdeal_principal_monomial_of_isModel H.base H.var H.idls H.model hsnc (T.X' (i+1)) hW1 h.1).1⟩,
        fun h => ⟨h.1, h.2.1⟩⟩
    rw [e]; exact H.goodPOpen (T.Kf (i+1)) (i+1) (T.X' (i+1)).F (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PrincipalBoundaryIdeal.boundaryContainsParameters_frameOverBase H.base hB.2.1 (T.X' (i+1))) _ hW1
  have heqv := (hEquivClosedMonomialBlowup K (T.Kf (i+1)) p O V κ red e m s t φ hk hV.1 hV.2.2.1 ⟨B.F, hB.1, hB.2.1, fun R hR => (B.snc R hR).2⟩ (some B.N) (i+1) (T.X' (i+1))
    ⟨B.N_pos, B.snc⟩ _ _ hW1 hGo hGE.1 hGE.2).1 _ ⟨fun R' h => ⟨hCuo'.1 h, (hgood R' h).1⟩, hCuo.2⟩ hCuinv
  have hlevEq : ∀ R ∈ cube Ut (pullback (T.X' i).F.X (T.X' i).F.π) 1 (T.μ i),
      Slices.levelIdeal (T.X' i).F (rationalPowerRatio a b) (T.μ i) R = pullback (T.X' (i+1)).F.X (levelIdeal a b) R := by
    intro R hR
    obtain ⟨hlS, R₀, hR₀, hSd, hl₀, -, -, -, R₁, hR₁, hd, -⟩ := habove R hR R (hloc R hR) ⟨le_rfl, subset_rfl⟩
    exact levelIdeal_eq_pullback_of_dominates H.var H.idls a b hR₀ (hloc R hR) hSd hlS hl₀ hR₁ hd
  have hlevI : IsCoherentIdeal (cube Ut (pullback (T.X' i).F.X (T.X' i).F.π) 1 (T.μ i)) (Slices.levelIdeal (T.X' i).F (rationalPowerRatio a b) (T.μ i)) :=
    Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.HomogeneousCubeCharts.isCoherentIdeal_congr (fun R hR => (hlevEq R hR).symm)
      (H.idls.pull_idl (T.X' (i+1)).F.var hCuCu hOvCu (isStable_levelIdeal hG a b).1).1
  have hlevM : ∀ R ∈ cube Ut (pullback (T.X' i).F.X (T.X' i).F.π) 1 (T.μ i),
      IsMonomialIdealAt (pullback (T.X' (i+1)).F.X (T.X' (i+1)).F.π) (Slices.levelIdeal (T.X' i).F (rationalPowerRatio a b) (T.μ i)) R := by
    intro R hR
    obtain ⟨hlS, R₀, hR₀, hSd, hl₀, R₃, hR₃, hdS3, R₁, hR₁, hd, hd31, hloc3⟩ :=
      habove R hR R (hloc R hR) ⟨le_rfl, subset_rfl⟩
    obtain ⟨⟨m₁, -, e₁⟩, m₂, -, e₂⟩ := hmono R₃ hR₃
    have pa := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.pullToExtension_eq_spanIn_singleton_of_pullback H.var H.idls (T.X' i).F.var hlS hR₁ hd31 hloc3 hdS3 e₁
    have pb := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.pullToExtension_eq_spanIn_singleton_of_pullback H.var H.idls (T.X' i).F.var hlS hR₁ hd31 hloc3 hdS3 e₂
    have hpu : ∀ J : IdealSheaf k (T.Kf i), pullback (T.X' (i+1)).F.X (pullToExtension (T.X' i).F.X J) R = pullToExtension (T.X' i).F.X J R :=
      fun J => Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.pullback_pullToExtension H.var H.idls (T.X' i).F.var (T.X' (i+1)).F.var hR₀ (hloc R hR) hSd hlS
        hl₀ hR₁ hd
    have sa := hG.stab_pull i _ (hG.stab_pow i a.J b.D a.hJ)
    have sb := hG.stab_pull i _ (hG.stab_pow i b.J a.D b.hJ)
    have sm := hG.stab_pow (i+1) _ (a.D * b.D) (hG.stab_mu i)
    have g1 := PrincipalAtCenter.mem_boundaryMonoid_of_pullback_eq_spanIn_singleton _ H.idls ⟨sa.1, sa.2.1, sa.2.2.1⟩ hR₀ (hloc R hR) hSd (by rw [hpu]; exact pa)
    have g2 := PrincipalAtCenter.mem_boundaryMonoid_of_pullback_eq_spanIn_singleton _ H.idls ⟨sb.1, sb.2.1, sb.2.2.1⟩ hR₀ (hloc R hR) hSd (by rw [hpu]; exact pb)
    have gμ := PrincipalAtCenter.mem_boundaryMonoid_of_pullback_eq_spanIn_singleton _ H.idls ⟨sm.1, sm.2.1, sm.2.2.1⟩ hR₀ (hloc R hR) hSd
      (by
        have e : idealPow (cubeVariableIdeal T i) (a.D * b.D) R₀ = spanIn R₀ {T.μ i ^ (a.D * b.D)} := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.HomogeneousCubeCharts.span_pow_eq_spanIn_pow_of_eq_spanIn_singleton rfl _
        rw [H.idls.pull_at (T.X' (i+1)).F.var hR₀ (hloc R hR) hSd, e, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TorusFrameDescent.spanIn_spanIn_of_le hSd.1])
    have gm := MonomialAtPoint.mul_mem_boundaryMonoid gμ g2
    show spanIn R ({f | ∃ y ∈ pullToExtension (T.X' i).F.X (idealPow b.J a.D) R, f = T.μ i ^ (a.D * b.D) * y} ∪
      pullToExtension (T.X' i).F.X (idealPow a.J b.D) R) = spanIn R (spanIn R ({f | ∃ y ∈ pullToExtension (T.X' i).F.X (idealPow b.J a.D) R,
        f = T.μ i ^ (a.D * b.D) * y} ∪ pullToExtension (T.X' i).F.X (idealPow a.J b.D) R) ∩
        boundaryMonoid (pullback (T.X' (i+1)).F.X (T.X' (i+1)).F.π) R)
    rw [pa, pb]
    apply Set.Subset.antisymm
    · apply Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.HomogeneousCubeCharts.spanIn_subset_of_subset_spanIn
      rintro f (⟨y, hy, rfl⟩ | hf)
      · obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hy
        have e : T.μ i ^ (a.D * b.D) * (r • algebraMap (T.Kf i) (T.Kf (i+1)) m₂) =
            r • (T.μ i ^ (a.D * b.D) * algebraMap (T.Kf i) (T.Kf (i+1)) m₂) := by
          show _ * ((r : T.Kf (i+1)) * _) = (r : T.Kf (i+1)) * _; ring
        rw [e]
        exact Submodule.smul_mem _ _ (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.HomogeneousCubeCharts.mem_spanIn_of_mem ⟨Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.HomogeneousCubeCharts.mem_spanIn_of_mem (Or.inl ⟨_, Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.HomogeneousCubeCharts.mem_spanIn_of_mem rfl, rfl⟩), gm⟩)
      · obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hf
        exact Submodule.smul_mem _ _ (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.HomogeneousCubeCharts.mem_spanIn_of_mem ⟨Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.HomogeneousCubeCharts.mem_spanIn_of_mem (Or.inr (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.HomogeneousCubeCharts.mem_spanIn_of_mem rfl)), g1⟩)
    · exact Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.HomogeneousCubeCharts.spanIn_subset_of_subset_spanIn fun x hx => hx.1
  exact ⟨hW1, hupQ, hCuo', hne, hCuinv, hgood, heqv, hcen, ⟨hlevI, hlevM⟩, habove⟩
end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EquivariantSlice.SideLevelIdeal.CubeStableModel
