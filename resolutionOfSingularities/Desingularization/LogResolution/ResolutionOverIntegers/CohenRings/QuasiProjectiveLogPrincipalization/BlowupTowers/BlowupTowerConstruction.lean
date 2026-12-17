import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.BlowupTowerExistence
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.RadiusHypothesisPersistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.DimAddPDegreeDescent
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.TowerExistence
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TowerBlowupStep end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TowerBlowupStep

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
universe u

namespace TowerInvariants
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.TowerBlowupStep

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) {m : ℕ} {t : Fin m → Λ} (om : UntiltPointRel Vp Λ K t)
variable (stab : PointSpace Λ K → IdealSheaf Λ K → Prop) (eqv : PointSpace Λ K → Prop)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TowerInvariants.windowHypotheses_congr {V : PointSpace Λ K} {T T' : IdealSheaf Λ K} {r₀ : ℕ} (h : ∀ R ∈ V, T R = T' R)
    (hw : WindowHypotheses (p := p) F eqv V T r₀) : WindowHypotheses (p := p) F eqv V T' r₀ := by
  obtain ⟨h1, h2, h3, h4, h5, ⟨hI, hInv, hm⟩, hr, h8⟩ := hw
  refine ⟨h1, h2, h3, h4, h5, ⟨?_, ?_, ?_⟩, ?_, h8⟩
  · intro A hA hAV
    obtain ⟨S, hS1, hS2, hS3, e⟩ := hI A hA hAV
    exact ⟨S, hS1, hS2, hS3, fun R hR => by rw [← h R (hAV hR)]; exact e R hR⟩
  · intro A hA hGA hAV
    obtain ⟨S, hS1, hS2, e⟩ := hInv A hA hGA hAV
    exact ⟨S, hS1, hS2, fun R hR => by rw [← h R (hAV hR)]; exact e R hR⟩
  · intro R hR
    obtain ⟨m, hm1, e⟩ := hm R hR
    exact ⟨m, hm1, by rw [← h R hR]; exact e⟩
  · intro R hR t ht
    exact hr R hR t (by rw [h R hR]; exact ht)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TowerInvariants.isNormalVariety_of_windowHypotheses (hV : VarietyProperties Λ) (hM : ModelProperties Λ) {V : PointSpace Λ K} {T : IdealSheaf Λ K} {r₀ : ℕ}
    (hw : WindowHypotheses (p := p) F eqv V T r₀) (hne : V.Nonempty) : IsNormalVariety V := by
  obtain ⟨W, hW, hVW⟩ := hw.1
  exact hV.openVar K V W (hM.var hW).1 hVW hne

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TowerInvariants.isOpenSubspace_normalizedBlowup_and_homogeneous (hV : VarietyProperties Λ) (hM : ModelProperties Λ) (hN : NormalizedBlowupProperties Λ) {U : PointSpace Λ K} {T I : IdealSheaf Λ K} {r₀ : ℕ}
    (hw : WindowHypotheses (p := p) F eqv U T r₀) (hI : IsCoherentIdeal U I) (hInv : F.G.IsHomogeneousIdeal U I) :
    IsOpenSubspace (normalizedBlowup U I) (normalizedBlowup U I) ∧ F.G.IsCoveredByHomogeneousCharts (normalizedBlowup U I) := by
  rcases U.eq_empty_or_nonempty with hU | hU
  · have e : normalizedBlowup U I = ∅ := by
      ext R
      simp only [Set.mem_empty_iff_false, iff_false]
      intro h
      obtain ⟨R₀, hR₀, -⟩ := exists_dominates_of_mem_normalizedBlowup h
      rw [hU] at hR₀
      exact hR₀
    rw [e]
    exact ⟨⟨subset_rfl, fun R h => by simp at h⟩, fun R h => by simp at h⟩
  · have hUv := isNormalVariety_of_windowHypotheses F eqv hV hM hw hU
    have hn := hN.var hUv hI
    exact ⟨⟨subset_rfl, fun R hR => hV.pt hn.1 hR⟩, hn.2.2.2 F.G hw.2.2.1 hInv⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TowerInvariants.pullback_pullback_eq_of_dominates (hV : VarietyProperties Λ) (hI : IdealSheafProperties Λ) (hM : ModelProperties Λ) {V U W' : PointSpace Λ K} {T T' X : IdealSheaf Λ K}
    {r₀ r₁ : ℕ} (hw0 : WindowHypotheses (p := p) F eqv V T r₀) (hw : WindowHypotheses (p := p) F eqv U T' r₁) (hov : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver U V)
    (hop : IsOpenSubspace W' W') (hdom : ∀ R ∈ W', ∃ R₁ ∈ U, Dominates R R₁) :
    ∀ R ∈ W', pullback U (pullback V X) R = pullback V X R := by
  intro R hR
  obtain ⟨R₁, hR₁, hd⟩ := hdom R hR
  obtain ⟨R₀, hR₀, -⟩ := hov R₁ hR₁
  exact hI.pull_pull (isNormalVariety_of_windowHypotheses F eqv hV hM hw0 ⟨R₀, hR₀⟩) (isNormalVariety_of_windowHypotheses F eqv hV hM hw ⟨R₁, hR₁⟩) hov
    (isLocalSubalgebra_of_isOpenSubspace hop hR) ⟨R₁, hR₁, hd⟩

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TowerInvariants.IsTowerInvariant (V : PointSpace Λ K) (T I₀ : IdealSheaf Λ K) (r₀ : ℕ) (U : PointSpace Λ K) : Prop :=
  WindowHypotheses (p := p) F eqv U (pullback V T) r₀ ∧ stab U (pullback V I₀) ∧ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver U V

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TowerInvariants.IsTowerStep (V U : PointSpace Λ K) (T I₀ I J : IdealSheaf Λ K) (D : ℕ) : Prop :=
  IsTowerLevel F om U (normalizedBlowup U I) (pullback V T) (pullback V I₀) I J D ∧ (∀ R ∈ normalizedBlowup U I, IsPrincipalAt (pullback U J) R) ∧
    ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F U, IsConstOnUnitBall F U U J P → IsConstOnUnitBall F U U I P

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TowerInvariants.isTowerInvariant_self (hV : VarietyProperties Λ) (hI : IdealSheafProperties Λ) (hM : ModelProperties Λ) (hStableOfEqOn : StableOfEqOn stab) {V : PointSpace Λ K}
    {T I₀ : IdealSheaf Λ K} {r₀ : ℕ} (hw0 : WindowHypotheses (p := p) F eqv V T r₀) (hs : stab V I₀) (hq : F.IsAdmissibleIdeal V I₀) :
    IsTowerInvariant (p := p) F stab eqv V T I₀ r₀ V := by
  refine ⟨?_, ?_, fun R hR => ⟨R, hR, le_rfl, fun _ h => h⟩⟩
  · exact windowHypotheses_congr F eqv (fun R hR =>
      (hI.pull_self (isNormalVariety_of_windowHypotheses F eqv hV hM hw0 ⟨R, hR⟩) hw0.2.2.2.2.2.1.1 hR).symm) hw0
  · exact hStableOfEqOn V I₀ (pullback V I₀) (fun R hR =>
      (hI.pull_self (isNormalVariety_of_windowHypotheses F eqv hV hM hw0 ⟨R, hR⟩) hq.1 hR).symm) hs

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TowerInvariants.exists_isTowerStep_isTowerInvariant_normalizedBlowup (hV : VarietyProperties Λ) (hI : IdealSheafProperties Λ) (hN : NormalizedBlowupProperties Λ) (hM : ModelProperties Λ) (h1 : RadiusHypothesisPersists F om eqv)
    (hAC : MonicPolynomialsHaveRoots Vp) (hWindowProps : WindowPropertiesWithoutLevelIdeals F om stab eqv) (hEK : EquivarianceIsPreserved F om eqv)
    (hSK : StablePullbackOnBlowupOpen F om stab eqv) (hStableOfEqOn : StableOfEqOn stab) {V : PointSpace Λ K} {T I₀ : IdealSheaf Λ K} {r₀ : ℕ}
    (hw0 : WindowHypotheses (p := p) F eqv V T r₀) (U : PointSpace Λ K) (hU : IsTowerInvariant (p := p) F stab eqv V T I₀ r₀ U) :
    ∃ b : IdealSheaf Λ K × IdealSheaf Λ K × ℕ, IsTowerStep F om V U T I₀ b.1 b.2.1 b.2.2 ∧
      IsTowerInvariant (p := p) F stab eqv V T I₀ r₀ (normalizedBlowup U b.1) := by
  obtain ⟨hw, hs, hov⟩ := hU
  obtain ⟨hW1, -, -, hW3p⟩ := hWindowProps hAC U (pullback V T) r₀ hw
  obtain ⟨D, J, hD, hJ, hJn⟩ := hW1 (pullback V I₀) hs
  obtain ⟨I, hIt, hIs, hIc⟩ := hW3p J hJ
  obtain ⟨hop, hinv⟩ := isOpenSubspace_normalizedBlowup_and_homogeneous F eqv hV hM hN hw hIt.1 hIt.2.1
  have hsnc : ∀ R ∈ normalizedBlowup U I, IsStrictNormalCrossingsPrincipal (frameBoundaryIdeal F) R := fun R hR => (hIs R hR).1
  have hdom : ∀ R ∈ normalizedBlowup U I, ∃ R₁ ∈ U, Dominates R R₁ := fun R hR => exists_dominates_of_mem_normalizedBlowup hR
  have pp : ∀ X : IdealSheaf Λ K, ∀ R ∈ normalizedBlowup U I, pullback U (pullback V X) R = pullback V X R := fun X =>
    pullback_pullback_eq_of_dominates F eqv hV hI hM hw0 hw hov hop hdom
  refine ⟨(I, J, D), ⟨⟨hIt, hop, hinv, hsnc, hD, hJ, hJn⟩, fun R hR => (hIs R hR).2, hIc⟩, ?_, ?_, ?_⟩
  · exact windowHypotheses_congr F eqv (pp T)
      (h1 hAC hEK U (normalizedBlowup U I) (pullback V T) I r₀ hw (Or.inl ⟨hIt, hop⟩) hinv hsnc)
  · exact hStableOfEqOn _ _ _ (pp I₀) (hSK U (normalizedBlowup U I) (pullback V T) I (pullback V I₀) r₀ hw hIt hop hs)
  · intro R hR
    obtain ⟨R₁, hR₁, hd⟩ := hdom R hR
    obtain ⟨R₀, hR₀, hd'⟩ := hov R₁ hR₁
    exact ⟨R₀, hR₀, NormalAffineChart.dominates_trans hd hd'⟩

end
end TowerInvariants

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) {m : ℕ} {t : Fin m → Λ} (om : UntiltPointRel Vp Λ K t)
variable (stab : PointSpace Λ K → IdealSheaf Λ K → Prop) (eqv : PointSpace Λ K → Prop)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.existsBlowupTower_of_radiusHypothesisPersists (hV : VarietyProperties Λ) (hI : IdealSheafProperties Λ) (hN : NormalizedBlowupProperties Λ) (hM : ModelProperties Λ) (h1 : RadiusHypothesisPersists F om eqv) :
    ExistsBlowupTowerOfStablePullback F om stab eqv := by
  intro hAC hWindowProps hEK hSK hStableOfEqOn V T I₀ r₀ L hw0 hs hq
  have hstep := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TowerInvariants.exists_isTowerStep_isTowerInvariant_normalizedBlowup F om stab eqv hV hI hN hM h1 hAC hWindowProps hEK hSK hStableOfEqOn (I₀ := I₀) hw0
  let nx : PointSpace Λ K → IdealSheaf Λ K × IdealSheaf Λ K × ℕ := TowerBlowupStep.choiceOrDefault hstep (fun _ => ∅, fun _ => ∅, 1)
  let Vs : ℕ → PointSpace Λ K := fun i => Nat.rec V (fun _ U => normalizedBlowup U (nx U).1) i
  have hVsS : ∀ i, Vs (i + 1) = normalizedBlowup (Vs i) (nx (Vs i)).1 := fun i => rfl
  have hinv : ∀ i, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TowerInvariants.IsTowerInvariant (p := p) F stab eqv V T I₀ r₀ (Vs i) := by
    intro i
    induction i with
    | zero => exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TowerInvariants.isTowerInvariant_self F stab eqv hV hI hM hStableOfEqOn hw0 hs hq
    | succ i ih => rw [hVsS]; exact (TowerBlowupStep.choiceOrDefault_spec hstep _ ih).2
  refine ⟨Vs, fun i => (nx (Vs i)).1, fun i => (nx (Vs i)).2.1, fun i => (nx (Vs i)).2.2, rfl,
    fun i _ => (hinv i).1, fun i _ => ?_⟩
  obtain ⟨hts, hpr, hc⟩ := (TowerBlowupStep.choiceOrDefault_spec hstep _ (hinv i)).1
  exact ⟨hts, hVsS i, hpr, hc⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.existsBlowupTower_of_chartAxioms_of_dimAddPDegreeDescends (hB : ChartAxioms Λ) (hV : VarietyProperties Λ) (hI : IdealSheafProperties Λ) (hN : NormalizedBlowupProperties Λ) (hM : ModelProperties Λ)
    (hδ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.DimAddPDegreeDescendsOnModels p F) :
    ExistsBlowupTowerOfStablePullback F om stab eqv :=
  existsBlowupTower_of_radiusHypothesisPersists F om stab eqv hV hI hN hM (radiusHypothesisPersists_of_chartAxioms F om eqv hB hV hI hN hM hδ)

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
