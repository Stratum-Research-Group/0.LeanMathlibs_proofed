import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.GeneratorIdealStability
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.BaseInvertibleBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.SchwarzClosedMove
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.BoundaryIdealStability
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereAxioms end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension

namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereGermAxioms end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereGermAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.PrincipalBoundaryGermAxioms end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.PrincipalBoundaryGermAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereAxioms
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereGermAxioms  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Set
open Classical
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {nb : ℕ} {tb : Fin nb → k} {F₀ : EquivariantBoundaryVariety k K 0} {N? : Option ℕ} {l : ℕ} {X' : FrameOverBase F₀ l K'}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms.isMove_closed_of_isMove_open {P Q : UntiltPoint V k K' tb} (hm : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsMove N? X' P Q true) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsMove N? X' P Q false := by
  obtain ⟨h1, h2, h3, h4⟩ := hm
  refine ⟨h1, h2, ?_, ?_⟩
  · cases N? with
    | none => exact h3
    | some N =>
      obtain ⟨c, j, j', τ, τ', a, b, s, hd⟩ := h3
      refine ⟨c, j, j', τ, τ', a, b, s, ?_⟩
      simp only [if_true, Bool.false_eq_true, if_false] at hd ⊢
      exact le_of_lt hd
  · intro i
    obtain ⟨vb, c, a, b, hc⟩ := h4 i
    refine ⟨vb, c, a, b, ?_⟩
    simp only [if_true, Bool.false_eq_true, if_false] at hc ⊢
    exact v_eq_one_of_v_sub_one_lt_one c hc
end

section
variable {k K' : Type u} [CommRing k] [Field K'] [Algebra k K'] [FaithfulSMul k K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {nb : ℕ} {tb : Fin nb → k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms.untiltIdealNorm_nonneg_and_le_one (ht : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointHasSeminorm k tb) (hp : ValuativePointProperties k) (hCy : UntiltFieldIsValued V) {W : PointSpace k K'} (hW : IsNormalVariety W) {J : IdealSheaf k K'}
    (hJ : IsCoherentIdeal W J) (P : UntiltPoint V k K' tb) (hc : ∃ R ∈ W, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R) : 0 ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm W J P ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm W J P ≤ 1 := by
  obtain ⟨w, hw⟩ := ht K' p O V hCy P
  obtain ⟨R, hR, hcR⟩ := hc
  rw [MoveCenter.untiltIdealNorm_eq_idealNorm hw]
  exact ⟨EmptyNormSphere.idealNorm_nonneg _ _ _,
    (hp.norm_ops hW hJ hJ ⟨R, hR, (MoveCenter.isCenter_iff_isCenteredAt hw R).1 hcR⟩).2.2.2.2.2.1⟩
end

section
variable (k : Type u) [CommRing k] [IsLocalRing k] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : k →+* κ) {eb nb : ℕ} (sb : Fin eb → k) (tb : Fin nb → k) (φ : k →+* k)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms.boundaryIdealIsStable : BoundaryIdealIsStable k p κ red sb tb φ := by
  intro hR K _ _ _ O _ _ _ V B T hV hB i
  have := hasBoundaryVariety_of_frobeniusLiftBase hR
  have := faithfulSMul_field T i
  have hCy : UntiltFieldIsValued V := hV.2.2.1
  have hAC : MonicPolynomialsHaveRoots V := hV.1
  set X' := T.X' i with hX'
  have hbase : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsBase B.F (some B.N) := ⟨B.N_pos, B.snc⟩
  refine ⟨X'.F.idl, X'.F.πinv, ?_, ?_⟩
  · intro R hR f hf
    rw [(HasBoundaryVarietyAxioms.idls (k := k)).pull_self X'.F.var X'.F.idl hR] at hf
    exact ⟨EmptyNormSphere.subset_of_isCoherentIdeal X'.F.var X'.F.idl hR hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩
  · have e : ∀ P : UntiltPoint V k (T.Kf i) tb, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm X'.F.X (pullToExtension B.F.X B.F.π) P = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm X'.F.X X'.F.π P := by
      intro P
      unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm
      congr 1
      ext x
      constructor
      · rintro ⟨R, hR, hc, f, hf, rfl⟩
        exact ⟨R, hR, hc, f, by rw [X'.piEq R hR]; exact hf, rfl⟩
      · rintro ⟨R, hR, hc, f, hf, rfl⟩
        exact ⟨R, hR, hc, f, by rw [← X'.piEq R hR]; exact hf, rfl⟩
    have key : ∀ P Q : UntiltPoint V k (T.Kf i) tb, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsMove (some B.N) X' P Q false → P ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube (V := V) (t := tb) X'.F X'.F.X →
        Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm X'.F.X X'.F.π Q ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm X'.F.X X'.F.π P := by
      intro P Q hm hP
      have h1 := SchwarzLemma.closedMoveIdealNormLe_of_chartAxioms k (HasBoundaryVarietyAxioms.base (k := k)) (HasBoundaryVarietyAxioms.var (k := k)) K (T.Kf i) p O V κ red eb nb sb tb φ hR hAC hCy
        (OrderReductionOnBalls.BaseBoundaryVariety.baseInvertibleBoundaryVariety hB) (some B.N) i X' hbase B.N B.F.π rfl B.F.idl P Q hm
      erw [e, e] at h1
      obtain ⟨h0, h1'⟩ := untiltIdealNorm_nonneg_and_le_one (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.untiltPointHasSeminorm k tb) (HasBoundaryVarietyAxioms.valuation_point (k := k)) hCy X'.F.var X'.F.idl P hP.2.2.1
      refine le_trans h1 (max_le le_rfl ?_)
      exact pow_le_of_le_one h0 h1' (by have := B.N_pos; omega)
    intro P hP Q hm
    have hm' := isMove_closed_of_isMove_open hm
    have hm'' := SchwarzLemma.closedMoveSymm_of_chartAxioms k (HasBoundaryVarietyAxioms.base (k := k)) (HasBoundaryVarietyAxioms.var (k := k)) K (T.Kf i) p O V κ red eb nb sb tb φ hR hAC hCy
      (OrderReductionOnBalls.BaseBoundaryVariety.baseInvertibleBoundaryVariety hB) (some B.N) i X' hbase B.N rfl P Q hm'
    exact le_antisymm (key P Q hm' hP) (key Q P hm'' hm.2.1)
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BaseGermAxioms
