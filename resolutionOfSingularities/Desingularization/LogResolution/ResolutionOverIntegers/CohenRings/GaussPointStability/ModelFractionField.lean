import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.GaussPointLaurentMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.GaussPointExistenceHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ClosedMoveCenterLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.AdmissibleBoundaryStability
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.Modifications
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalizedBlowupCharts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.AwayIntegrality
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.OrderFunction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentSeminorm end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentSeminorm
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPointExistence end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPointExistence
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointLaurentModel
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (FrameOverBase IsBase)
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointLaurentModel.localSeminorm_pow (w : LocalSeminorm k K) {x : K} (hx : x ∈ w.R) : ∀ n : ℕ, w.v (x ^ n) = w.v x ^ n
  | 0 => by simp [w.one]
  | n + 1 => by rw [pow_succ, w.mul _ (pow_mem hx n) _ hx, localSeminorm_pow w hx n, pow_succ]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointLaurentModel.spanIn_subset_spanIn_of_le {R₀ R : Subalgebra k K} (hle : R₀ ≤ R) {S T : Set K} (h : S ⊆ spanIn R T) :
    spanIn R₀ S ⊆ spanIn R T := by
  intro x hx
  unfold spanIn at hx h ⊢
  induction hx using Submodule.span_induction with
  | mem x hx => exact h hx
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul r x _ hx => exact Submodule.smul_mem _ (⟨r, hle r.2⟩ : R) hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointLaurentModel.isNormal_away [FaithfulSMul k K] {R : Subalgebra k K} {g : K} (hRn : IsNormal R) (hgR : g ∈ R)
    (hg0 : g ≠ 0) : IsNormal (away R g) := by
  intro x hx
  obtain ⟨N, hN⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.exists_pow_mul_isIntegral_of_isIntegral_away hgR hg0 hx
  exact (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mem_away_iff hgR hg0).2 ⟨N, hRn _ hN⟩
end

section
variable {k K' : Type u} [CommRing k] [Field K'] [Algebra k K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {mt : ℕ} {t : Fin mt → k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointLaurentModel.isCenter_of_dominates {P : UntiltPoint V k K' t} {R R₁ : Subalgebra k K'} (hc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R) (hdom : Dominates R R₁) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R₁ := by
  refine ⟨le_trans hdom.1 hc.1, fun f hf => ⟨(hc.2 f (hdom.1 hf)).1, ?_, ?_⟩⟩
  · intro hlt hu
    exact (hc.2 f (hdom.1 hf)).2.mp hlt ⟨hdom.1 hu.1, hu.2.1, hdom.1 hu.2.2⟩
  · intro hnu
    exact (hc.2 f (hdom.1 hf)).2.mpr (hdom.2 ⟨hf, hnu⟩).2
end

variable (k : Type u) [CommRing k]

structure _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointLaurentModel.FractionFieldHypotheses : Prop where
  base : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k
  var : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties k
  toPt : ∀ (mt : ℕ) (t : Fin mt → k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointHasSeminorm k t
  ptf : ValuativePointProperties k
  model : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ModelProperties k

variable {k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointLaurentModel.modelLocalRingFractionOfRegular_of_hypotheses [IsLocalRing k] (H : FractionFieldHypotheses k) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointOnModel.ModelLocalRingFractionOfRegular k := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red e₀ mt s₀ t φ hB hac hCy F₀ N l X' hb hbig P hP W U hW hUW hUinv hEU
    Q hQ R hR hc f hf
  classical
  have hQt : Q ∈ untiltTube (V := V) X'.F X'.F.X := hQ.2.1
  have hQU : Q ∈ untiltTube (V := V) X'.F U := ⟨hQt.1, hQt.2.1, ⟨R, hR, hc⟩, hQt.2.2.2⟩
  have hWv : IsNormalVariety W := (H.model.var hW).1
  obtain ⟨J, hJq, rfl⟩ := hW
  have hXv : IsNormalVariety X'.F.X := X'.F.var
  obtain ⟨R₀, hR₀, j, hjJ, hj0, A, hAdef, hRA, hdom⟩ := hUW.1 hR
  obtain ⟨w, hw⟩ := H.toPt mt t K' p O V hCy Q
  have hc₀ : IsCenter Q R₀ := isCenter_of_dominates hc hdom
  have hJR₀ : J R₀ ⊆ R₀ := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealOfSpan.subset_of_isCoherentIdeal hXv hJq.1 hR₀
  have hjR₀ : j ∈ R₀ := hJR₀ hjJ
  have hjR : j ∈ R := hdom.1 hjR₀
  have hR₀n : IsNormal R₀ := NormalizedBlowupCalculus.isNormal_of_mem H.base H.var hXv hR₀
  have hAR : A ≤ R := NormalizedBlowupCalculus.le_of_mem_spec H.base hRA
  have hAaway : A ≤ away R₀ j := by
    rw [hAdef]
    exact NormalizedBlowupProperties.normalizedBlowupChart_le H.base (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.le_away R₀ j) (isNormal_away hR₀n hjR₀ hj0) fun x hx => by
      rw [div_eq_mul_inv]
      exact mul_mem (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.le_away R₀ j (hJR₀ hx)) (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.inv_mem_away R₀ j)
  have hgen : ∀ g ∈ J R₀, g / j ∈ R := fun g hg => hAR (by
    rw [hAdef]
    exact NormalizedBlowupProperties.le_normalization _ (Algebra.subset_adjoin (Or.inr ⟨g, hg, rfl⟩)))
  have huniq : ∀ R₁ ∈ X'.F.X, w.IsCentredAt R₁ → R₁ = R₀ := fun R₁ hR₁ hc₁ =>
    H.ptf.cen_uniq hXv hR₁ hR₀ hc₁ ((isCenter_iff_isCenteredAt hw).1 hc₀)
  have hmono : j ∈ boundaryMonoid (pullback X'.F.X X'.F.π) R := by
    refine ⟨hjR, hj0, ?_⟩
    refine ToricResolution.OrderLattice.spanIn_subset_radicalIn hjR ?_
    rintro f ⟨R₁, hR₁, hd, hf1⟩
    have e := huniq R₁ hR₁ ((isCenter_iff_isCenteredAt hw).1 (isCenter_of_dominates hc hd))
    have hf0 : f ∈ X'.F.π R₀ := e ▸ hf1
    have hfpull : f ∈ pullback X'.F.X X'.F.π R₀ :=
      Submodule.subset_span ⟨R₀, hR₀, ⟨le_rfl, fun _ h => h⟩, hf0⟩
    obtain ⟨hfR, n, hn⟩ := hJq.2.2 R₀ hR₀ hfpull
    refine ⟨hdom.1 hfR, n, spanIn_subset_spanIn_of_le hdom.1 (fun g hg => ?_) hn⟩
    rw [← div_mul_cancel₀ g hj0]
    exact Submodule.smul_mem _ (⟨g / j, hgen g hg⟩ : R) (Submodule.subset_span (Set.mem_singleton j))
  have hwR : w.R = Q.R := hw.1
  have hwt : w ∈ X'.F.tube X'.F.X :=
    ⟨by rw [hwR]; exact hQt.1, by rw [hwR]; exact hQt.2.1, R₀, hR₀, (isCenter_iff_isCenteredAt hw).1 hc₀⟩
  have hpos := H.model.pos (H.model.self X'.F).1 (NormalizedBlowupCalculus.isOpenSubspace_self H.var hXv) hJq.1 hJq.2.2 hwt
  have hjpos : 0 < w.v j := by
    rcases (w.nonneg j).lt_or_eq with h | h
    · exact h
    exfalso
    have hle : idealNorm X'.F.X J w ≤ 0 := by
      unfold idealNorm
      apply Real.sSup_nonpos
      rintro t' ⟨R₁, hR₁, hc₁, g, hg, rfl⟩
      have hg0 : g ∈ J R₀ := huniq R₁ hR₁ hc₁ ▸ hg
      have hRw : R ≤ w.R := by rw [hwR]; exact hc.1
      have h0 : w.v g = 0 := by
        rw [← div_mul_cancel₀ g hj0, w.mul _ (hRw (hgen g hg0)) _ (hRw hjR), ← h, mul_zero]
      exact h0.le
    linarith
  obtain ⟨q, hq, hRq⟩ := hRA
  have hfq : f ∈ localizationAt A q := hRq ▸ hf
  obtain ⟨α, β, hβ, hfab⟩ := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartLocalization.exists_mul_eq_of_mem_localizationAt A q hq hfq
  have hβU : IsUnitIn R (β : K') := hRq ▸ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartLocalization.isUnitIn_localizationAt A q hβ
  obtain ⟨n, hn⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mem_away_iff hjR₀ hj0).1 (hAaway α.2)
  obtain ⟨m, hm⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.mem_away_iff hjR₀ hj0).1 (hAaway β.2)
  have hval : ∀ (Q₂ : UntiltPoint V k K' t) (w₂ : LocalSeminorm k K'), Q₂.LiesOver w₂ → IsCenter Q₂ R →
      Q₂.seminorm (j ^ (n + m) * (β : K')) = Q₂.seminorm j ^ (n + m) := fun Q₂ w₂ hw₂ hc₂ => by
    have hRle : R ≤ w₂.R := by rw [hw₂.1]; exact hc₂.1
    rw [← hw₂.2, w₂.mul _ (pow_mem (hRle hjR) _) _ (hRle hβU.1), localSeminorm_pow w₂ (hRle hjR), hw₂.2, hw₂.2,
      GaussPointExistence.seminorm_eq_one_of_isUnitIn hc₂ hβU, mul_one]
  refine ⟨j ^ (n + m) * (α : K'), j ^ (n + m) * (β : K'), R₀, hR₀, hc₀, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pow_add, mul_comm (j ^ n), mul_assoc]
    exact R₀.mul_mem (pow_mem hjR₀ m) hn
  · rw [pow_add, mul_assoc]
    exact R₀.mul_mem (pow_mem hjR₀ n) hm
  · rw [← hfab]; ring
  · rw [hval Q w hw hc, ← hw.2]
    exact pow_pos hjpos _
  · intro Q' hQ'
    obtain ⟨R'', hR'', hsg, hmon⟩ := hEU.2 Q hQU Q' hQ'
    have e : R'' = R := H.ptf.cen_uniq hWv (hUW.1 hR'') (hUW.1 hR) ((isCenter_iff_isCenteredAt hw).1 hsg.1)
      ((isCenter_iff_isCenteredAt hw).1 hc)
    rw [e] at hsg hmon
    obtain ⟨w', hw'⟩ := H.toPt mt t K' p O V hCy Q'
    rw [hval Q' w' hw' hsg.2.1, hval Q w hw hc, hmon j hmono]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPointLaurentModel
