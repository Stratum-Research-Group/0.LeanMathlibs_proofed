import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.TiltingSncComparison
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.FractionNormOnTilt
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.CenteredSeminormOnNormalizedBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.CosupportedIdealNorm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence NNReal
universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def UnitBallCorrespondenceInTiltPair (V : PerfectCompleteValuation p O) (Λ κ : Type u) [CommRing Λ] [IsLocalRing Λ] [Field κ] [CharP κ p]
    {red₀ : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ} (_hB : FrobeniusLiftBase Λ p κ red₀ s t φ) : Prop :=
  MonicPolynomialsHaveRoots V → BoundedSeminormsArePullbacks V κ →
  ∀ (K Kb : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field Kb] [Algebra κ Kb] [FaithfulSMul κ Kb]
    (jj : ℕ) (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPairWithChartBasis V Λ K κ Kb t jj) (O' : PointSpace Λ K) (Ob : PointSpace κ Kb) (J : IdealSheaf Λ K) (Jb : IdealSheaf κ Kb),
    IsCoherentTiltPair T → T.IsMatchedIdealPair O' Ob J Jb → T.IsConstantOnPolydiscs O' Ob J Jb →
    ∀ (P : UntiltPoint V Λ K t) (τP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint V κ Kb) (R : Subalgebra Λ K),
      T.Corresponds P τP → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsCenterOfUntiltPointIn (normalizedBlowup O' J) P R → (1 : K) ∉ pullback T.F.X T.F.π R → IsSncAt (pullback T.F.X T.F.π) R →
      ∀ D ∈ T.ch, D.Corresponds V P τP → spec D.R ⊆ O' → spec D.Rb ⊆ Ob →
      ∀ (Q : UntiltPoint V Λ K t) (τQ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint V κ Kb), D.Corresponds V Q τQ →
        (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.InUnitBall (Vp := V) (pullback T.F.X T.F.π) (normalizedBlowup O' J) P Q ↔
          InTiltUnitBall (V := V) (pullback T.Fb.X T.Fb.π) (normalizedBlowup Ob Jb) τP τQ)

def UnitBallCorrespondenceOnChart (V : PerfectCompleteValuation p O) (Λ κ : Type u) [CommRing Λ] [IsLocalRing Λ] [Field κ] [CharP κ p]
    {red₀ : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ} (_hB : FrobeniusLiftBase Λ p κ red₀ s t φ) : Prop :=
  MonicPolynomialsHaveRoots V → BoundedSeminormsArePullbacks V κ →
  ∀ (K Kb : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field Kb] [Algebra κ Kb] [FaithfulSMul κ Kb]
    (jj : ℕ) (F : EquivariantBoundaryVariety Λ K jj) (Fb : EquivariantBoundaryVariety κ Kb jj) (red : Λ →+* κ) (D : DoubleChart p Λ K κ Kb)
    (T : Finset K) (Tb : Finset Kb),
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart D.R → spec D.R ⊆ F.X → Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart D.Rb → spec D.Rb ⊆ Fb.X → Function.Surjective red →
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsReductionCompatible V red D →
    (∀ R ∈ spec D.R, pullback F.X F.π R = spanIn R {((D.πR : D.R) : K)}) →
    (∀ R ∈ spec D.Rb, pullback Fb.X Fb.π R = spanIn R {((D.πRb : D.Rb) : Kb)}) →
    (∀ R ∈ spec D.R, IsSncAt (pullback F.X F.π) R) → (∀ R ∈ spec D.Rb, IsSncAt (pullback Fb.X Fb.π) R) →
    D.IsMatchedWithPolyCondition V t T Tb →
    ∀ (P : UntiltPoint V Λ K t) (τP : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint V κ Kb) (R : Subalgebra Λ K) (Rb : Subalgebra κ Kb),
      D.Corresponds V P τP →
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsCenterOfUntiltPointIn (normalizedBlowup (spec D.R) (fun R' => spanIn R' (T : Set K))) P R →
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.IsCenterOfTiltPointIn (normalizedBlowup (spec D.Rb) (fun R' => spanIn R' (Tb : Set Kb))) τP Rb →
      (1 : K) ∉ pullback F.X F.π R → IsSncAt (pullback F.X F.π) R →
      ∀ (Q : UntiltPoint V Λ K t) (τQ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint V κ Kb), D.Corresponds V Q τQ →
        (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.InUnitBall (Vp := V) (pullback F.X F.π) (normalizedBlowup (spec D.R) (fun R' => spanIn R' (T : Set K))) P Q ↔
          InTiltUnitBall (V := V) (pullback Fb.X Fb.π) (normalizedBlowup (spec D.Rb) (fun R' => spanIn R' (Tb : Set Kb))) τP τQ)

end

namespace BoundaryTubeSeminorm

theorem mem_boundaryTube_of_subset {k K : Type u} [CommRing k] [Field K] [Algebra k K] {jj : ℕ} {F : EquivariantBoundaryVariety k K jj}
    {A B : PointSpace k K} (h : A ⊆ B) {w : LocalSeminorm k K} (hw : w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube F A) : w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube F B := by
  obtain ⟨a, b, R', ⟨hR', hb⟩, hc⟩ := hw
  exact ⟨a, b, R', ⟨h hR', hb⟩, hc⟩

theorem localSeminorm_apply_zero {k K : Type u} [CommRing k] [Field K] [Algebra k K] (w : LocalSeminorm k K) : w.v 0 = 0 :=
  (w.supp 0 (zero_mem _)).2 (fun h => h.2.1 rfl)

theorem mem_boundaryMonoid_of_pullback_eq_spanIn {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] (hP : ValuativePointProperties k) {X : PointSpace k K}
    (hX : IsNormalVariety X) (π : IdealSheaf k K) {w : LocalSeminorm k K}
    {R₂ R₀ : Subalgebra k K} (hc : w.IsCentredAt R₂) (hR₀ : R₀ ∈ X) (hc₀ : w.IsCentredAt R₀) (hle : R₀ ≤ R₂)
    {g : K} (hg : g ∈ R₀) (hg0 : g ≠ 0) (hpull : pullback X π R₀ = spanIn R₀ {g}) :
    g ∈ boundaryMonoid (pullback X π) R₂ := by
  refine ⟨hle hg, hg0, ?_⟩
  have key : pullback X π R₂ ⊆ spanIn R₂ {g} := by
    unfold pullback spanIn
    rw [SetLike.coe_subset_coe]
    refine Submodule.span_le.2 ?_
    rintro f ⟨R, hR, hd, hf⟩
    have e := hP.cen_uniq hX hR hR₀ (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncTransferOfCoherentCharts.isCentredAt_of_dominates hc hd) hc₀
    subst e
    have h1 : f ∈ pullback X π R := Submodule.subset_span ⟨R, hR, ⟨le_rfl, subset_rfl⟩, hf⟩
    rw [hpull] at h1
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 h1
    exact Submodule.mem_span_singleton.2 ⟨⟨a, hle a.2⟩, rfl⟩
  intro f hf
  have hf' := key hf
  refine ⟨?_, 1, by rw [pow_one]; exact hf'⟩
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hf'
  exact R₂.mul_mem a.2 (hle hg)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable (V : PerfectCompleteValuation p O) {k K : Type u} [CommRing k] [Field K] [Algebra k K] {m : ℕ} {t : Fin m → k}

theorem untiltFieldNorm_neg {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (z : UntiltField V ξ) : untiltFieldNorm V ξ (-z) = untiltFieldNorm V ξ z := by
  obtain ⟨h1, -, hmul, -, -, h6, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V ξ hξ
  have hone : untiltFieldNorm V ξ 1 = 1 := by
    have := h6 1
    rw [map_one] at this
    have h1' := h1 1
    rw [map_one] at h1'
    have h2 := (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ).1 1
    rw [map_one, map_one] at h2
    rw [this, h1', h2]
  have hm1 : untiltFieldNorm V ξ (-1) = 1 := by
    have e : untiltFieldNorm V ξ (-1) * untiltFieldNorm V ξ (-1) = 1 := by rw [← hmul, neg_mul_neg, one_mul, hone]
    have e' : ((untiltFieldNorm V ξ (-1) : ℝ)) * (untiltFieldNorm V ξ (-1) : ℝ) = 1 := by exact_mod_cast e
    have h0 : (0 : ℝ) ≤ (untiltFieldNorm V ξ (-1) : ℝ) := (untiltFieldNorm V ξ (-1)).2
    have : (untiltFieldNorm V ξ (-1) : ℝ) = 1 := by nlinarith
    exact_mod_cast this
  rw [show -z = (-1) * z by ring, hmul, hm1, one_mul]

theorem seminorm_pos_of_near_teichmuller {Q : UntiltPoint V k K t} {m : K} (hm : m ∈ Q.R) {c : O}
    (hlt : untiltFieldNorm V Q.ξ (Q.η ⟨m, hm⟩ - algebraMap (UntiltRing V Q.ξ) (UntiltField V Q.ξ)
      (Ideal.Quotient.mk _ (WittVector.teichmuller p c))) < V.v c) : 0 < Q.seminorm m := by
  obtain ⟨h1, -, -, -, hzero, h6, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V Q.ξ Q.dist
  have hc : untiltFieldNorm V Q.ξ (algebraMap (UntiltRing V Q.ξ) (UntiltField V Q.ξ) (Ideal.Quotient.mk _ (WittVector.teichmuller p c))) =
      V.v c := by rw [h6, h1]; exact (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V Q.ξ Q.dist).1 c
  unfold UntiltPoint.seminorm
  rw [dif_pos hm]
  by_contra hle'
  have hle := not_lt.1 hle'
  have h0 : untiltFieldNorm V Q.ξ (Q.η ⟨m, hm⟩) = 0 := by
    have : (untiltFieldNorm V Q.ξ (Q.η ⟨m, hm⟩) : ℝ) = 0 := le_antisymm hle (untiltFieldNorm V Q.ξ _).2
    exact_mod_cast this
  have hz := (hzero _).1 h0
  rw [hz, zero_sub, untiltFieldNorm_neg V Q.dist, hc] at hlt
  exact lt_irrefl _ hlt

theorem isCenteredAt_of_liesOver_of_isCenter {Q : UntiltPoint V k K t} {w : LocalSeminorm k K} (hw : Q.LiesOver w) {R : Subalgebra k K}
    (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Q R) : w.IsCentredAt R :=
  ⟨by rw [hw.1]; exact h.1, fun f hf => by rw [hw.2]; exact h.2 f hf⟩
end

section
variable (V : PerfectCompleteValuation p O) {kb Kb : Type u} [CommRing kb] [Field Kb] [Algebra kb Kb]

theorem fractionNorm_neg (z : FractionRing O) : fractionNorm V (-z) = fractionNorm V z := by
  rw [show -z = algebraMap O (FractionRing O) (-1) * z by simp, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.fractionNorm_mul,
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.fractionNorm_algebraMap, Valuation.map_neg, Valuation.map_one, one_mul]

theorem seminorm_pos_of_fractionNorm_sub_lt {τ τ' : TiltPoint V kb Kb} {m : Kb} (h : m ∈ τ.R) (h' : m ∈ τ'.R)
    (hlt : (fractionNorm V (τ'.η ⟨m, h'⟩ - τ.η ⟨m, h⟩) : ℝ) < τ.seminorm m) : 0 < τ'.seminorm m := by
  unfold TiltPoint.seminorm at hlt ⊢
  rw [dif_pos h] at hlt
  rw [dif_pos h']
  by_contra hle'
  have hle := not_lt.1 hle'
  have h0 : fractionNorm V (τ'.η ⟨m, h'⟩) = 0 := by
    have : (fractionNorm V (τ'.η ⟨m, h'⟩) : ℝ) = 0 := le_antisymm hle (fractionNorm V _).2
    exact_mod_cast this
  rw [(Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.fractionNorm_eq_zero_iff V _).1 h0, zero_sub, fractionNorm_neg] at hlt
  exact lt_irrefl _ hlt
end

end BoundaryTubeSeminorm
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison
