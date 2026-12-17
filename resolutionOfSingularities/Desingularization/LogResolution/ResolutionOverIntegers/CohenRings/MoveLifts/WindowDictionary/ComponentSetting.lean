import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.BoundaryPoints
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BoundaryComponentGluing

universe u

namespace BoundaryComponentGluing

section
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {mt : ℕ} {tt : Fin mt → k}

structure ComponentSetting {j : ℕ} (F : EquivariantBoundaryVariety k K j) (om : UntiltPointRel Vp k K tt) (W V : PointSpace k K) (T : IdealSheaf k K) : Prop where
  hC : UntiltFieldIsValued Vp
  hP : ValuativePointProperties k
  hM : ModelProperties k
  hV : VarietyProperties k
  hI : IdealSheafProperties k
  hW : F.IsBlowupModel W
  hVW : IsOpenSubspace V W
  snc : ∀ R ∈ V, IsStrictNormalCrossingsPrincipal (pullback F.X F.π) R
  ball : BallRestrictsToOpen Vp tt F
  ac : MonicPolynomialsHaveRoots Vp
  omc : ∀ P ∈ boundaryPoints (Vp := Vp) (t := tt) F V, ∀ Q, om P Q → ∃ R ∈ V, IsCenter P R ∧ IsCenter Q R
  T1 : ∀ P ∈ boundaryPoints (Vp := Vp) (t := tt) F V, untiltIdealNorm V T P < 1

variable {j : ℕ} {F : EquivariantBoundaryVariety k K j} {om : UntiltPointRel Vp k K tt} {W V : PointSpace k K} {T : IdealSheaf k K}

theorem ComponentSetting.isNormalVariety (E : ComponentSetting F om W V T) : IsNormalVariety W := (E.hM.var E.hW).1

theorem inBall_mono {π : IdealSheaf k K} {U U' : PointSpace k K} (h : U' ⊆ U) {P Q : UntiltPoint Vp k K tt} {r : NNReal} {s : Bool}
    (hb : InBall (p := p) (π := π) (U := U') (AlgHom.id k K) P Q r s) :
    InBall (p := p) (π := π) (U := U) (AlgHom.id k K) P Q r s := by
  obtain ⟨c, j, j', τ, τ', h1, h2, h3, h4⟩ := hb
  exact ⟨{ c with sub := c.sub.trans h }, j, j', τ, τ', h1, h2, h3, h4⟩

theorem exists_isCenter_of_inBall (hC : UntiltFieldIsValued Vp) (hP : ValuativePointProperties k) {π : IdealSheaf k K} {U : PointSpace k K} {P Q : UntiltPoint Vp k K tt}
    {r : NNReal} {s : Bool} (hb : InBall (p := p) (π := π) (U := U) (AlgHom.id k K) P Q r s) :
    ∃ R ∈ U, IsCenter Q R := by
  obtain ⟨c, j, j', τ, τ', -, hQ, -⟩ := hb
  obtain ⟨R, hRA, hcR⟩ := hP.cen_ex (w := UntiltPointSubalgebra.toLocalSeminorm hC Q) (A := c.A) (fun a ha => (hQ.1 a ha).1)
    (fun f hf => (hQ.1 f hf).2)
  exact ⟨R, c.sub hRA, hcR⟩

theorem isMonomialRadiusMove_restrict_of_isOpenSubspace (E : ComponentSetting F om W V T) {V' : PointSpace k K} (hV' : IsOpenSubspace V' V) {P : UntiltPoint Vp k K tt}
    (hPt : P ∈ boundaryPoints (Vp := Vp) (t := tt) F V') {Q : UntiltPoint Vp k K tt} (h : IsMonomialRadiusMove F om V T P Q) : IsMonomialRadiusMove F om V' T P Q := by
  obtain ⟨hor, hQ⟩ := h
  obtain ⟨R0, hR0, hc0⟩ := hPt.1.2.2.1
  rcases hor with hm | hb
  · obtain ⟨R, hR, hPR, hQR⟩ := E.omc P (boundaryPoints_mono hV'.1 hPt) Q hm
    have e : R = R0 := isCenter_unique E.hC E.hP E.isNormalVariety (E.hVW.1 hR) (E.hVW.1 (hV'.1 hR0)) hPR hc0
    subst e
    exact ⟨Or.inl hm, mem_boundaryPoints_of_isCenter hQ hR0 hQR⟩
  · have e : untiltIdealNorm V' T P = untiltIdealNorm V T P :=
      untiltIdealNorm_eq_of_subset E.hC E.hP E.isNormalVariety hV'.1 E.hVW.1 ⟨R0, hR0, hc0⟩ T
    have hr : (untiltIdealNorm V T P).toNNReal < 1 := by
      rw [Real.toNNReal_lt_one]
      exact E.T1 P (boundaryPoints_mono hV'.1 hPt)
    have hb' := E.ball W V V' E.ac E.hW E.hVW hV' (fun R hR => E.snc R (hV'.1 hR)) P hPt Q _ true hr hb
    obtain ⟨R, hR, hcR⟩ := exists_isCenter_of_inBall E.hC E.hP hb'
    refine ⟨Or.inr ?_, mem_boundaryPoints_of_isCenter hQ hR hcR⟩
    rw [e]
    exact hb'

theorem isMonomialRadiusMove_of_subset (E : ComponentSetting F om W V T) {V' : PointSpace k K} (hV' : V' ⊆ V) {P : UntiltPoint Vp k K tt}
    (hPt : P ∈ boundaryPoints (Vp := Vp) (t := tt) F V') {Q : UntiltPoint Vp k K tt} (h : IsMonomialRadiusMove F om V' T P Q) : IsMonomialRadiusMove F om V T P Q := by
  obtain ⟨hor, hQ⟩ := h
  obtain ⟨R0, hR0, hc0⟩ := hPt.1.2.2.1
  refine ⟨?_, boundaryPoints_mono hV' hQ⟩
  rcases hor with hm | hb
  · exact Or.inl hm
  · have e : untiltIdealNorm V' T P = untiltIdealNorm V T P :=
      untiltIdealNorm_eq_of_subset E.hC E.hP E.isNormalVariety hV' E.hVW.1 ⟨R0, hR0, hc0⟩ T
    rw [e] at hb
    exact Or.inr (inBall_mono hV' hb)

theorem isMonomialRadiusStable_restrict (E : ComponentSetting F om W V T) {V' : PointSpace k K} (hV' : IsOpenSubspace V' V) {J : IdealSheaf k K}
    (h : IsMonomialRadiusStable F om V T V J) : IsMonomialRadiusStable F om V' T V' J := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun A hA hs => h1 A hA (hs.trans hV'.1), fun A hA hi hs => h2 A hA hi (hs.trans hV'.1),
    fun R hR => h3 R (hV'.1 hR), fun P hPt Q hmv => ?_⟩
  have hQ : Q ∈ boundaryPoints (Vp := Vp) (t := tt) F V' := hmv.2
  have e := h4 P (boundaryPoints_mono hV'.1 hPt) Q (isMonomialRadiusMove_of_subset E hV'.1 hPt hmv)
  rw [untiltIdealNorm_eq_of_subset E.hC E.hP E.isNormalVariety hV'.1 E.hVW.1 hQ.1.2.2.1 J,
    untiltIdealNorm_eq_of_subset E.hC E.hP E.isNormalVariety hV'.1 E.hVW.1 hPt.1.2.2.1 J]
  exact e

theorem ballSupNorm_eq_of_isOpenSubspace (E : ComponentSetting F om W V T) {V' : PointSpace k K} (hV' : IsOpenSubspace V' V) {P : UntiltPoint Vp k K tt}
    (hPt : P ∈ boundaryPoints (Vp := Vp) (t := tt) F V') (I : IdealSheaf k K) : ballSupNorm F V' T I P = ballSupNorm F V T I P := by
  have e : untiltIdealNorm V' T P = untiltIdealNorm V T P :=
    untiltIdealNorm_eq_of_subset E.hC E.hP E.isNormalVariety hV'.1 E.hVW.1 hPt.1.2.2.1 T
  have hr : (untiltIdealNorm V T P).toNNReal < 1 := by
    rw [Real.toNNReal_lt_one]
    exact E.T1 P (boundaryPoints_mono hV'.1 hPt)
  unfold ballSupNorm
  congr 1
  ext t
  constructor
  · rintro ⟨Q, hb, rfl⟩
    obtain ⟨R, hR, hcR⟩ := exists_isCenter_of_inBall E.hC E.hP hb
    rw [e] at hb
    exact ⟨Q, inBall_mono hV'.1 hb, untiltIdealNorm_eq_of_subset E.hC E.hP E.isNormalVariety hV'.1 E.hVW.1 ⟨R, hR, hcR⟩ I⟩
  · rintro ⟨Q, hb, rfl⟩
    have hb' := E.ball W V V' E.ac E.hW E.hVW hV' (fun R hR => E.snc R (hV'.1 hR)) P hPt Q _ false hr hb
    obtain ⟨R, hR, hcR⟩ := exists_isCenter_of_inBall E.hC E.hP hb'
    refine ⟨Q, ?_, (untiltIdealNorm_eq_of_subset E.hC E.hP E.isNormalVariety hV'.1 E.hVW.1 ⟨R, hR, hcR⟩ I).symm⟩
    rw [e]
    exact hb'

end
end BoundaryComponentGluing
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
