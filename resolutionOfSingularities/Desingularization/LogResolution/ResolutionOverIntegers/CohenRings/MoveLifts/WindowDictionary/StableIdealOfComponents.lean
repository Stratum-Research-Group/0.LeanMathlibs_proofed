import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.GluedIdeal
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.BoundaryComponentGluing

universe u

namespace BoundaryComponentGluing

section
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {mt : ℕ} {tt : Fin mt → k}
variable {j n : ℕ} {F : EquivariantBoundaryVariety k K j} {W V : PointSpace k K} {C : Fin n → PointSpace k K} {om : UntiltPointRel Vp k K tt} {T : IdealSheaf k K}

theorem untiltIdealNorm_nonneg (hC : UntiltFieldIsValued Vp) (W' : PointSpace k K) (J : IdealSheaf k K) (P : UntiltPoint Vp k K tt) : 0 ≤ untiltIdealNorm W' J P :=
  Real.sSup_nonneg (by rintro t ⟨R, -, -, f, -, rfl⟩; exact (UntiltPointSubalgebra.toLocalSeminorm hC P).nonneg f)

theorem isNormalVariety_withoutOtherPieces (E : ComponentSetting F om W V T) (hD : IsBoundaryComponentDecomposition F V C) (i : Fin n) {R : Subalgebra k K}
    (hR : R ∈ withoutOtherPieces V C i) : IsNormalVariety (withoutOtherPieces V C i) :=
  E.hV.openVar K (withoutOtherPieces V C i) W E.isNormalVariety (isOpenSubspace_trans (hD.2.2.2 i).1 E.hVW) ⟨R, hR⟩

theorem untiltIdealNorm_idealPow (hC : UntiltFieldIsValued Vp) (hP : ValuativePointProperties k) {V' : PointSpace k K} (hv : IsNormalVariety V') {J : IdealSheaf k K}
    (hJ : IsCoherentIdeal V' J) {P : UntiltPoint Vp k K tt} (hc : ∃ R ∈ V', IsCenter P R) (e : ℕ) :
    untiltIdealNorm V' (idealPow J e) P = untiltIdealNorm V' J P ^ e :=
  (hP.norm_ops (W := V') (I := J) (J := J) (w := UntiltPointSubalgebra.toLocalSeminorm hC P) hv hJ hJ hc).2.2.1 e

theorem isMonomialRadiusStable_idealPow (E : ComponentSetting F om W V T) (hD : IsBoundaryComponentDecomposition F V C) (i : Fin n) {J : IdealSheaf k K}
    (h : IsMonomialRadiusStable F om (withoutOtherPieces V C i) T (withoutOtherPieces V C i) J) (e : ℕ) :
    IsMonomialRadiusStable F om (withoutOtherPieces V C i) T (withoutOtherPieces V C i) (idealPow J e) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨(E.hI.ops h1 h1).2.2.1 e, (E.hI.ops_inv h1 h2 h2).2.2.1 e,
    (E.hI.ops_cos (isOpenSubspace_self (hD.2.2.2 i).1) h1 h1 h3).2.2.2.1 e, fun P hP Q hmv => ?_⟩
  obtain ⟨R, hR, hc⟩ := hP.1.2.2.1
  have hv := isNormalVariety_withoutOtherPieces E hD i hR
  rw [untiltIdealNorm_idealPow E.hC E.hP hv h1 hmv.2.1.2.2.1, untiltIdealNorm_idealPow E.hC E.hP hv h1 hP.1.2.2.1, h4 P hP Q hmv]

theorem one_le_prod (D : Fin n → ℕ) (hD : ∀ i, 1 ≤ D i) : 1 ≤ ∏ i, D i :=
  Nat.succ_le_of_lt (Finset.prod_pos (fun i _ => by have := hD i; omega))

theorem mul_prod_div_eq_prod (D : Fin n → ℕ) (i : Fin n) : D i * ((∏ i, D i) / D i) = ∏ i, D i :=
  Nat.mul_div_cancel' (Finset.dvd_prod_of_mem D (Finset.mem_univ i))

theorem existsStableIdealOfBallSup_of_components (E : ComponentSetting F om W V T) (hD : IsBoundaryComponentDecomposition F V C) (hinv : F.G.IsCoveredByHomogeneousCharts V)
    {stab : PointSpace k K → IdealSheaf k K → Prop} (hstab : ∀ i I, stab V I → stab (withoutOtherPieces V C i) I)
    (hc : ∀ i, ExistsStableIdealOfBallSup F om stab (withoutOtherPieces V C i) T) : ExistsStableIdealOfBallSup F om stab V T := by
  intro I hI
  have h := fun i => hc i I (hstab i I hI)
  choose D J hD1 hJs hJf using h
  refine ⟨∏ i, D i, gluedIdeal C (fun i => idealPow (J i) ((∏ i, D i) / D i)), one_le_prod D hD1,
    isMonomialRadiusStable_gluedIdeal E hD hinv (fun i => isMonomialRadiusStable_idealPow E hD i (hJs i) _), fun P hPt => ?_⟩
  obtain ⟨i, hPi⟩ := exists_mem_boundaryPoints_withoutOtherPieces E.hC E.hP E.hM hD E.hW E.hVW.1 hPt
  obtain ⟨R, hR, hcR⟩ := hPi.1.2.2.1
  have hv := isNormalVariety_withoutOtherPieces E hD i hR
  have hJi := isMonomialRadiusStable_idealPow E hD i (hJs i) ((∏ i, D i) / D i)
  rw [untiltIdealNorm_gluedIdeal (J := fun i => idealPow (J i) ((∏ i, D i) / D i)) E hD i hJi.1 hJi.2.2.1 hPi.1.2.2.1,
    untiltIdealNorm_idealPow E.hC E.hP hv (hJs i).1 hPi.1.2.2.1,
    hJf i P hPi, ballSupNorm_eq_of_isOpenSubspace E (hD.2.2.2 i).1 hPi, ← pow_mul, mul_prod_div_eq_prod D i]

theorem existsStableIdealDominatingPower_of_components (E : ComponentSetting F om W V T) (hD : IsBoundaryComponentDecomposition F V C) (hinv : F.G.IsCoveredByHomogeneousCharts V)
    (hc : ∀ i, ExistsStableIdealDominatingPower F om (withoutOtherPieces V C i) T) : ExistsStableIdealDominatingPower F om V T := by
  intro J₁ hJ₁ hJ₁i hJ₁c
  have hop : ∀ i, IsOpenSubspace (withoutOtherPieces V C i) V := fun i => (hD.2.2.2 i).1
  have h := fun i => hc i J₁ (fun A hA hs => hJ₁ A hA (hs.trans (hop i).1))
    (fun A hA hi hs => hJ₁i A hA hi (hs.trans (hop i).1)) (fun R hR => hJ₁c R ((hop i).1 hR))
  choose D J hD1 hJs hJlow hJeq using h
  have hJp := fun i => isMonomialRadiusStable_idealPow E hD i (hJs i) ((∏ i, D i) / D i)
  have key : ∀ P, ∀ i, P ∈ boundaryPoints (Vp := Vp) (t := tt) F (withoutOtherPieces V C i) →
      untiltIdealNorm V (gluedIdeal C (fun i => idealPow (J i) ((∏ i, D i) / D i))) P =
        untiltIdealNorm (withoutOtherPieces V C i) (J i) P ^ ((∏ i, D i) / D i) ∧
      untiltIdealNorm V J₁ P ^ (∏ i, D i) = (untiltIdealNorm (withoutOtherPieces V C i) J₁ P ^ D i) ^ ((∏ i, D i) / D i) := by
    intro P i hPi
    obtain ⟨R, hR, hcR⟩ := hPi.1.2.2.1
    have hv := isNormalVariety_withoutOtherPieces E hD i hR
    refine ⟨?_, ?_⟩
    · rw [untiltIdealNorm_gluedIdeal (J := fun i => idealPow (J i) ((∏ i, D i) / D i)) E hD i (hJp i).1 (hJp i).2.2.1 hPi.1.2.2.1,
        untiltIdealNorm_idealPow E.hC E.hP hv (hJs i).1 hPi.1.2.2.1]
    · rw [untiltIdealNorm_eq_of_subset E.hC E.hP E.isNormalVariety (hop i).1 E.hVW.1 hPi.1.2.2.1, ← pow_mul, mul_prod_div_eq_prod D i]
  refine ⟨∏ i, D i, gluedIdeal C (fun i => idealPow (J i) ((∏ i, D i) / D i)), one_le_prod D hD1,
    isMonomialRadiusStable_gluedIdeal E hD hinv hJp, fun P hPt => ?_, fun TTT hTs hTc P hP => ?_⟩
  · obtain ⟨i, hPi⟩ := exists_mem_boundaryPoints_withoutOtherPieces E.hC E.hP E.hM hD E.hW E.hVW.1 hPt
    rw [(key P i hPi).1, (key P i hPi).2]
    exact pow_le_pow_left₀ (pow_nonneg (untiltIdealNorm_nonneg E.hC _ _ _) _) (hJlow i P hPi) _
  · obtain ⟨i, hPi⟩ := exists_mem_boundaryPoints_withoutOtherPieces E.hC E.hP E.hM hD E.hW E.hVW.1 (hTs hP)
    have hcl := hJeq i {Q | Q ∈ TTT ∧ Q ∈ boundaryPoints (Vp := Vp) (t := tt) F (withoutOtherPieces V C i)} (fun Q hQ => hQ.2)
      (fun P' hP' Q hmv => by
        have hup := isMonomialRadiusMove_of_subset E (hop i).1 hP'.2 hmv
        obtain ⟨hQT, he⟩ := hTc P' hP'.1 Q hup
        have hQi : Q ∈ boundaryPoints (Vp := Vp) (t := tt) F (withoutOtherPieces V C i) := hmv.2
        refine ⟨⟨hQT, hQi⟩, ?_⟩
        rw [untiltIdealNorm_eq_of_subset E.hC E.hP E.isNormalVariety (hop i).1 E.hVW.1 hQi.1.2.2.1,
          untiltIdealNorm_eq_of_subset E.hC E.hP E.isNormalVariety (hop i).1 E.hVW.1 hP'.2.1.2.2.1]
        exact he) P ⟨hP, hPi⟩
    rw [(key P i hPi).1, (key P i hPi).2, hcl]

end
end BoundaryComponentGluing
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
