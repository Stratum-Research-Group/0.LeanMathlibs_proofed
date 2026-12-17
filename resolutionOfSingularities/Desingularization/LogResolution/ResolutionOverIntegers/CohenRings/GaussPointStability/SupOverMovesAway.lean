import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ToricSums
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.BoundaryIdealUntiltNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.AwayToricChart end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.AwayToricChart
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSeminorm end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSeminorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogCoordinateSeminorm end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LogCoordinateSeminorm
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSupNorm end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSupNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartLocalization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartLocalization
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.StableNormOnToricChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSeminorm Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartLocalization
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.AwayToricChart (laurentMonomial)
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.StableNormOnToricChart.untiltIdealNorm_pow_eq_untiltNorm_monomialPow (hCy : UntiltFieldIsValued V) {F₀ : EquivariantBoundaryVariety k K 0} {l : ℕ} {X' : FrameOverBase F₀ l K'} {N : ℕ}
    {c : ZariskiChart p F₀.π F₀.X} {E : Finset K'} {f : K'}
    (hpi : ∀ w ∈ X'.F.tube (spec (away (toricChart c.A (E : Set K')) f)), idealNorm X'.F.X X'.F.π w = w.v (chartBoundaryGenerator (K' := K') c))
    {P : UntiltPoint V k K' t} {wP : LocalSeminorm k K'} (hwP : P.LiesOver wP) (hw : wP ∈ X'.F.tube (spec (away (toricChart c.A (E : Set K')) f)))
    {j : c.S →+* WittVector p O} {τ : Fin c.n → O} (hl : IsChartLift c (IsScalarTower.toAlgHom k K K') P j τ) :
    Real.toNNReal (untiltIdealNorm X'.F.X X'.F.π P ^ N) = untiltNorm V (j (c.C.definingEquation p)) (j (SupNormOnBall.monomialPow c.C N)) := by
  have hxN : SupNormOnBall.monomialPow c.C N = (∏ i, c.C.coord i ^ c.C.α i) ^ N := by
    unfold SupNormOnBall.monomialPow
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ => by rw [← pow_mul, mul_comm]
  have hsN : Ideal.Quotient.mk _ (SupNormOnBall.monomialPow c.C N) = c.fch.ι ((∏ i, c.xA i ^ c.C.α i) ^ N) := by
    rw [hxN, map_pow, map_pow, map_prod, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_pow, map_pow, c.hx i]
  have hpm : chartBoundaryGenerator (K' := K') c ∈ wP.R := by
    rw [hwP.1]
    exact (hl.1 _ (∏ i, c.xA i ^ c.C.α i).2).1
  have e1 : (untiltNorm V (j (c.C.definingEquation p)) (j (SupNormOnBall.monomialPow c.C N)) : ℝ) = wP.v (chartBoundaryGenerator (K' := K') c) ^ N := by
    rw [← seminorm_chartElement_eq_untiltNorm hCy hl _ _ hsN, ← hwP.2, ← (toFun_pow wP hpm N).2]
    simp [chartBoundaryGenerator, chartElement, map_pow]
  rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint.untiltIdealNorm_eq_idealNorm hwP, hpi wP hw, ← e1, Real.toNNReal_coe]
end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.StableNormOnToricChart.supOverMoves_eq_sup_mul_supBall_of_away (hLaurentConstOnBall : LaurentPolynomialValueConstOnBall k) [IsLocalRing k] {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ} {e m : ℕ} {sb : Fin e → k}
    {t : Fin m → k} {φ : k →+* k} (hW : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red sb t φ) (hAC : MonicPolynomialsHaveRoots V) (hCy : UntiltFieldIsValued V)
    {N : ℕ} {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t} {l : ℕ} {X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'}
    (hb : IsBase F₀.toEquivariantBoundaryVariety (some N)) (hbig : TubeCoveredByUntiltPoints V t X'.F)
    (hBR : SeparatedLiftNearBall.ExistsLiftNearOfMemBallOfSeparated k) (hZL : ClosedMoveOfLiftInBall k) (hM : ModelProperties k) (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hPt : ValuativePointProperties k)
    {c : ZariskiChart p F₀.π F₀.X} {E : Finset K'} {f : K'} (hE : ∀ χ ∈ E, IsLaurentMonomial c X'.v χ)
    (hFR : IsToricSum X' c E f) (hfT : f ∈ toricChart c.A (E : Set K')) (hf0 : f ≠ 0)
    (hAX : spec (away (toricChart c.A (E : Set K')) f) ⊆ X'.F.X)
    (hpi : ∀ w ∈ X'.F.tube (spec (away (toricChart c.A (E : Set K')) f)), idealNorm X'.F.X X'.F.π w = w.v (chartBoundaryGenerator (K' := K') c))
    {J : IdealSheaf k K'} (hJ : IsCoherentIdeal X'.F.X J) {r : ℕ} (hr : 0 < r) {a : Fin r → c.A} {s : Fin r → c.S}
    (hs : ∀ i, Ideal.Quotient.mk _ (s i) = c.fch.ι (a i)) {χ : Fin r → K'}
    (hχ : ∀ i, IsLaurentMonomial c X'.v (χ i)) (hgA : ∀ i, chartElement (K' := K') c (a i) * χ i ∈ away (toricChart c.A (E : Set K')) f)
    (hJg : ∀ R' ∈ spec (away (toricChart c.A (E : Set K')) f), J R' = spanIn R' (Set.range fun i => chartElement (K' := K') c (a i) * χ i))
    {P : UntiltPoint V k K' t} {wP : LocalSeminorm k K'} (hwP : P.LiesOver wP) (hw : wP ∈ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.boundaryTube X'.F (spec (away (toricChart c.A (E : Set K')) f)))
    {j : c.S →+* WittVector p O} {τ : Fin c.n → O} (hl : IsChartLift c (IsScalarTower.toAlgHom k K K') P j τ) :
    ClosedOpenMoves.supIdealNormOnMoves V N X' J P false = Finset.univ.sup' ⟨⟨0, hr⟩, Finset.mem_univ _⟩ (fun i => wP.v (χ i) *
      (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.supNormOnBall V c.C j (untiltNorm V (j (c.C.definingEquation p)) (j (SupNormOnBall.monomialPow c.C N))) (s i) : ℝ)) := by
  classical
  have hPu : P ∈ untiltTube (V := V) (t := t) X'.F X'.F.X :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint.mem_untiltTube_of_mem_boundaryTube hwP (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSupNorm.mem_tube_of_subset_of_mem hAX hw)
  obtain ⟨R', hR'A, hcP⟩ := hw.1.2.2
  have hxP := (pos_and_isUnitIn_logCoords_of_mem_tube hM hAX hpi hB hw.1).2
  have hvP := isUnitIn_var_of_mem_tube hM hB hwP hPu
  have hrad := untiltIdealNorm_pow_eq_untiltNorm_monomialPow (N := N) hCy hpi hwP hw.1 hl
  have hr1 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedMoveCenterChart.untiltIdealNorm_boundaryIdeal_pow_lt_one (N := N) (X' := X') hb.1 hPu
  have key : ∀ Q, IsMove (some N) X' P Q false → ∀ (j' : c.S →+* WittVector p O) (τ' : Fin c.n → O),
      IsChartLift c (IsScalarTower.toAlgHom k K K') Q j' τ' → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V c.C j j' →
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V c.C j j' ≤ untiltNorm V (j (c.C.definingEquation p)) (j (SupNormOnBall.monomialPow c.C N)) →
      untiltIdealNorm X'.F.X J Q = Finset.univ.sup' ⟨⟨0, hr⟩, Finset.mem_univ _⟩
        (fun i => (untiltNorm V (j' (c.C.definingEquation p)) (j' (s i)) : ℝ) * wP.v (χ i)) := by
    intro Q hQ j' τ' hlQ hsc hd
    obtain ⟨wQ, hwQ⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.untiltPointHasSeminorm k t K' p O V hCy Q
    have hd1 : (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V c.C j j' : ℝ) < 1 := by
      rw [← hrad] at hd
      exact_mod_cast hd.trans_lt hr1
    obtain ⟨-, -, hconst⟩ := toFun_eq_of_isMove_of_dist_lt_one hCy hwP hwQ hl hlQ hd1 hQ hxP hvP
    obtain ⟨RQ, hRQ, hcQ⟩ := exists_isCentredAt_away_of_isMove hB hPt hLaurentConstOnBall hCy hE hFR hfT hf0 hwP hwQ hl hlQ hsc hd1 hQ hxP hvP hR'A hcP
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint.untiltIdealNorm_eq_idealNorm hwQ, Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSupNorm.idealNorm_eq_sup_of_spanIn_range hPt hAX hr hgA hJg hB hRQ hcQ]
    refine Finset.sup'_congr _ rfl fun i _ => ?_
    have hU := hconst (χ i) (hχ i)
    have hsQ : chartElement (K' := K') c (a i) ∈ wQ.R := by
      rw [hwQ.1]
      exact (hlQ.1 _ (a i).2).1
    rw [wQ.mul _ hsQ _ hU.1.1, hU.2, hwQ.2, seminorm_chartElement_eq_untiltNorm hCy hlQ (a i) (s i) (hs i)]
  have hbdd : BddAbove {x | ∃ Q : UntiltPoint V k K' t, IsMove (some N) X' P Q false ∧ x = untiltIdealNorm X'.F.X J Q} :=
    ⟨1, by rintro x ⟨Q, -, rfl⟩; exact ClosedOpenMoves.untiltIdealNorm_le_one X'.F.var hJ Q⟩
  have hsc0 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V c.C j j := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenMoveReflexivity.near_self V j
  have hdist : ∀ (j' : c.S →+* WittVector p O) (τ' : Fin c.n → O), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V c.C j' τ' →
      IsDistinguished V (j' (c.C.definingEquation p)) := fun j' τ' h =>
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.liftEquationIsDistinguished_of_isDistinguishedSubTeichmuller (n := c.n) (S := c.S) (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.isDistinguishedSubTeichmuller V) c.C j' τ' h
  obtain ⟨Q0, hQ0, -⟩ := hZL K K' p O V κ red e m sb t φ hW hAC hCy F₀ N l X' hb hbig c P j τ hPu hl j τ hl.2.1
    (hdist j τ hl.2.1) hsc0 (by rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenMoveReflexivity.chartDistance_self]; exact zero_le)
  have hΦ0 : 0 ≤ sSup {x | ∃ Q : UntiltPoint V k K' t, IsMove (some N) X' P Q false ∧ x = untiltIdealNorm X'.F.X J Q} :=
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenMoveReflexivity.untiltIdealNorm_nonneg _ _ _).trans (le_csSup hbdd ⟨Q0, hQ0, rfl⟩)
  unfold ClosedOpenMoves.supIdealNormOnMoves
  apply le_antisymm
  · refine csSup_le ⟨_, Q0, hQ0, rfl⟩ ?_
    rintro x ⟨Q, hQ, rfl⟩
    have hballQ := hQ.2.2.1
    obtain ⟨j', τ', hlQ, hsc, hd⟩ := hBR K K' p O V hAC hCy F₀.π F₀.X
      (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SeparatedSpaceBall.isSeparatedSpace_of_isNormalVariety F₀.var) _ c P Q j τ _ false hl hr1.le (fun _ => hr1) hballQ
    rw [if_neg Bool.false_ne_true, hrad] at hd
    rw [key Q hQ j' τ' hlQ hsc hd]
    refine Finset.sup'_le _ _ fun i _ => le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ i))
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (wP.nonneg _)
    refine NNReal.coe_le_coe.2 (le_csSup ⟨1, ?_⟩ ⟨j', τ', hlQ.2.1, hdist j' τ' hlQ.2.1, hsc, hd, rfl⟩)
    rintro y ⟨-, -, -, -, -, -, rfl⟩
    exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SchwarzLemma.untiltNorm_le_one V _ _
  · refine Finset.sup'_le _ _ fun i _ => ?_
    obtain ⟨-, -, -, hU, -⟩ := exists_toFun_laurentMonomial_eq_prod_pow c wP hxP hvP (hχ i)
    have hlam : 0 < wP.v (χ i) := lt_of_le_of_ne (wP.nonneg _) fun h => ((wP.supp _ hU.1).1 h.symm) hU
    set Φ := sSup {x | ∃ Q : UntiltPoint V k K' t, IsMove (some N) X' P Q false ∧ x = untiltIdealNorm X'.F.X J Q}
    have hsb : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.supNormOnBall V c.C j (untiltNorm V (j (c.C.definingEquation p)) (j (SupNormOnBall.monomialPow c.C N))) (s i) ≤
        Real.toNNReal (Φ / wP.v (χ i)) := by
      refine csSup_le' ?_
      rintro x ⟨j', τ', hlift, hdist', hsc, hd, rfl⟩
      obtain ⟨Q, hQ, hlQ⟩ := hZL K K' p O V κ red e m sb t φ hW hAC hCy F₀ N l X' hb hbig c P j τ hPu hl j' τ'
        hlift hdist' hsc (by rw [hrad]; exact hd)
      rw [Real.le_toNNReal_iff_coe_le (div_nonneg hΦ0 hlam.le), le_div_iff₀ hlam]
      calc (untiltNorm V (j' (c.C.definingEquation p)) (j' (s i)) : ℝ) * wP.v (χ i)
          ≤ Finset.univ.sup' ⟨⟨0, hr⟩, Finset.mem_univ _⟩
              (fun i => (untiltNorm V (j' (c.C.definingEquation p)) (j' (s i)) : ℝ) * wP.v (χ i)) :=
            Finset.le_sup' (fun i => (untiltNorm V (j' (c.C.definingEquation p)) (j' (s i)) : ℝ) * wP.v (χ i)) (Finset.mem_univ i)
        _ = untiltIdealNorm X'.F.X J Q := (key Q hQ j' τ' hlQ hsc hd).symm
        _ ≤ Φ := le_csSup hbdd ⟨Q, hQ, rfl⟩
    have hsb' : (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.supNormOnBall V c.C j (untiltNorm V (j (c.C.definingEquation p)) (j (SupNormOnBall.monomialPow c.C N))) (s i) : ℝ) ≤
        Φ / wP.v (χ i) := by
      have h := NNReal.coe_le_coe.2 hsb
      rwa [Real.coe_toNNReal _ (div_nonneg hΦ0 hlam.le)] at h
    calc wP.v (χ i) * (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.supNormOnBall V c.C j (untiltNorm V (j (c.C.definingEquation p)) (j (SupNormOnBall.monomialPow c.C N))) (s i) : ℝ)
        ≤ wP.v (χ i) * (Φ / wP.v (χ i)) := mul_le_mul_of_nonneg_left hsb' hlam.le
      _ = Φ := mul_div_cancel₀ _ hlam.ne'
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.StableNormOnToricChart
