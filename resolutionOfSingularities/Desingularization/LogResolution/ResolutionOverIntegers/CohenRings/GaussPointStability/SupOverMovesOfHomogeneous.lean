import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.SupOverMovesAway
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
variable {V : PerfectCompleteValuation p O}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.StableNormOnToricChart.mk_prod_coord_pow_eq_toQuotient_prod_coordinate_pow {π : IdealSheaf k K} {U : PointSpace k K} (c : ZariskiChart p π U) :
    Ideal.Quotient.mk _ (∏ i, c.C.coord i ^ c.C.α i) = c.fch.ι (∏ i, c.xA i ^ c.C.α i) := by
  rw [map_prod, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_pow, map_pow, c.hx i]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.StableNormOnToricChart.toFun_chartBoundaryGenerator_eq_untiltNorm {m : ℕ} {t : Fin m → k} (hCy : UntiltFieldIsValued V) {F₀ : EquivariantBoundaryVariety k K 0} {c : ZariskiChart p F₀.π F₀.X}
    {Q : UntiltPoint V k K' t} {wQ : LocalSeminorm k K'} (hwQ : Q.LiesOver wQ) {j : c.S →+* WittVector p O} {τ : Fin c.n → O}
    (hl : IsChartLift c (IsScalarTower.toAlgHom k K K') Q j τ) :
    wQ.v (chartBoundaryGenerator (K' := K') c) = (untiltNorm V (j (c.C.definingEquation p)) (j (∏ i, c.C.coord i ^ c.C.α i)) : ℝ) := by
  rw [hwQ.2]
  exact seminorm_chartElement_eq_untiltNorm hCy hl _ _ (mk_prod_coord_pow_eq_toQuotient_prod_coordinate_pow c)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.StableNormOnToricChart.toFun_chartElement_le_max_and_untiltNorm_le_max {m : ℕ} {t : Fin m → k} (hCy : UntiltFieldIsValued V) {F₀ : EquivariantBoundaryVariety k K 0} {c : ZariskiChart p F₀.π F₀.X}
    {Q : UntiltPoint V k K' t} {wQ : LocalSeminorm k K'} (hwQ : Q.LiesOver wQ) {j : c.S →+* WittVector p O} {τ : Fin c.n → O}
    (hl : IsChartLift c (IsScalarTower.toAlgHom k K K') Q j τ) (hd : IsDistinguished V (j (c.C.definingEquation p))) {L : ℕ} (s : c.S) (a : c.A)
    (hap : ∃ y : c.S, Ideal.Quotient.mk _ s - c.fch.ι a = Ideal.Quotient.mk _ (c.C.monomial ^ L * y)) :
    wQ.v (chartElement (K' := K') c a) ≤ max (untiltNorm V (j (c.C.definingEquation p)) (j s) : ℝ) (wQ.v (chartBoundaryGenerator (K' := K') c) ^ L) ∧
      (untiltNorm V (j (c.C.definingEquation p)) (j s) : ℝ) ≤ max (wQ.v (chartElement (K' := K') c a)) (wQ.v (chartBoundaryGenerator (K' := K') c) ^ L) := by
  obtain ⟨y, hy⟩ := hap
  have hN := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V
  set ξ := j (c.C.definingEquation p)
  have hs' : Ideal.Quotient.mk _ (s - c.C.monomial ^ L * y) = c.fch.ι a := by
    rw [map_sub, ← hy]; ring
  have ea : wQ.v (chartElement (K' := K') c a) = (untiltNorm V ξ (j s - j (c.C.monomial ^ L * y)) : ℝ) := by
    rw [hwQ.2, seminorm_chartElement_eq_untiltNorm hCy hl a _ hs', map_sub]
  have hsm : untiltNorm V ξ (j (c.C.monomial ^ L * y)) ≤ untiltNorm V ξ (j (∏ i, c.C.coord i ^ c.C.α i)) ^ L := by
    rw [map_mul, (hN ξ hd).2.1, map_pow, SupNormOnBall.untiltNorm_pow V hN hd]
    exact mul_le_of_le_one_right zero_le (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.SchwarzLemma.untiltNorm_le_one V _ _)
  have hsm' : (untiltNorm V ξ (j (c.C.monomial ^ L * y)) : ℝ) ≤ wQ.v (chartBoundaryGenerator (K' := K') c) ^ L := by
    rw [toFun_chartBoundaryGenerator_eq_untiltNorm hCy hwQ hl]; exact_mod_cast hsm
  constructor
  · rw [ea]
    have h1 := (hN ξ hd).2.2.1 (j s) (-(j (c.C.monomial ^ L * y)))
    rw [← sub_eq_add_neg, SupNormOnBall.untiltNorm_neg hN hd] at h1
    have h2 : (untiltNorm V ξ (j s - j (c.C.monomial ^ L * y)) : ℝ) ≤
        max (untiltNorm V ξ (j s) : ℝ) (untiltNorm V ξ (j (c.C.monomial ^ L * y)) : ℝ) := by exact_mod_cast h1
    exact h2.trans (max_le_max le_rfl hsm')
  · rw [ea]
    have h1 := SupNormOnBall.untiltNorm_le_max_sub V hN hd (j s) (j (c.C.monomial ^ L * y))
    have h2 : (untiltNorm V ξ (j s) : ℝ) ≤
        max (untiltNorm V ξ (j s - j (c.C.monomial ^ L * y)) : ℝ) (untiltNorm V ξ (j (c.C.monomial ^ L * y)) : ℝ) := by
      exact_mod_cast h1
    exact h2.trans (max_le_max le_rfl hsm')

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.StableNormOnToricChart.pow_le_supOverMoves_and_exists_isMove (hLaurentConstOnBall : LaurentPolynomialValueConstOnBall k) [IsLocalRing k] {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ} {eB m : ℕ} {sB : Fin eB → k}
    {t : Fin m → k} {φB : k →+* k} (hW : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red sB t φB) (hAC : MonicPolynomialsHaveRoots V) (hCy : UntiltFieldIsValued V)
    {N : ℕ} {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t} {l : ℕ} {X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'}
    (hb : IsBase F₀.toEquivariantBoundaryVariety (some N)) (hbig : TubeCoveredByUntiltPoints V t X'.F)
    (hZL : ClosedMoveOfLiftInBall k) (hM : ModelProperties k) (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hPt : ValuativePointProperties k)
    {c : ZariskiChart p F₀.π F₀.X} {E : Finset K'} {f : K'} (hE : ∀ χ ∈ E, IsLaurentMonomial c X'.v χ) (hFR : IsToricSum X' c E f) (hfT : f ∈ toricChart c.A (E : Set K')) (hf0 : f ≠ 0)
    (hAch : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (away (toricChart c.A (E : Set K')) f)) (hAX : spec (away (toricChart c.A (E : Set K')) f) ⊆ X'.F.X)
    (hpi : ∀ w ∈ X'.F.tube (spec (away (toricChart c.A (E : Set K')) f)), idealNorm X'.F.X X'.F.π w = w.v (chartBoundaryGenerator (K' := K') c))
    {J : IdealSheaf k K'} (hJ : IsCoherentIdeal X'.F.X J) {M : ℕ}
    (hJM : ∀ R' ∈ spec (away (toricChart c.A (E : Set K')) f), chartBoundaryGenerator (K' := K') c ^ M ∈ J R')
    {P : UntiltPoint V k K' t} {wP : LocalSeminorm k K'} (hwP : P.LiesOver wP) (hw : wP ∈ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.boundaryTube X'.F (spec (away (toricChart c.A (E : Set K')) f)))
    {j : c.S →+* WittVector p O} {τ : Fin c.n → O} (hl : IsChartLift c (IsScalarTower.toAlgHom k K K') P j τ) :
    wP.v (chartBoundaryGenerator (K' := K') c) ^ M ≤ ClosedOpenMoves.supIdealNormOnMoves V N X' J P false ∧ ∃ Q, IsMove (some N) X' P Q false := by
  have hPu : P ∈ untiltTube (V := V) (t := t) X'.F X'.F.X :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint.mem_untiltTube_of_mem_boundaryTube hwP (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSupNorm.mem_tube_of_subset_of_mem hAX hw)
  obtain ⟨R', hR'A, hcP⟩ := hw.1.2.2
  have hxP := (pos_and_isUnitIn_logCoords_of_mem_tube hM hAX hpi hB hw.1).2
  have hvP := isUnitIn_var_of_mem_tube hM hB hwP hPu
  have hsc0 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V c.C j j := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenMoveReflexivity.near_self V j
  obtain ⟨Q0, hQ0, hlQ0⟩ := hZL K K' p O V κ red eB m sB t φB hW hAC hCy F₀ N l X' hb hbig c P j τ hPu hl j τ hl.2.1
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.liftEquationIsDistinguished_of_isDistinguishedSubTeichmuller (n := c.n) (S := c.S) (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.isDistinguishedSubTeichmuller V) c.C j τ hl.2.1) hsc0
    (by rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenMoveReflexivity.chartDistance_self]; exact zero_le)
  refine ⟨?_, Q0, hQ0⟩
  obtain ⟨wQ, hwQ⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.untiltPointHasSeminorm k t K' p O V hCy Q0
  have hd1 : (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V c.C j j : ℝ) < 1 := by rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenMoveReflexivity.chartDistance_self]; norm_num
  obtain ⟨RQ, hRQ, hcQ⟩ :=
    exists_isCentredAt_away_of_isMove hB hPt hLaurentConstOnBall hCy hE hFR hfT hf0 hwP hwQ hl hlQ0 hsc0 hd1 hQ0 hxP hvP hR'A hcP
  have hbdd : BddAbove {x | ∃ Q : UntiltPoint V k K' t, IsMove (some N) X' P Q false ∧ x = untiltIdealNorm X'.F.X J Q} :=
    ⟨1, by rintro x ⟨Q, -, rfl⟩; exact ClosedOpenMoves.untiltIdealNorm_le_one X'.F.var hJ Q⟩
  have hpv : wQ.v (chartBoundaryGenerator (K' := K') c) = wP.v (chartBoundaryGenerator (K' := K') c) := by
    rw [toFun_chartBoundaryGenerator_eq_untiltNorm hCy hwQ hlQ0, toFun_chartBoundaryGenerator_eq_untiltNorm hCy hwP hl]
  have hpm : chartBoundaryGenerator (K' := K') c ∈ wQ.R := by rw [hwQ.1]; exact (hlQ0.1 _ (Subtype.prop _)).1
  have hARQ : away (toricChart c.A (E : Set K')) f ≤ RQ := (hB.spec_iff.1 hRQ).2.1
  obtain ⟨S, hSf, hSA, ⟨f0, hf0, -⟩, hSJ⟩ := hJ _ hAch hAX
  have hle := (hPt.norm (W := X'.F.X) (J := J) X'.F.var (hAX hRQ) hcQ hSf ⟨f0, hf0⟩
    (fun x hx => hARQ (hSA hx)) (hSJ RQ hRQ)).2
  unfold ClosedOpenMoves.supIdealNormOnMoves
  calc wP.v (chartBoundaryGenerator (K' := K') c) ^ M = wQ.v (chartBoundaryGenerator (K' := K') c ^ M) := by rw [(toFun_pow wQ hpm M).2, hpv]
    _ ≤ idealNorm X'.F.X J wQ := hle _ (hJM RQ hRQ)
    _ = untiltIdealNorm X'.F.X J Q0 := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint.untiltIdealNorm_eq_idealNorm hwQ _ _).symm
    _ ≤ _ := le_csSup hbdd ⟨Q0, hQ0, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.StableNormOnToricChart.supOverMoves_pow_eq_max_of_homogeneous (hLaurentConstOnBall : LaurentPolynomialValueConstOnBall k) [IsLocalRing k] {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ} {eB m : ℕ} {sB : Fin eB → k}
    {t : Fin m → k} {φB : k →+* k} (hW : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red sB t φB) (hAC : MonicPolynomialsHaveRoots V) (hCy : UntiltFieldIsValued V)
    {N : ℕ} {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t} {l : ℕ} {X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'}
    (hb : IsBase F₀.toEquivariantBoundaryVariety (some N)) (hbig : TubeCoveredByUntiltPoints V t X'.F)
    (hBR : SeparatedLiftNearBall.ExistsLiftNearOfMemBallOfSeparated k) (hZL : ClosedMoveOfLiftInBall k) (hM : ModelProperties k) (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hPt : ValuativePointProperties k)
    {c : ZariskiChart p F₀.π F₀.X} {E : Finset K'} {f : K'} (hE : ∀ χ ∈ E, IsLaurentMonomial c X'.v χ) (hFR : IsToricSum X' c E f) (hfT : f ∈ toricChart c.A (E : Set K')) (hf0 : f ≠ 0)
    (hAch : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (away (toricChart c.A (E : Set K')) f)) (hAX : spec (away (toricChart c.A (E : Set K')) f) ⊆ X'.F.X)
    (hpi : ∀ w ∈ X'.F.tube (spec (away (toricChart c.A (E : Set K')) f)), idealNorm X'.F.X X'.F.π w = w.v (chartBoundaryGenerator (K' := K') c))
    {J : IdealSheaf k K'} (hJ : IsCoherentIdeal X'.F.X J) {r : ℕ} (hr : 0 < r) {a : Fin r → c.A} {s : Fin r → c.S}
    (hs : ∀ i, Ideal.Quotient.mk _ (s i) = c.fch.ι (a i)) {χ : Fin r → K'}
    (hχ : ∀ i, IsLaurentMonomial c X'.v (χ i)) (hgA : ∀ i, chartElement (K' := K') c (a i) * χ i ∈ away (toricChart c.A (E : Set K')) f)
    (hJg : ∀ R' ∈ spec (away (toricChart c.A (E : Set K')) f), J R' = spanIn R' (Set.range fun i => chartElement (K' := K') c (a i) * χ i))
    {K₀ M : ℕ} (hK : ∀ i, χ i * chartBoundaryGenerator (K' := K') c ^ K₀ ∈ away (toricChart c.A (E : Set K')) f)
    (hJM : ∀ R' ∈ spec (away (toricChart c.A (E : Set K')) f), chartBoundaryGenerator (K' := K') c ^ M ∈ J R')
    {d : Fin r → ℕ} {T : Fin r → Finset c.S} {D : ℕ} (hdvd : ∀ i, d i ∣ D)
    {aT : c.S → c.A} {L : ℕ} (hL : ∀ i, (K₀ + M) * d i < L)
    (hap : ∀ u : c.S, ∃ y : c.S, Ideal.Quotient.mk _ u - c.fch.ι (aT u) = Ideal.Quotient.mk _ (c.C.monomial ^ L * y))
    (hTq : ∀ i, ∀ (j : c.S →+* WittVector p O) (τ₀ : Fin c.n → O), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V c.C j τ₀ → IsDistinguished V (j (c.C.definingEquation p)) →
      (max (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.supNormOnBall V c.C j (untiltNorm V (j (c.C.definingEquation p)) (j (SupNormOnBall.monomialPow c.C N))) (s i))
          (untiltNorm V (j (c.C.definingEquation p)) (j (∏ i, c.C.coord i ^ c.C.α i)) ^ (K₀ + M))) ^ d i =
        (T i).sup fun u => untiltNorm V (j (c.C.definingEquation p)) (j u))
    {P : UntiltPoint V k K' t} {wP : LocalSeminorm k K'} (hwP : P.LiesOver wP) (hw : wP ∈ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.boundaryTube X'.F (spec (away (toricChart c.A (E : Set K')) f)))
    {j : c.S →+* WittVector p O} {τ : Fin c.n → O} (hl : IsChartLift c (IsScalarTower.toAlgHom k K K') P j τ) :
    (∀ i, ∀ u ∈ T i, wP.v ((χ i ^ d i * chartElement (K' := K') c (aT u)) ^ (D / d i)) ≤ ClosedOpenMoves.supIdealNormOnMoves V N X' J P false ^ D) ∧
    wP.v (chartBoundaryGenerator (K' := K') c ^ ((K₀ + M) * D)) ≤ ClosedOpenMoves.supIdealNormOnMoves V N X' J P false ^ D ∧
    (∃ i, ∃ u ∈ T i, ClosedOpenMoves.supIdealNormOnMoves V N X' J P false ^ D ≤ wP.v ((χ i ^ d i * chartElement (K' := K') c (aT u)) ^ (D / d i))) := by
  classical
  have hPu : P ∈ untiltTube (V := V) (t := t) X'.F X'.F.X :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.GaussPoint.mem_untiltTube_of_mem_boundaryTube hwP (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSupNorm.mem_tube_of_subset_of_mem hAX hw)
  obtain ⟨R', hR'A, hcP⟩ := hw.1.2.2
  have hAR' : away (toricChart c.A (E : Set K')) f ≤ R' := (hB.spec_iff.1 hR'A).2.1
  obtain ⟨he0, hxP⟩ := pos_and_isUnitIn_logCoords_of_mem_tube hM hAX hpi hB hw.1
  have hvP := isUnitIn_var_of_mem_tube hM hB hwP hPu
  have hG := supOverMoves_eq_sup_mul_supBall_of_away hLaurentConstOnBall hW hAC hCy hb hbig hBR hZL hM hB hPt hE hFR hfT hf0 hAX hpi hJ hr hs hχ hgA hJg hwP hw hl
  have hGe := (pow_le_supOverMoves_and_exists_isMove hLaurentConstOnBall hW hAC hCy hb hbig hZL hM hB hPt hE hFR hfT hf0 hAch hAX hpi hJ hJM hwP hw hl).1
  have hepic := (toFun_chartBoundaryGenerator_eq_untiltNorm hCy hwP hl).symm
  have hap' := fun u : c.S => toFun_chartElement_le_max_and_untiltNorm_le_max hCy hwP hl
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.liftEquationIsDistinguished_of_isDistinguishedSubTeichmuller (n := c.n) (S := c.S) (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.isDistinguishedSubTeichmuller V) c.C j τ hl.2.1) u (aT u) (hap u)
  set G := ClosedOpenMoves.supIdealNormOnMoves V N X' J P false with hGdef
  set e := wP.v (chartBoundaryGenerator (K' := K') c) with hedef
  set sb : Fin r → ℝ := fun i => (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.supNormOnBall V c.C j (untiltNorm V (j (c.C.definingEquation p)) (j (SupNormOnBall.monomialPow c.C N))) (s i) : ℝ)
    with hsbdef
  have he1' : e < 1 := by
    have := hw.2; rw [hpi wP hw.1] at this; exact this
  have he1 : e ≤ 1 := he1'.le
  have heL : ∀ i, e ^ L < (e ^ (K₀ + M)) ^ d i := fun i => by
    rw [← pow_mul]; exact pow_lt_pow_right_of_lt_one₀ he0 he1' (hL i)
  have hpm : chartBoundaryGenerator (K' := K') c ∈ wP.R := by rw [hwP.1]; exact (hl.1 _ (Subtype.prop _)).1
  have hsR : ∀ u : c.S, chartElement (K' := K') c (aT u) ∈ wP.R := fun u => by
    rw [hwP.1]; exact (hl.1 _ (aT u).2).1
  have hU : ∀ i, IsUnitIn wP.R (χ i) := fun i => by
    obtain ⟨-, -, -, h, -⟩ := exists_toFun_laurentMonomial_eq_prod_pow c wP hxP hvP (hχ i); exact h
  have hlam : ∀ i, 0 < wP.v (χ i) := fun i =>
    lt_of_le_of_ne (wP.nonneg _) fun h => ((wP.supp _ (hU i).1).1 h.symm) (hU i)
  have hlamK : ∀ i, wP.v (χ i) * e ^ K₀ ≤ 1 := fun i => by
    have h := (hcP.2 _ (hAR' (hK i))).1
    rwa [wP.mul _ (hU i).1 _ (toFun_pow wP hpm K₀).1, (toFun_pow wP hpm K₀).2] at h
  have hlm : ∀ i, wP.v (χ i) * e ^ (K₀ + M) ≤ G := fun i => by
    rw [pow_add, ← mul_assoc]
    calc wP.v (χ i) * e ^ K₀ * e ^ M ≤ 1 * e ^ M :=
          mul_le_mul_of_nonneg_right (hlamK i) (pow_nonneg he0.le _)
      _ = e ^ M := one_mul _
      _ ≤ G := hGe
  have hem : e ^ (K₀ + M) ≤ G :=
    (pow_le_pow_of_le_one he0.le he1 (Nat.le_add_left M K₀)).trans hGe
  have hsbG : ∀ i, wP.v (χ i) * sb i ≤ G := fun i => by
    rw [hG]; exact Finset.le_sup' (fun i => wP.v (χ i) * sb i) (Finset.mem_univ i)
  have hsb0 : ∀ i, 0 ≤ sb i := fun i => NNReal.coe_nonneg _
  have haG : ∀ i, wP.v (χ i) * max (sb i) (e ^ (K₀ + M)) ≤ G := fun i => by
    rw [mul_max_of_nonneg _ _ (wP.nonneg _)]; exact max_le (hsbG i) (hlm i)
  have hq : ∀ i, ((max (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.supNormOnBall V c.C j (untiltNorm V (j (c.C.definingEquation p)) (j (SupNormOnBall.monomialPow c.C N))) (s i))
      (untiltNorm V (j (c.C.definingEquation p)) (j (∏ i, c.C.coord i ^ c.C.α i)) ^ (K₀ + M))) ^ d i : NNReal) =
      (max (sb i) (e ^ (K₀ + M))) ^ d i := fun i => by
    push_cast [NNReal.coe_max]; rw [hepic]
  have hq1 : ∀ i, ∀ u ∈ T i, wP.v (chartElement (K' := K') c (aT u)) ≤ (max (sb i) (e ^ (K₀ + M))) ^ d i :=
    fun i u ht => by
      refine (hap' u).1.trans (max_le ?_
        ((heL i).le.trans (pow_le_pow_left₀ (pow_nonneg he0.le _) (le_max_right _ _) _)))
      rw [← hq i, hTq i j τ hl.2.1
        (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.liftEquationIsDistinguished_of_isDistinguishedSubTeichmuller (n := c.n) (S := c.S) (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.isDistinguishedSubTeichmuller V) c.C j τ hl.2.1)]
      exact NNReal.coe_le_coe.2 (Finset.le_sup (f := fun u => untiltNorm V (j (c.C.definingEquation p)) (j u)) ht)
  have hvf : ∀ i, ∀ u : c.S, wP.v ((χ i ^ d i * chartElement (K' := K') c (aT u)) ^ (D / d i)) =
      (wP.v (χ i) ^ d i * wP.v (chartElement (K' := K') c (aT u))) ^ (D / d i) := fun i u => by
    have h1 := toFun_pow wP (hU i).1 (d i)
    have h3 := toFun_pow wP (mul_mem h1.1 (hsR u)) (D / d i)
    rw [h3.2, wP.mul _ h1.1 _ (hsR u), h1.2]
  have hpowD : ∀ i (z : ℝ), (wP.v (χ i) * z) ^ D = (wP.v (χ i) ^ d i * z ^ d i) ^ (D / d i) :=
    fun i z => by
      rw [← mul_pow, ← pow_mul, Nat.mul_div_cancel' (hdvd i)]
  refine ⟨fun i u ht => ?_, ?_, ?_⟩
  · rw [hvf]
    calc (wP.v (χ i) ^ d i * wP.v (chartElement (K' := K') c (aT u))) ^ (D / d i)
        ≤ (wP.v (χ i) ^ d i * (max (sb i) (e ^ (K₀ + M))) ^ d i) ^ (D / d i) :=
          pow_le_pow_left₀ (mul_nonneg (pow_nonneg (wP.nonneg _) _) (wP.nonneg _))
            (mul_le_mul_of_nonneg_left (hq1 i u ht) (pow_nonneg (wP.nonneg _) _)) _
      _ = (wP.v (χ i) * max (sb i) (e ^ (K₀ + M))) ^ D := (hpowD i _).symm
      _ ≤ G ^ D := pow_le_pow_left₀ (mul_nonneg (wP.nonneg _) (le_max_of_le_left (hsb0 i))) (haG i) _
  · rw [(toFun_pow wP hpm _).2, pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg he0.le _) hem _
  · obtain ⟨i, -, hi⟩ :=
      Finset.exists_mem_eq_sup' ⟨⟨0, hr⟩, Finset.mem_univ _⟩ (fun i => wP.v (χ i) * sb i)
    rw [← hG] at hi
    have hsbe : e ^ (K₀ + M) ≤ sb i := by
      by_contra hlt
      push_neg at hlt
      have := mul_lt_mul_of_pos_left hlt (hlam i)
      linarith [hlm i]
    have hmax : max (sb i) (e ^ (K₀ + M)) = sb i := max_eq_left hsbe
    have hne : (T i).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have h0 := hTq i j τ hl.2.1
        (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.liftEquationIsDistinguished_of_isDistinguishedSubTeichmuller (n := c.n) (S := c.S) (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.isDistinguishedSubTeichmuller V) c.C j τ hl.2.1)
      rw [hemp, Finset.sup_empty, NNReal.bot_eq_zero] at h0
      have h0' := congrArg (fun x : NNReal => (x : ℝ)) h0
      simp only [hq i, hmax, NNReal.coe_zero] at h0'
      have : 0 < sb i ^ d i := by
        by_cases hd0 : d i = 0
        · rw [hd0, pow_zero]; exact one_pos
        · exact pow_pos (lt_of_lt_of_le (pow_pos he0 _) hsbe) _
      linarith
    obtain ⟨u, ht, htm⟩ := Finset.exists_mem_eq_sup (T i) hne fun u => untiltNorm V (j (c.C.definingEquation p)) (j u)
    refine ⟨i, u, ht, ?_⟩
    have h0 := hTq i j τ hl.2.1
      (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.liftEquationIsDistinguished_of_isDistinguishedSubTeichmuller (n := c.n) (S := c.S) (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.isDistinguishedSubTeichmuller V) c.C j τ hl.2.1)
    rw [htm] at h0
    have h0' := congrArg (fun x : NNReal => (x : ℝ)) h0
    simp only [hq i, hmax] at h0'
    have hlt : e ^ L < sb i ^ d i :=
      (heL i).trans_le (pow_le_pow_left₀ (pow_nonneg he0.le _) hsbe _)
    have hle : sb i ^ d i ≤ wP.v (chartElement (K' := K') c (aT u)) := by
      have h2 := (hap' u).2
      rw [← h0'] at h2
      exact (le_max_iff.1 h2).resolve_right (not_le.2 hlt)
    rw [hvf, hi, hpowD]
    exact pow_le_pow_left₀ (mul_nonneg (pow_nonneg (wP.nonneg _) _) (pow_nonneg (hsb0 i) _))
      (mul_le_mul_of_nonneg_left hle (pow_nonneg (wP.nonneg _) _)) _

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.StableNormOnToricChart
