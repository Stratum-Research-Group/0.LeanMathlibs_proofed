import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MovesAndReductions
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.WittVectorAdicComplete
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdicCompleteSpanTeichmuller
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GaussNormProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.WittChartLifts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.NearnessViaTeichmullerSpan
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MoveLiftExistence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdicFormallyEtaleLift
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.FormalExpansionChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.LogLift
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.PAdicPBasisLifting
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SharpSurjective
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.ReductionWithLiftedGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MoveLiftsAndReductions
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussQuotientTeichmuller
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussNormInf
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SupGaussDecomposition
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.WindowLemmaOpenBall
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.PowerSeriesDistinguishedLocal
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.JacobianBallPoint
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussNormLaurent
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogLiftFunctoriality
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveLiftExists

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance NNReal WittVector

universe u w'

variable {p : ℕ} [hp : Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem isAdicClosed_span_teichmuller (d : O) :
    NilpotentLifting.IsAdicClosed (Ideal.span ({(p : WittVector p O), WittVector.teichmuller p d} : Set (WittVector p O)))
      (Ideal.span {WittVector.teichmuller p d}) := by
  refine le_antisymm (fun x hx => ?_) (le_iInf fun m => le_sup_left)
  rw [Submodule.mem_iInf] at hx
  rw [Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.WittVectorTeichmullerExpansion.mem_span_teichmuller_iff]
  intro i
  have hle : Ideal.span ({(p : WittVector p O), WittVector.teichmuller p d} : Set (WittVector p O)) ^ ((i + 1) + 1) ≤
      Ideal.span {(p : WittVector p O)} ^ (i + 1) ⊔ Ideal.span {WittVector.teichmuller p d} := by
    rw [Ideal.span_insert]
    refine (Ideal.sup_pow_add_le_pow_sup_pow).trans (sup_le_sup_left ?_ _)
    rw [pow_one]
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (hx ((i + 1) + 1))
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 (hle hz)
  have hyv : y + v ∈ Ideal.span {WittVector.teichmuller p d} := Ideal.add_mem _ hy hv
  obtain ⟨c, hc⟩ := (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.FormallyEtaleAdicLift.mem_span_singleton_pow_iff_pow_dvd _ u (i + 1)).1 hu
  have hu0 : ∀ k < i + 1, u.coeff k = 0 := fun k hk => by
    rw [hc, mul_comm]; exact WittVector.mul_pow_charP_coeff_zero _ hk
  have htr : WittVector.truncate (i + 1) u = 0 := by
    ext ⟨k, hk⟩
    rw [TruncatedWittVector.coeff_zero, WittVector.coeff_truncate]
    exact hu0 k hk
  have hsum : y + z = (y + v) + u := by rw [← huv]; ring
  have hco : ∀ q : WittVector p O, q.coeff i =
      TruncatedWittVector.coeff (⟨i, Nat.lt_succ_self i⟩ : Fin (i + 1)) (WittVector.truncate (i + 1) q) :=
    fun q => (WittVector.coeff_truncate q (⟨i, Nat.lt_succ_self i⟩ : Fin (i + 1))).symm
  have hcoeff : (y + z).coeff i = (y + v).coeff i := by
    rw [hsum, hco ((y + v) + u), hco (y + v), map_add (WittVector.truncate (i + 1)) (y + v) u, htr, add_zero]
  rw [hcoeff]
  exact (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.WittVectorTeichmullerExpansion.mem_span_teichmuller_iff d (y + v)).1 hyv i

theorem formalEtaleTarget_span_teichmuller (V : PerfectCompleteValuation p O) (d : O) (h0 : d ≠ 0) (h1 : V.v d < 1) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FormalEtaleTarget p (Ideal.span ({(p : WittVector p O), WittVector.teichmuller p d} : Set (WittVector p O)))
      (Ideal.span {WittVector.teichmuller p d}) :=
  ⟨Submodule.fg_span (Set.toFinite _), Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.FormallyEtaleAdicLift.isAdicComplete_span_p_teichmuller V (wittIsAdicComplete V) d h0 h1,
    ⟨1, by rw [pow_one]; exact Ideal.subset_span (by simp)⟩,
    Ideal.span_le.2 (by rw [Set.singleton_subset_iff]; exact Ideal.subset_span (by simp)), isAdicClosed_span_teichmuller d⟩

variable {nB : ℕ} {SB : Type w'} [CommRing SB]

theorem exists_unit_map_monomial_pow_eq_teichmuller_mul (V : PerfectCompleteValuation p O) (CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB) (N : ℕ) (j : SB →+* WittVector p O)
    (τ : Fin nB → O) (hj : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V CB j τ) :
    ∃ W : (WittVector p O)ˣ, j (∏ l, CB.coord l ^ (N * CB.α l)) =
      WittVector.teichmuller p ((∏ i, τ i ^ CB.α i) ^ N) * (W : WittVector p O) := by
  have key : ∀ l, ∃ W : (WittVector p O)ˣ, (j (CB.coord l)) ^ (N * CB.α l) =
      WittVector.teichmuller p (τ l ^ (N * CB.α l)) * (W : WittVector p O) := by
    intro l
    by_cases hl : l ∈ CB.xs
    · obtain ⟨w, hw, he⟩ := hj.1 l hl
      refine ⟨hw.unit ^ (N * CB.α l), ?_⟩
      rw [he, mul_pow, map_pow, Units.val_pow_eq_pow_val, IsUnit.unit_spec]
    · refine ⟨1, ?_⟩
      rw [CB.α_zero l hl]
      simp
  choose W hW using key
  refine ⟨∏ l, W l, ?_⟩
  rw [map_prod, Units.coe_prod]
  simp_rw [map_pow, hW]
  rw [Finset.prod_mul_distrib]
  congr 1
  rw [← map_prod, ← map_pow, ← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [← pow_mul, mul_comm]

theorem v_prod_pow_exponent_pow_ne_zero (V : PerfectCompleteValuation p O) (CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB) (j : SB →+* WittVector p O) (τ : Fin nB → O)
    (hj : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V CB j τ) (N : ℕ) : V.v ((∏ i, τ i ^ CB.α i) ^ N) ≠ 0 := by
  intro h
  rw [map_pow] at h
  exact hj.2.1 (V.eq_zero _ (pow_eq_zero_iff'.mp h).1)

theorem v_prod_pow_exponent_pow_lt_one (V : PerfectCompleteValuation p O) (CB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p nB SB) (j : SB →+* WittVector p O) (τ : Fin nB → O)
    (hj : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V CB j τ) (N : ℕ) (hN : 1 ≤ N) : V.v ((∏ i, τ i ^ CB.α i) ^ N) < 1 := by
  rw [map_pow]
  exact pow_lt_one₀ zero_le hj.2.2 (by omega)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MoveLiftExists

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance NNReal

universe u w'

theorem moveLiftExists {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (V : PerfectCompleteValuation p O) (nB : ℕ) (SB : Type w') [CommRing SB] : MoveLiftExists V nB SB := by
  intro _ CB N j τ β hN hj _
  obtain ⟨W, hW⟩ := MoveLiftExists.exists_unit_map_monomial_pow_eq_teichmuller_mul V CB N j τ hj
  have hne : (∏ i, τ i ^ CB.α i) ^ N ≠ 0 := fun h => MoveLiftExists.v_prod_pow_exponent_pow_ne_zero V CB j τ hj N (by rw [h, map_zero])
  have hlt := MoveLiftExists.v_prod_pow_exponent_pow_lt_one V CB j τ hj N hN
  let I : Ideal (WittVector p O) := Ideal.span {WittVector.teichmuller p ((∏ i, τ i ^ CB.α i) ^ N)}
  have hT := MoveLiftExists.formalEtaleTarget_span_teichmuller V _ hne hlt
  let tgt : Fin nB → WittVector p O := fun i =>
    j (CB.coord i) + j (CB.logFactor i) * j (∏ l, CB.coord l ^ (N * CB.α l)) * WittVector.teichmuller p (β i)
  let φ : MvPolynomial (Fin nB) ℤ →+* WittVector p O := MvPolynomial.eval₂Hom (Int.castRingHom _) tgt
  have hmem : ∀ i, tgt i - j (CB.coord i) ∈ I := by
    intro i
    rw [Ideal.mem_span_singleton]
    refine ⟨j (CB.logFactor i) * (W : WittVector p O) * WittVector.teichmuller p (β i), ?_⟩
    simp only [tgt, hW]
    ring
  have hcomp : ((Ideal.Quotient.mk I).comp j).comp CB.τ = (Ideal.Quotient.mk I).comp φ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      exact RingHom.congr_fun (RingHom.ext_int ((((Ideal.Quotient.mk I).comp j).comp CB.τ).comp MvPolynomial.C)
        (((Ideal.Quotient.mk I).comp φ).comp MvPolynomial.C)) r
    · intro i
      simp only [RingHom.comp_apply, φ, MvPolynomial.eval₂Hom_X']
      rw [Ideal.Quotient.eq, ← neg_sub]
      exact I.neg_mem (hmem i)
  obtain ⟨η, ⟨hη1, hη2⟩, -⟩ :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartLiftsUniquely nB SB CB (WittVector p O) _ I hT φ ((Ideal.Quotient.mk I).comp j) hcomp
  have ht : ∀ i, η (CB.coord i) = tgt i := fun i => by
    show η (CB.τ (MvPolynomial.X i)) = tgt i
    rw [← RingHom.comp_apply, hη1]
    exact MvPolynomial.eval₂Hom_X' _ _ _
  have hdiff : ∀ s, η s - j s ∈ I := fun s => by
    rw [← Ideal.Quotient.eq]
    exact RingHom.congr_fun hη2 s
  have hnear : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V CB j η := by
    refine Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltNormEstimates.isNear_of_sub_mem_span _ hlt fun s => ?_
    refine Ideal.span_le.2 ?_ (hdiff s)
    rw [Set.singleton_subset_iff]
    exact Ideal.subset_span (by simp)
  have hKL : ∀ s, η s - j s ∈ Ideal.span {j (∏ l, CB.coord l ^ (N * CB.α l))} := fun s => by
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (hdiff s)
    rw [Ideal.mem_span_singleton, hW]
    refine ⟨((W⁻¹ : (WittVector p O)ˣ) : WittVector p O) * c, ?_⟩
    rw [hc, mul_assoc, ← mul_assoc (W : WittVector p O), Units.mul_inv, one_mul]
  have hlift : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsLift V CB η τ := by
    refine ⟨fun i hi => ?_, hj.2.1, hj.2.2⟩
    obtain ⟨w, hw, he⟩ := hj.1 i hi
    refine ⟨w * (1 + WittVector.teichmuller p ((∏ i, τ i ^ CB.α i) ^ N) *
      ((W : WittVector p O) * WittVector.teichmuller p (β i))),
      hw.mul (Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.ExistsMoveLift.isUnit_one_add_teichmuller_mul V _ hlt _), ?_⟩
    rw [ht i]
    simp only [tgt]
    rw [hW]
    unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.logFactor
    rw [if_pos hi, he]
    ring
  have hD := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished V nB SB CB η τ hlift
  obtain ⟨hTm, hmul, -, -, -, -, -, -, -, hunit, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V _ hD
  have hν : ∀ i, untiltNorm V (η (CB.definingEquation p)) (j (CB.logFactor i)) ≠ 0 := by
    intro i
    unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.logFactor
    split_ifs with hi
    · obtain ⟨w, hw, he⟩ := hj.1 i hi
      rw [he, hmul, hTm, hunit w hw, mul_one]
      intro h0
      apply hj.2.1
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [V.eq_zero _ h0]
      exact zero_pow (by have := CB.α_pos i hi; omega)
    · rw [map_one, hunit 1 isUnit_one]
      exact one_ne_zero
  refine ⟨η, ⟨hnear, ht⟩, hlift, hD, hnear, ?_, hKL⟩
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance
  rw [NNReal.mul_finset_sup]
  refine Finset.sup_congr rfl fun i _ => ?_
  rw [ht i]
  simp only [tgt, add_sub_cancel_left]
  rw [hW, hmul, hmul, hmul, hTm, hTm, hunit _ W.isUnit, mul_one, mul_assoc, mul_div_cancel_left₀ _ (hν i),
    map_pow]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
