import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.ComapSubringChartMonomials
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.LinkedChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.LocalizedDoubleChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TiltProductData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.ReductionModPMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableBlowupWindow
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RationalPowerIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltPairChartBasis
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.InvertibleBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.QuasiProjectiveSections
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorFrames
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.AdjoinInverseHomogeneousPart
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.LocallyTrivialOverCharts
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.TorusTorsorChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FormalEtaleLifting
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CubeFrames
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ChartLiftBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.LocalProductDescent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.DoubleChartCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.GradedDoubleChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.AwayCharts
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdjoinInverseChart
open scoped BigOperators

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TransitionMatrices

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight)

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  {Vp : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb]
  {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {FV : EquivariantBoundaryVariety Λ KV j}
  {TD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltProductData Vp Λ kb red KV t j FV} {ek : IsSurjectiveReductionWithKernel p red t}

theorem isLocalizedDoubleChart (CD : TiltChart TD ek) : LocalizedDoubleChart.IsLocalizedDoubleChart TD CD.D CD.g CD.hb :=
  ⟨CD.mem, CD.g_ne, CD.hR, CD.hb_ne, CD.hRb, CD.hκ⟩

noncomputable def tiltChartAlgebraInclusion (CD : TiltChart TD ek) : TD.AAb →ₐ[kb] CD.D.Rb :=
  Subalgebra.inclusion (LocalizedDoubleChart.le_of_eq_away (isLocalizedDoubleChart CD).tiltAffineRing_eq_away)

theorem coe_tiltChartAlgebraInclusion (CD : TiltChart TD ek) (b : TD.AAb) : ((tiltChartAlgebraInclusion CD b : CD.D.Rb) : TD.Kb) = b := rfl

def monomialWeight (TD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltProductData Vp Λ kb red KV t j FV) : Fin (j + TD.r) → ℤ :=
  ∑ i, TD.α i • torusWeight j TD.r i

theorem pow_mem_piece {k K : Type u} [CommRing k] [Field K] [Algebra k K] {jj : ℕ} (G : TorusGrading k K jj) {x : K}
    {l : Fin jj → ℤ} (hx : x ∈ G.pc l) (n : ℕ) : x ^ n ∈ G.pc (n • l) := by
  induction n with
  | zero => simpa using G.one
  | succ n ih =>
    have := G.mul _ _ _ _ ih hx
    rwa [← pow_succ, ← succ_nsmul] at this

theorem prod_coord_pow_mem_piece : ∏ i, TD.coord i ^ TD.α i ∈ TD.T.F.G.pc (monomialWeight TD) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hXw, -⟩ := TD.clauses
  unfold monomialWeight
  induction (Finset.univ : Finset (Fin TD.r)) using Finset.induction_on with
  | empty => simpa using TD.T.F.G.one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact TD.T.F.G.mul _ _ _ _ (pow_mem_piece _ (hXw i).1 _) ih

theorem prod_coord_pow_mem_affineRing {D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart (p := p) Λ TD.Kh kb TD.Kb} {g : TD.AA} {hb : TD.AAb}
    (H : LocalizedDoubleChart.IsLocalizedDoubleChart TD D g hb) : ∏ i, TD.coord i ^ TD.α i ∈ D.R := by
  rw [← coe_chartMonomial]; exact LocalizedDoubleChart.le_of_eq_away H.affineRing_eq_away (chartMonomial TD).2

set_option maxHeartbeats 1600000 in
theorem exists_homogeneous_numerator (CD : TiltChart TD ek) {wa : Fin (j + TD.r) → ℤ} (hwa : (CD.hb : TD.Kb) ∈ TD.T.Fb.G.pc wa)
    (a₀ : CD.zc.A) {l : Fin j → ℤ} (hs : ((a₀ : CD.zc.A) : KV) ∈ FV.G.pc l) :
    ∃ (n : ℕ) (A' : TD.AA) (B : TD.AAb), (B : TD.Kb) ∈ TD.T.Fb.G.pc (extendWeight j TD.r l + n • wa) ∧
      TD.residueEquiv (Ideal.Quotient.mk _ A') = Ideal.Quotient.mk _ B ∧
      CD.q (ofChartAlgebra p CD.zc CD.P.J CD.P.numUnmatched a₀) * Ideal.Quotient.mk _ (tiltChartAlgebraInclusion CD CD.hb) ^ n =
        Ideal.Quotient.mk _ (tiltChartAlgebraInclusion CD B) ∧
      ∀ Q : Ideal TD.AA, Q.IsPrime → CD.g ∉ Q → chartMonomial TD ∈ Q →
        IsUnitIn (localizationAt TD.AA Q) (TD.ι (a₀ : KV)) → A' ∉ Q := by
  classical
  have H := isLocalizedDoubleChart CD
  obtain ⟨-, -, -, -, -, -, -, -, -, hιg, -, -, hAAinv, -, -, -, -, -, -, -, hκg, hκg', -⟩ := TD.clauses
  obtain ⟨a, ha_w, hκa⟩ := hκg' wa CD.hb hwa
  have hga : Ideal.Quotient.mk (Ideal.span {∏ i, TD.XA i ^ TD.α i}) CD.g = Ideal.Quotient.mk _ a :=
    TD.residueEquiv.injective (by rw [CD.hκ, hκa])
  rw [Ideal.Quotient.eq] at hga
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hga
  obtain ⟨ψ, hψc⟩ : ∃ ψ : CD.D.R, (ψ : TD.Kh) = TD.ι (a₀ : KV) := ⟨⟨_, embedding_mem_affineRing CD _ a₀.2⟩, rfl⟩
  have hψw : (ψ : TD.Kh) ∈ TD.T.F.G.pc (extendWeight j TD.r l) := by rw [hψc]; exact hιg l _ hs
  obtain ⟨n, A, hA⟩ := LocalizedDoubleChart.exists_pow_mul_eq_of_away H.hg H.affineRing_eq_away ψ
  obtain ⟨S, hS⟩ := sub_dvd_pow_sub_pow CD.g a n
  have hAR : ∀ x : TD.AA, (x : TD.Kh) ∈ CD.D.R := fun x => LocalizedDoubleChart.le_of_eq_away H.affineRing_eq_away x.2
  obtain ⟨z₀, hz₀⟩ : ∃ z₀ : TD.Kh, z₀ = -((ψ : TD.Kh) * (S : TD.Kh) * (c : TD.Kh)) := ⟨_, rfl⟩
  have hz₀R : z₀ ∈ CD.D.R := hz₀ ▸ neg_mem (mul_mem (mul_mem ψ.2 (hAR S)) (hAR c))
  have hrel : (ψ : TD.Kh) * (a : TD.Kh) ^ n = A + (∏ i, TD.coord i ^ TD.α i) * z₀ := by
    have e1 : ((CD.g : TD.Kh) - a) = c * ∏ i, TD.coord i ^ TD.α i := by
      have h := congrArg (fun x : TD.AA => (x : TD.Kh)) hc
      push_cast at h
      exact h.symm
    have e2 : (CD.g : TD.Kh) ^ n - (a : TD.Kh) ^ n = ((CD.g : TD.Kh) - a) * S := by exact_mod_cast hS
    rw [hz₀, ← hA]
    linear_combination (-(ψ : TD.Kh)) * e2 + (-((ψ : TD.Kh) * S)) * e1
  obtain ⟨fA, hfA, hfAs⟩ := exists_finsupp_sum_piece_of_mem TD.T.F.G hAAinv A.2
  obtain ⟨fz, hfz, hfzs⟩ := exists_finsupp_sum_piece_of_mem TD.T.F.G CD.invR hz₀R
  obtain ⟨E, hE⟩ : ∃ E, E = extendWeight j TD.r l + n • wa := ⟨_, rfl⟩
  have hhw : (ψ : TD.Kh) * (a : TD.Kh) ^ n ∈ TD.T.F.G.pc E := hE ▸ TD.T.F.G.mul _ _ _ _ hψw (pow_mem_piece _ ha_w n)
  have hext := eq_apply_add_mul_apply_of_eq_sum_add_mul_sum TD.T.F.G fA fz (fun l => (hfA l).1) (fun l => (hfz l).1) prod_coord_pow_mem_piece hhw
    (by rw [hfAs, hfzs]; exact hrel)
  obtain ⟨A', hA'c⟩ : ∃ A' : TD.AA, (A' : TD.Kh) = fA E := ⟨⟨fA E, (hfA E).2⟩, rfl⟩
  obtain ⟨B, hBw, hκB⟩ := hκg E A' (hA'c ▸ (hfA E).1)
  refine ⟨n, A', B, hE ▸ hBw, hκB, ?_, ?_⟩
  · have hz'R : fz (E - monomialWeight TD) ∈ CD.D.R := (hfz _).2
    have eR : ψ * (⟨a, LocalizedDoubleChart.le_of_eq_away H.affineRing_eq_away a.2⟩ : CD.D.R) ^ n =
        ⟨(A' : TD.Kh), LocalizedDoubleChart.le_of_eq_away H.affineRing_eq_away A'.2⟩ +
          ⟨∏ i, TD.coord i ^ TD.α i, prod_coord_pow_mem_affineRing H⟩ * ⟨_, hz'R⟩ := Subtype.ext (by push_cast; rw [hA'c]; exact hext)
    have hX0 : LocalizedDoubleChart.ringToTiltQuotient H ⟨∏ i, TD.coord i ^ TD.α i, prod_coord_pow_mem_affineRing H⟩ = 0 := LocalizedDoubleChart.reductionToTilt_coordMonomial H _ rfl
    have ha' : LocalizedDoubleChart.ringToTiltQuotient H ⟨a, LocalizedDoubleChart.le_of_eq_away H.affineRing_eq_away a.2⟩ = Ideal.Quotient.mk _ (tiltChartAlgebraInclusion CD CD.hb) := by
      rw [LocalizedDoubleChart.reductionToTilt_chartAlgebra, hκa, LocalizedDoubleChart.tiltQuotientMap_mk]; rfl
    have hA'' : LocalizedDoubleChart.ringToTiltQuotient H ⟨(A' : TD.Kh), LocalizedDoubleChart.le_of_eq_away H.affineRing_eq_away A'.2⟩ = Ideal.Quotient.mk _ (tiltChartAlgebraInclusion CD B) := by
      rw [LocalizedDoubleChart.reductionToTilt_chartAlgebra, hκB, LocalizedDoubleChart.tiltQuotientMap_mk]; rfl
    obtain ⟨xb, hxb⟩ := LocalizedDoubleChart.exists_tiltCounterpart H ψ
    have hq : CD.q (ofChartAlgebra p CD.zc CD.P.J CD.P.numUnmatched a₀) = LocalizedDoubleChart.ringToTiltQuotient H ψ := by
      rw [LocalizedDoubleChart.reductionToTilt_of_counterpart H ψ xb hxb]; exact CD.q_S a₀ xb (by rw [← hψc]; exact hxb)
    have key : LocalizedDoubleChart.ringToTiltQuotient H ψ * LocalizedDoubleChart.ringToTiltQuotient H ⟨a, LocalizedDoubleChart.le_of_eq_away H.affineRing_eq_away a.2⟩ ^ n =
        LocalizedDoubleChart.ringToTiltQuotient H ⟨(A' : TD.Kh), LocalizedDoubleChart.le_of_eq_away H.affineRing_eq_away A'.2⟩ := by
     calc LocalizedDoubleChart.ringToTiltQuotient H ψ * LocalizedDoubleChart.ringToTiltQuotient H ⟨a, LocalizedDoubleChart.le_of_eq_away H.affineRing_eq_away a.2⟩ ^ n
        = LocalizedDoubleChart.ringToTiltQuotient H (ψ * (⟨a, LocalizedDoubleChart.le_of_eq_away H.affineRing_eq_away a.2⟩ : CD.D.R) ^ n) := by rw [map_mul, map_pow]
      _ = LocalizedDoubleChart.ringToTiltQuotient H (⟨(A' : TD.Kh), LocalizedDoubleChart.le_of_eq_away H.affineRing_eq_away A'.2⟩ +
          ⟨∏ i, TD.coord i ^ TD.α i, prod_coord_pow_mem_affineRing H⟩ * ⟨_, hz'R⟩) := by rw [eR]
      _ = _ := by rw [RingHom.map_add, map_mul, hX0, zero_mul, add_zero]
    rw [ha', hA''] at key
    rw [hq]; exact key
  · intro Q hQ hgQ hXQ hU
    have := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.AdjoinInverseChart.isLocalRing_localizationAt (k := Λ) hQ
    have haQ : a ∉ Q := by
      intro haQ
      apply hgQ
      have : CD.g - a ∈ Q := by rw [← hc]; exact Q.mul_mem_left _ hXQ
      simpa using Q.add_mem this haQ
    have hle := affineRing_le_localizationAt CD hQ hgQ
    have hUa : IsUnitIn (localizationAt TD.AA Q) (a : TD.Kh) := (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isUnitIn_localizationAt_iff hQ a).2 haQ
    have hUψ : IsUnitIn (localizationAt TD.AA Q) ((ψ : TD.Kh) * (a : TD.Kh) ^ n) := by
      rw [hψc]
      refine isUnitIn_of_isUnit (x := ⟨_, mul_mem hU.1 (pow_mem hUa.1 n)⟩) ?_
      have u1 := isUnit_of_isUnitIn (x := ⟨_, hU.1⟩) hU
      have u2 := isUnit_of_isUnitIn (x := ⟨_, hUa.1⟩) hUa
      have : (⟨_, mul_mem hU.1 (pow_mem hUa.1 n)⟩ : localizationAt TD.AA Q) = ⟨_, hU.1⟩ * ⟨_, hUa.1⟩ ^ n :=
        Subtype.ext (by simp)
      rw [this]; exact u1.mul (u2.pow n)
    have hnon : ¬ IsUnit (⟨(∏ i, TD.coord i ^ TD.α i) * fz (E - monomialWeight TD),
        mul_mem (hle (prod_coord_pow_mem_affineRing H)) (hle (hfz _).2)⟩ : localizationAt TD.AA Q) := by
      intro hu
      have hu' := isUnitIn_of_isUnit hu
      apply (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isUnitIn_localizationAt_iff hQ (chartMonomial TD)).1 _ hXQ
      rw [coe_chartMonomial]
      refine ⟨hle (prod_coord_pow_mem_affineRing H), fun h0 => hu'.2.1 (by simp [h0]), ?_⟩
      have e : (∏ i, TD.coord i ^ TD.α i)⁻¹ = fz (E - monomialWeight TD) * ((∏ i, TD.coord i ^ TD.α i) * fz (E - monomialWeight TD))⁻¹ := by
        have hz0 : fz (E - monomialWeight TD) ≠ 0 := fun h0 => hu'.2.1 (by simp [h0])
        rw [mul_inv, ← mul_assoc, mul_comm (fz _), mul_assoc, mul_inv_cancel₀ hz0, mul_one]
      rw [e]; exact mul_mem (hle (hfz _).2) hu'.2.2
    refine (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.AwayLocalization.isUnitIn_localizationAt_iff hQ A').1 ?_
    have hA'eq : (A' : TD.Kh) = (ψ : TD.Kh) * (a : TD.Kh) ^ n - (∏ i, TD.coord i ^ TD.α i) * fz (E - monomialWeight TD) := by
      rw [hext, hA'c]; ring
    have hA'mem : (A' : TD.Kh) ∈ localizationAt TD.AA Q := hle (LocalizedDoubleChart.le_of_eq_away H.affineRing_eq_away A'.2)
    refine isUnitIn_of_isUnit (x := ⟨_, hA'mem⟩) ?_
    by_contra hn
    have hsum := IsLocalRing.nonunits_add hn hnon
    apply hsum
    have : (⟨_, hA'mem⟩ : localizationAt TD.AA Q) + ⟨_, mul_mem (hle (prod_coord_pow_mem_affineRing H)) (hle (hfz _).2)⟩ =
        ⟨_, hUψ.1⟩ := Subtype.ext (by push_cast; rw [hA'eq]; ring)
    rw [this]; exact isUnit_of_isUnitIn hUψ

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.TransitionMatrices
