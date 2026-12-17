import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TorsorAlgebraToQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.DoubleChartCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TiltFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousOutside end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousOutside

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.LocalizedDoubleChart end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.LocalizedDoubleChart

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.LocalizedDoubleChart

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousOutside  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
  {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {FV : EquivariantBoundaryVariety Λ KV j}
  {TD : TiltProductData Vp Λ kb red KV t j FV} {D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart (p := p) Λ TD.Kh kb TD.Kb} {g : TD.AA} {hb : TD.AAb}
  {zc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p (pullback FV.X FV.π) FV.X}

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.LocalizedDoubleChart.fiberCoordCounterpart (H : IsLocalizedDoubleChart TD D g hb) (P : ProductDoubleChartOverData FV TD.T.F.G TD.ι TD.coord D zc) (k : Fin P.e) : D.Rb :=
  Classical.choose (exists_tiltCounterpart H (P.phi k))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.LocalizedDoubleChart.correspondModUniformizer_extraCoord (H : IsLocalizedDoubleChart TD D g hb) (P : ProductDoubleChartOverData FV TD.T.F.G TD.ι TD.coord D zc) (k : Fin P.e) :
    CorrespondModUniformizer TD g hb (P.phi k : TD.Kh) (fiberCoordCounterpart H P k : TD.Kb) :=
  Classical.choose_spec (exists_tiltCounterpart H (P.phi k))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.LocalizedDoubleChart.ringToTiltQuotient_inv_mem_range (H : IsLocalizedDoubleChart TD D g hb) (P : ProductDoubleChartOverData FV TD.T.F.G TD.ι TD.coord D zc)
    {x : D.R} {v : ↥P.J ⊕ Fin P.numUnmatched} (hx : ringToTiltQuotient H x = torsorAlgebraToQuotient H P (torsorVar p zc.C P.J P.numUnmatched v)) (y : D.R)
    (hxy : (y : TD.Kh) * x = 1) : ringToTiltQuotient H y ∈ Set.range (torsorAlgebraToQuotient H P) := by
  have hu := isUnit_torsorVar P v
  have h1 : ringToTiltQuotient H y * ringToTiltQuotient H x = 1 := by rw [← map_mul, show y * x = 1 from Subtype.ext hxy, map_one]
  have h2 : ringToTiltQuotient H x * torsorAlgebraToQuotient H P ↑hu.unit⁻¹ = 1 := by rw [hx, ← map_mul, IsUnit.mul_val_inv, map_one]
  exact ⟨_, (left_inv_eq_right_inv h1 h2).symm⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.LocalizedDoubleChart.coe_ne_zero_of_isUnit {x : D.R} (hx : IsUnit x) : (x : TD.Kh) ≠ 0 := fun h0 =>
  hx.ne_zero (Subtype.ext h0)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.LocalizedDoubleChart.ringToTiltQuotient_embedding_mem_adjoin (H : IsLocalizedDoubleChart TD D g hb) (P : ProductDoubleChartOverData FV TD.T.F.G TD.ι TD.coord D zc)
    (a : zc.A) (h : TD.ι (a : KV) ∈ D.R) :
    ringToTiltQuotient H ⟨TD.ι (a : KV), h⟩ ∈ Algebra.adjoin kb (Set.range (torsorAlgebraToQuotient H P) ∪
      Set.range (fun k => Ideal.Quotient.mk (Ideal.span {D.πRb}) (fiberCoordCounterpart H P k))) := by
  have e : (⟨TD.ι (a : KV), h⟩ : D.R) = chartSubalgebraToRing P a := rfl
  rw [e, ← torsorAlgebraToQuotient_ofChartAlgebra H P a]
  exact Algebra.subset_adjoin (Or.inl ⟨_, rfl⟩)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.LocalizedDoubleChart.ringToTiltQuotient_mem_adjoin_of_mem_baseAlgebra (H : IsLocalizedDoubleChart TD D g hb) (P : ProductDoubleChartOverData FV TD.T.F.G TD.ι TD.coord D zc)
    (z : TD.Kh) (hz : z ∈ P.B₀) :
    ringToTiltQuotient H ⟨z, mem_affineRing_of_mem_base P z hz⟩ ∈ Algebra.adjoin kb (Set.range (torsorAlgebraToQuotient H P) ∪
      Set.range (fun k => Ideal.Quotient.mk (Ideal.span {D.πRb}) (fiberCoordCounterpart H P k))) := by
  generalize mem_affineRing_of_mem_base P z hz = hR
  have hle : ∀ x ∈ P.B₀, x ∈ D.R := mem_affineRing_of_mem_base P
  rw [P.hB₀] at hz hle
  revert hR
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    intro h
    rcases hx with ((⟨a, -, rfl⟩ | ⟨i, hi, rfl | rfl⟩) | ⟨i, hi, rfl | rfl⟩) | ⟨k, rfl⟩
    · exact ringToTiltQuotient_embedding_mem_adjoin H P a h
    · refine Algebra.subset_adjoin (Or.inl ⟨torsorVar p zc.C P.J P.numUnmatched (Sum.inl (P.μ ⟨i, hi⟩)), ?_⟩)
      rw [torsorAlgebraToQuotient_torsorVar]
      show ringToTiltQuotient H (P.lam (P.μ.symm (P.μ ⟨i, hi⟩)).1) = _
      rw [Equiv.symm_apply_apply]
    · refine Algebra.subset_adjoin (Or.inl (ringToTiltQuotient_inv_mem_range H P (x := P.lam i)
        (v := Sum.inl (P.μ ⟨i, hi⟩)) ?_ _ (inv_mul_cancel₀ (coe_ne_zero_of_isUnit (P.hlam i hi).1))))
      rw [torsorAlgebraToQuotient_torsorVar]
      show _ = ringToTiltQuotient H (P.lam (P.μ.symm (P.μ ⟨i, hi⟩)).1)
      rw [Equiv.symm_apply_apply]
    · have e : (⟨TD.coord i, h⟩ : D.R) = coordInRing P ⟨i, hi⟩ := Subtype.ext (unmatchedCoord_spec P ⟨i, hi⟩).1.symm
      refine Algebra.subset_adjoin (Or.inl ⟨torsorVar p zc.C P.J P.numUnmatched
        (Sum.inr (Fintype.equivFin {i : Fin TD.r // i ∉ P.I} ⟨i, hi⟩)), ?_⟩)
      rw [torsorAlgebraToQuotient_torsorVar, e]
      show ringToTiltQuotient H (coordInRing P ((Fintype.equivFin {i : Fin TD.r // i ∉ P.I}).symm
        (Fintype.equivFin {i : Fin TD.r // i ∉ P.I} ⟨i, hi⟩))) = _
      rw [Equiv.symm_apply_apply]
    · refine Algebra.subset_adjoin (Or.inl (ringToTiltQuotient_inv_mem_range H P (x := coordInRing P ⟨i, hi⟩)
        (v := Sum.inr (Fintype.equivFin {i : Fin TD.r // i ∉ P.I} ⟨i, hi⟩)) ?_ _ ?_))
      · rw [torsorAlgebraToQuotient_torsorVar]
        show _ = ringToTiltQuotient H (coordInRing P ((Fintype.equivFin {i : Fin TD.r // i ∉ P.I}).symm
          (Fintype.equivFin {i : Fin TD.r // i ∉ P.I} ⟨i, hi⟩)))
        rw [Equiv.symm_apply_apply]
      · have h0 := coe_ne_zero_of_isUnit (unmatchedCoord_spec P ⟨i, hi⟩).2
        rw [(unmatchedCoord_spec P ⟨i, hi⟩).1] at h0 ⊢
        exact inv_mul_cancel₀ h0
    · refine Algebra.subset_adjoin (Or.inr ⟨k, ?_⟩)
      exact (reductionToTilt_of_counterpart H (P.phi k) _ (correspondModUniformizer_extraCoord H P k)).symm
  | algebraMap r =>
    intro h
    have e : (⟨algebraMap Λ TD.Kh r, h⟩ : D.R) =
        ⟨TD.ι ((algebraMap Λ zc.A r : zc.A) : KV), by rw [Subalgebra.coe_algebraMap, AlgHom.commutes]; exact h⟩ :=
      Subtype.ext (by simp)
    rw [e]
    exact ringToTiltQuotient_embedding_mem_adjoin H P _ _
  | add x y hx hy ihx ihy =>
    intro h
    have e : (⟨x + y, h⟩ : D.R) = ⟨x, hle x hx⟩ + ⟨y, hle y hy⟩ := rfl
    rw [e, RingHom.map_add]
    exact add_mem (ihx _) (ihy _)
  | mul x y hx hy ihx ihy =>
    intro h
    have e : (⟨x * y, h⟩ : D.R) = ⟨x, hle x hx⟩ * ⟨y, hle y hy⟩ := rfl
    rw [e, map_mul]
    exact mul_mem (ihx _) (ihy _)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.LocalizedDoubleChart

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousOutside  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.LocalizedDoubleChart

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.existsChartResidueMap (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] : ExistsChartResidueMap Vp Λ kb := by
  intro red mt t KV _ _ j FV TD ek _ zc kap D P g hb hD _hzc hg hRg hb0 hRb hκ
  have H : IsLocalizedDoubleChart TD D g hb := ⟨hD, hg, hRg, hb0, hRb, hκ⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h24, hΛ, -⟩ := TD.clauses
  refine ⟨torsorAlgebraToQuotient H P, fiberCoordCounterpart H P, ?_, ?_, ?_, ?_, correspondModUniformizer_extraCoord H P, ?_⟩
  · intro c
    obtain ⟨a, rfl⟩ := ek.surj c
    have e1 : residueFieldToQuotient p ek kap (red a) = reductionModPMonomial zc (algebraMap Λ zc.A a) := RingHom.liftOfSurjective_comp_apply _ _ _ _
    have e2 : chartSubalgebraToRing P (algebraMap Λ zc.A a) = ⟨(algebraMap Λ TD.AA a : TD.AA), le_of_eq_away H.affineRing_eq_away (algebraMap Λ TD.AA a).2⟩ :=
      Subtype.ext (by rw [coe_chartToAffineRing]; simp)
    rw [residueFieldToTorsorAlgebraOfChart, residueFieldToTorsorAlgebra, RingHom.comp_apply, torsorAlgebraToQuotient_algebraMap, RingHom.comp_apply, polynomialToQuotient_C, e1, quotientPMonomialToQuotient_reductionModPMonomial, e2, reductionToTilt_chartAlgebra]
    erw [hΛ a]
    rw [tiltQuotientMap_mk, AlgHom.commutes]
    rfl
  · intro s xb h
    rw [torsorAlgebraToQuotient_ofChartAlgebra]
    exact reductionToTilt_of_counterpart H _ _ h
  · intro i hi xb h
    rw [torsorAlgebraToQuotient_torsorVar]
    show ringToTiltQuotient H (P.lam (P.μ.symm (P.μ ⟨i, hi⟩)).1) = _
    rw [Equiv.symm_apply_apply]
    exact reductionToTilt_of_counterpart H _ _ h
  · intro i hi xb hxb
    rw [torsorAlgebraToQuotient_torsorVar]
    show ringToTiltQuotient H (coordInRing P ((Fintype.equivFin {i : Fin TD.r // i ∉ P.I}).symm
      (Fintype.equivFin {i : Fin TD.r // i ∉ P.I} ⟨i, hi⟩))) = _
    rw [Equiv.symm_apply_apply]
    exact reductionToTilt_of_counterpart H _ _ ⟨0, TD.XA i, TD.XbA i, by simp [(unmatchedCoord_spec P ⟨i, hi⟩).1],
      by simp [hxb], h24 i⟩
  · intro f
    obtain ⟨y, hy⟩ := exists_reductionToTilt_eq_mk H f
    obtain ⟨k, hk⟩ := exists_pow_mul_mem_of_mem_adjoinInverse P.h₀B P.h₀ne (show (y : TD.Kh) ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse P.B₀ P.h₀ by
      unfold Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.adjoinInverse; rw [← P.hR]; exact y.2)
    have hw₀ : P.h₀ ^ k ∈ P.B₀ := pow_mem P.h₀B k
    set w₀ : D.R := ⟨P.h₀ ^ k, mem_affineRing_of_mem_base P _ hw₀⟩ with hw₀def
    set b₀ : D.R := ⟨P.h₀ ^ k * y, mem_affineRing_of_mem_base P _ hk⟩ with hb₀def
    obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (ringToTiltQuotient H w₀)
    obtain ⟨u, hu⟩ := Ideal.Quotient.mk_surjective (ringToTiltQuotient H b₀)
    have hinv : (P.h₀ : TD.Kh)⁻¹ ^ k ∈ D.R := by
      rw [P.hR]
      exact pow_mem (show P.h₀⁻¹ ∈ Algebra.adjoin Λ ((P.B₀ : Set TD.Kh) ∪ {P.h₀⁻¹}) from
        Algebra.subset_adjoin (Or.inr rfl)) k
    have hunit : IsUnit w₀ := isUnit_iff_exists_inv.2 ⟨⟨_, hinv⟩, Subtype.ext (by
      show P.h₀ ^ k * P.h₀⁻¹ ^ k = 1
      rw [← mul_pow, mul_inv_cancel₀ P.h₀ne, one_pow])⟩
    refine ⟨u, w, ?_, ?_, ?_, ?_⟩
    · rw [hw]; exact hunit.map _
    · rw [map_mul, hw, hu, ← hy, ← map_mul]
      congr 1
      exact Subtype.ext (by simp [w₀, b₀, mul_comm])
    · rw [hu]; exact ringToTiltQuotient_mem_adjoin_of_mem_baseAlgebra H P _ hk
    · rw [hw]; exact ringToTiltQuotient_mem_adjoin_of_mem_baseAlgebra H P _ hw₀

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.existsChartResidueMapOfResidueChar (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [Field kb] : ExistsChartResidueMapOfResidueChar Vp Λ kb := by
  intro red mt t KV _ _ j FV TD ek _hp hsc
  exact existsChartResidueMap Vp Λ kb red t FV TD ek hsc

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
