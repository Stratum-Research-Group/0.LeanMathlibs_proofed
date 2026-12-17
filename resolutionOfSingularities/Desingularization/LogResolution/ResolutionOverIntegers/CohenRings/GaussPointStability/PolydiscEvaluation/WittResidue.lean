import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.PolydiscPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.WittVectorResidue
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LaurentGaussNorm end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LaurentGaussNorm
open AddMonoidAlgebra
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.WittResidue
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LaurentGaussNorm
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin (unitMonomial LaurentPolynomialRing evalTorusPoint evalTorusPoint_single mem_span_X_of_coeff_eq_zero)
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.WittResidue.maximalIdeal (V : PerfectCompleteValuation p O) : Ideal O where
  carrier := {x | V.v x < 1}
  add_mem' {x y} hx hy := lt_of_le_of_lt (V.v.map_add x y) (max_lt hx hy)
  zero_mem' := by simp
  smul_mem' c x hx := by
    show V.v (c * x) < 1
    rw [V.v.map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (V.le_one c)) hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.WittResidue.isUnit_of_not_mem_maximalIdeal (V : PerfectCompleteValuation p O) {x : O} (hx : x ∉ maximalIdeal V) : IsUnit x := by
  have h1 : V.v x = 1 := le_antisymm (V.le_one x) (not_lt.mp hx)
  exact isUnit_of_dvd_one (V.dvd_of_le 1 x (by rw [h1, V.v.map_one]))

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.WittResidue.instIsMaximalMaximalIdeal (V : PerfectCompleteValuation p O) : (maximalIdeal V).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h => ?_, fun J x hle hx hxJ => ?_⟩
  · have : V.v 1 < 1 := h
    rw [V.v.map_one] at this
    exact lt_irrefl _ this
  · obtain ⟨u, rfl⟩ := isUnit_of_not_mem_maximalIdeal V hx
    have := J.mul_mem_left (↑u⁻¹ : O) hxJ
    rwa [Units.inv_mul] at this

abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.WittResidue.ResidueField (V : PerfectCompleteValuation p O) := O ⧸ maximalIdeal V

noncomputable instance _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.WittResidue.instFieldKap (V : PerfectCompleteValuation p O) : Field (ResidueField V) := Ideal.Quotient.field _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.WittResidue.isAlgClosed_residueField (V : PerfectCompleteValuation p O) (hac : MonicPolynomialsHaveRoots V) : IsAlgClosed (ResidueField V) := by
  refine IsAlgClosed.of_exists_root _ fun f hf hirr => ?_
  obtain ⟨g, hg, hdeg, hmon⟩ := Polynomial.lifts_and_degree_eq_and_monic
    ((Polynomial.lifts_iff_coeff_lifts f).mpr fun n => Ideal.Quotient.mk_surjective _) hf
  have hpos : 0 < g.natDegree := by
    rw [Polynomial.natDegree_eq_of_degree_eq hdeg]
    exact Polynomial.natDegree_pos_iff_degree_pos.mpr (Polynomial.degree_pos_of_irreducible hirr)
  obtain ⟨x, hx⟩ := hac g hmon hpos
  refine ⟨Ideal.Quotient.mk _ x, ?_⟩
  rw [← hg, Polynomial.eval_map, Polynomial.eval₂_hom, hx, map_zero]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.WittResidue.wittResidue (V : PerfectCompleteValuation p O) : WittVector p O →+* ResidueField V :=
  (Ideal.Quotient.mk (maximalIdeal V)).comp WittVector.constantCoeff

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.WittResidue.wittResidue_teichmuller (V : PerfectCompleteValuation p O) (c : O) :
    wittResidue V (WittVector.teichmuller p c) = Ideal.Quotient.mk _ c := by
  simp [wittResidue, WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.WittResidue.wittResidue_eq_zero_iff (V : PerfectCompleteValuation p O) (x : WittVector p O) : wittResidue V x = 0 ↔ V.v (x.coeff 0) < 1 := by
  simp only [wittResidue, RingHom.comp_apply, WittVector.constantCoeff_apply, Ideal.Quotient.eq_zero_iff_mem]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.WittResidue.wittResidue_eq_zero_of_isDistinguished (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) : wittResidue V ξ = 0 := by
  obtain ⟨a, w, ha, -, rfl⟩ := hξ
  rw [map_add, map_mul, map_natCast, wittResidue_teichmuller, Ideal.Quotient.eq_zero_iff_mem.mpr ha]
  have : ((p : ℕ) : ResidueField V) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (maximalIdeal V)), CharP.cast_eq_zero, map_zero]
  rw [this, zero_mul, add_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.WittResidue.untiltNorm_eq_one_iff (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (x : WittVector p O) :
    untiltNorm V ξ x = 1 ↔ wittResidue V x ≠ 0 := by
  have hN := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  constructor
  · intro h1 h0
    rw [wittResidue_eq_zero_iff] at h0
    have hm : x - WittVector.teichmuller p (x.coeff 0) ∈ Ideal.span {(p : WittVector p O)} := by
      rw [WittVector.mem_span_p_iff_coeff_zero_eq_zero, ← WittVector.constantCoeff_apply, map_sub,
        WittVector.constantCoeff_apply, WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero, sub_self]
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp hm
    have hx : x = WittVector.teichmuller p (x.coeff 0) + z * p := by rw [hz]; ring
    have hlt : untiltNorm V ξ x < 1 := by
      rw [hx]
      refine lt_of_le_of_lt (hN.2.2.1 _ _) (max_lt ?_ ?_)
      · rw [hN.1]; exact h0
      · rw [hN.2.1]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (hN.2.2.2.2.2.1 z)) hN.2.2.2.2.2.2.2.2.2.2
    rw [h1] at hlt
    exact lt_irrefl _ hlt
  · intro hne
    by_contra h1
    have hlt : untiltNorm V ξ x < 1 := lt_of_le_of_ne (hN.2.2.2.2.2.1 x) h1
    obtain ⟨c, hc⟩ := hN.2.2.2.2.2.2.2.2.1 x
    have hmem := (hN.2.2.2.1 x c).mp hc.le
    obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp hmem
    apply hne
    rw [← hab, map_add, map_mul, map_mul, wittResidue_teichmuller, wittResidue_eq_zero_of_isDistinguished V hξ,
      Ideal.Quotient.eq_zero_iff_mem.mpr (show V.v c < 1 by rw [← hc]; exact hlt)]
    ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.WittResidue.wittResidue_apply_eq_wittResidue_constantCoeff (V : PerfectCompleteValuation p O) {n : ℕ} {ε : Fin n → O}
    {ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O} (hψ : IsOpenUnitBallPoint V ε ψ)
    (g : MvPowerSeries (Fin n) (WittVector p O)) :
    wittResidue V (ψ g) = wittResidue V (MvPowerSeries.constantCoeff g) := by
  set g₀ := MvPowerSeries.constantCoeff g
  have hC : ψ (MvPowerSeries.C g₀) = g₀ := by
    have := ψ.commutes g₀
    rwa [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] at this
  have hmem : g - MvPowerSeries.C g₀ ∈ Ideal.span (MvPowerSeries.X '' ((Finset.univ : Finset (Fin n)) : Set (Fin n))) := by
    refine mem_span_X_of_coeff_eq_zero _ _ fun m hm => ?_
    have : m = 0 := by ext i; simpa using hm i (Finset.mem_univ i)
    subst this
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff, map_sub, MvPowerSeries.constantCoeff_C, sub_self]
  have hker : Ideal.span (MvPowerSeries.X '' ((Finset.univ : Finset (Fin n)) : Set (Fin n))) ≤
      RingHom.ker ((wittResidue V).comp ψ.toRingHom) := by
    rw [Ideal.span_le]
    rintro _ ⟨i, -, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hψ.2 i,
      wittResidue_teichmuller, Ideal.Quotient.eq_zero_iff_mem]
    exact hψ.1 i
  have h0 := hker hmem
  rw [RingHom.mem_ker, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, map_sub, hC,
    sub_eq_zero] at h0
  exact h0

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.WittResidue.residueLaurentPolynomial (V : PerfectCompleteValuation p O) {n l : ℕ} (F : LaurentPowerSeries p O n l) : LaurentPolynomialRing (ResidueField V) l :=
  F.sum fun J g => single J (wittResidue V (MvPowerSeries.constantCoeff g))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.WittResidue.residueUnits (V : PerfectCompleteValuation p O) {l : ℕ} (γ : Fin l → Oˣ) : Fin l → (ResidueField V)ˣ :=
  fun i => Units.map (Ideal.Quotient.mk (maximalIdeal V) : O →* ResidueField V) (γ i)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.WittResidue.wittResidue_evalLaurent (V : PerfectCompleteValuation p O) {n l : ℕ} (F : LaurentPowerSeries p O n l) (q : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.LaurentGaussNorm.PolydiscPoint p O n l)
    (hq : IsOpenUnitBallPoint V q.1 q.2.1) :
    wittResidue V (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.evalLaurent F q) = evalTorusPoint (residueUnits V q.2.2) (residueLaurentPolynomial V F) := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.evalLaurent residueLaurentPolynomial
  rw [Finsupp.sum, Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [map_mul, wittResidue_apply_eq_wittResidue_constantCoeff V hq, evalTorusPoint_single]
  congr 1
  rw [unitMonomial, Units.coe_prod, map_prod, Units.coe_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have key : ∀ u : (WittVector p O)ˣ, wittResidue V ↑u = ↑(Units.map (wittResidue V).toMonoidHom u) := fun u => rfl
  rw [key, map_zpow]
  congr 2

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.WittResidue
