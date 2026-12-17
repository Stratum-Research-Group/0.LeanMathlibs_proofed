import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentGaussNorm.PolydiscPointsAndLaurentSeries
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.ClosedPolydisc
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.ClosedPolydiscSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.TorusPointEvaluation
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.WittVectorResidue
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.WittVectorResidueSupplement
open AddMonoidAlgebra
section
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.wittVectorResidue (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) : WittVector p O →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.residueField V :=
  (Ideal.Quotient.mk (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.maximalIdeal V)).comp WittVector.constantCoeff

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.wittVectorResidue_teichmuller (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (c : O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.wittVectorResidue V (WittVector.teichmuller p c) = Ideal.Quotient.mk _ c := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.wittVectorResidue, WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.wittVectorResidue_eq_zero_iff (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (x : WittVector p O) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.wittVectorResidue V x = 0 ↔ V.v (x.coeff 0) < 1 := by
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.wittVectorResidue, RingHom.comp_apply, WittVector.constantCoeff_apply, Ideal.Quotient.eq_zero_iff_mem]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.wittVectorResidue_eq_zero_of_isDistinguished (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.wittVectorResidue V ξ = 0 := by
  obtain ⟨a, w, ha, -, rfl⟩ := hξ
  rw [map_add, map_mul, map_natCast, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.wittVectorResidue_teichmuller, Ideal.Quotient.eq_zero_iff_mem.mpr ha]
  have : ((p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.residueField V) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.maximalIdeal V)), CharP.cast_eq_zero, map_zero]
  rw [this, zero_mul, add_zero]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.untiltNorm_eq_one_iff (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (x : WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ x = 1 ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.wittVectorResidue V x ≠ 0 := by
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V ξ hξ
  constructor
  · intro h1 h0
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.wittVectorResidue_eq_zero_iff] at h0
    have hm : x - WittVector.teichmuller p (x.coeff 0) ∈ Ideal.span {(p : WittVector p O)} := by
      rw [WittVector.mem_span_p_iff_coeff_zero_eq_zero, ← WittVector.constantCoeff_apply, map_sub,
        WittVector.constantCoeff_apply, WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero, sub_self]
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp hm
    have hx : x = WittVector.teichmuller p (x.coeff 0) + z * p := by rw [hz]; ring
    have hlt : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ x < 1 := by
      rw [hx]
      refine lt_of_le_of_lt (hN.2.2.1 _ _) (max_lt ?_ ?_)
      · rw [hN.1]; exact h0
      · rw [hN.2.1]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (hN.2.2.2.2.2.1 z)) hN.2.2.2.2.2.2.2.2.2.2
    rw [h1] at hlt
    exact lt_irrefl _ hlt
  · intro hne
    by_contra h1
    have hlt : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V ξ x < 1 := lt_of_le_of_ne (hN.2.2.2.2.2.1 x) h1
    obtain ⟨c, hc⟩ := hN.2.2.2.2.2.2.2.2.1 x
    have hmem := (hN.2.2.2.1 x c).mp hc.le
    obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp hmem
    apply hne
    rw [← hab, map_add, map_mul, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.wittVectorResidue_teichmuller, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.wittVectorResidue_eq_zero_of_isDistinguished V hξ,
      Ideal.Quotient.eq_zero_iff_mem.mpr (show V.v c < 1 by rw [← hc]; exact hlt)]
    ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.wittVectorResidue_apply_eq_constantCoeff (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n : ℕ} {ε : Fin n → O}
    {ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O} (hψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V ε ψ)
    (g : MvPowerSeries (Fin n) (WittVector p O)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.wittVectorResidue V (ψ g) = _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.wittVectorResidue V (MvPowerSeries.constantCoeff g) := by
  set g₀ := MvPowerSeries.constantCoeff g
  have hC : ψ (MvPowerSeries.C g₀) = g₀ := by
    have := ψ.commutes g₀
    rwa [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] at this
  have hmem : g - MvPowerSeries.C g₀ ∈ Ideal.span (MvPowerSeries.X '' ((Finset.univ : Finset (Fin n)) : Set (Fin n))) := by
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.mem_span_X_of_coeff_eq_zero _ _ fun m hm => ?_
    have : m = 0 := by ext i; simpa using hm i (Finset.mem_univ i)
    subst this
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff, map_sub, MvPowerSeries.constantCoeff_C, sub_self]
  have hker : Ideal.span (MvPowerSeries.X '' ((Finset.univ : Finset (Fin n)) : Set (Fin n))) ≤
      RingHom.ker ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.wittVectorResidue V).comp ψ.toRingHom) := by
    rw [Ideal.span_le]
    rintro _ ⟨i, -, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hψ.2 i,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.wittVectorResidue_teichmuller, Ideal.Quotient.eq_zero_iff_mem]
    exact hψ.1 i
  have h0 := hker hmem
  rw [RingHom.mem_ker, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, map_sub, hC,
    sub_eq_zero] at h0
  exact h0

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.residueLaurentPolynomial (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n l : ℕ} (F : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentGaussNorm.LaurentPowerSeries p O n l) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.LaurentPolynomialRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.residueField V) l :=
  F.sum fun J g => single J (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.wittVectorResidue V (MvPowerSeries.constantCoeff g))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.residueUnits (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {l : ℕ} (γ : Fin l → Oˣ) : Fin l → (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.residueField V)ˣ :=
  fun i => Units.map (Ideal.Quotient.mk (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.maximalIdeal V) : O →* _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.residueField V) (γ i)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.wittVectorResidue_laurentValue (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {n l : ℕ} (F : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentGaussNorm.LaurentPowerSeries p O n l) (q : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.LaurentGaussNorm.PolydiscPoint p O n l)
    (hq : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V q.1 q.2.1) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.wittVectorResidue V (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentValue F q) = _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.evalTorusPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.residueUnits V q.2.2) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.residueLaurentPolynomial V F) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.laurentValue _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.residueLaurentPolynomial
  rw [Finsupp.sum, Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.wittVectorResidue_apply_eq_constantCoeff V hq, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.evalTorusPoint_single]
  congr 1
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.unitMonomial, Units.coe_prod, map_prod, Units.coe_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have key : ∀ u : (WittVector p O)ˣ, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.wittVectorResidue V ↑u = ↑(Units.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.UniformizerInverseAdjoin.wittVectorResidue V).toMonoidHom u) := fun u => rfl
  rw [key, map_zpow]
  congr 2

end

end Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.WittVectorResidueSupplement
