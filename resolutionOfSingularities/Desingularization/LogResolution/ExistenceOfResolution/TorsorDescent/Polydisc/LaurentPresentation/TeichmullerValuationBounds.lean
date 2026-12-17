import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.BallPointOfLocalization
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.UntiltFieldNorm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.TeichmullerValuationBounds
open scoped BigOperators
open NNReal
section
universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {ξ : WittVector p O}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.v_constantCoeff_lt_one_of_mem_span (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) {z : WittVector p O} (hz : z ∈ Ideal.span {ξ}) :
    V.v (WittVector.constantCoeff z) < 1 := by
  obtain ⟨a, w, ha, -, rfl⟩ := hξ
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  simp only [map_mul, map_add, map_natCast, CharP.cast_eq_zero, zero_mul, add_zero,
    WittVector.teichmuller_coeff_zero]
  calc V.v (WittVector.constantCoeff y) * V.v a ≤ 1 * V.v a := by gcongr; exact V.le_one _
    _ < 1 := by rw [one_mul]; exact ha

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.constantCoeff_teichmuller (c : O) : WittVector.constantCoeff (WittVector.teichmuller p c) = c :=
  WittVector.teichmuller_coeff_zero p c

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.v_sub_one_sub_lt_one_of_teichmuller_mem_span (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) {c e : O}
    (h : (WittVector.teichmuller p c - 1) - WittVector.teichmuller p e ∈ Ideal.span {ξ}) :
    V.v (c - 1 - e) < 1 := by
  have hlt := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.v_constantCoeff_lt_one_of_mem_span hξ h
  have e' : WittVector.constantCoeff (p := p) (R := O)
      ((WittVector.teichmuller p c - 1) - WittVector.teichmuller p e) = c - 1 - e := by
    rw [RingHom.map_sub, RingHom.map_sub, RingHom.map_one, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.constantCoeff_teichmuller, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.constantCoeff_teichmuller]
  rwa [e'] at hlt

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.untiltFieldNorm_teichmuller (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V) (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) (c : O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V ξ (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V ξ) (Ideal.Quotient.mk _ (WittVector.teichmuller p c))) = V.v c := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.untiltFieldNorm_algebraMap_mk hC hξ, ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V) ξ hξ).1]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.algebraMap_mk_teichmuller_ne_zero (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V) (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V ξ) {c : O} (hc : V.v c ≠ 0) :
    algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V ξ) (Ideal.Quotient.mk _ (WittVector.teichmuller p c)) ≠ 0 := by
  intro h
  have hn := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.untiltFieldNorm_teichmuller hC hξ c
  rw [h, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.untiltFieldNorm_zero hC hξ] at hn
  exact hc hn.symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.v_eq_one_of_v_sub_one_lt_one {c : O} (hc : V.v (c - 1) < 1) : V.v c = 1 := by
  have h1 : V.v c ≤ 1 := V.le_one c
  refine le_antisymm h1 ?_
  by_contra hlt
  push_neg at hlt
  have h2 : V.v (1 : O) = 1 := V.v.map_one
  have h3 := V.v.map_sub c (c - 1)
  rw [sub_sub_cancel, h2] at h3
  exact absurd h3 (not_le.2 (max_lt hlt hc))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.sup_v_lt_one {l : ℕ} (ε : Fin l → O) (hε : ∀ i, V.v (ε i) < 1) :
    Finset.univ.sup (fun i => V.v (ε i)) < 1 :=
  (Finset.sup_lt_iff (by simp)).2 fun i _ => hε i
end

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.TeichmullerValuationBounds
