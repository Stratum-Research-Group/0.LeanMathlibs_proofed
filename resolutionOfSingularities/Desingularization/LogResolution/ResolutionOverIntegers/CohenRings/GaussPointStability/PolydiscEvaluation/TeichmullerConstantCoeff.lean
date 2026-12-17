import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.PolydiscEvaluation.BallPointCorrespondence
open scoped BigOperators
open NNReal
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.DistinguishedQuotient
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation
universe u

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {ξ : WittVector p O}

theorem v_constantCoeff_lt_one_of_mem_span (hξ : IsDistinguished V ξ) {z : WittVector p O} (hz : z ∈ Ideal.span {ξ}) :
    V.v (WittVector.constantCoeff z) < 1 := by
  obtain ⟨a, w, ha, -, rfl⟩ := hξ
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  simp only [map_mul, map_add, map_natCast, CharP.cast_eq_zero, zero_mul, add_zero,
    WittVector.teichmuller_coeff_zero]
  calc V.v (WittVector.constantCoeff y) * V.v a ≤ 1 * V.v a := by gcongr; exact V.le_one _
    _ < 1 := by rw [one_mul]; exact ha

theorem constantCoeff_teichmuller (c : O) : WittVector.constantCoeff (WittVector.teichmuller p c) = c :=
  WittVector.teichmuller_coeff_zero p c

theorem v_sub_one_sub_lt_one_of_teichmuller_mem_span (hξ : IsDistinguished V ξ) {c e : O}
    (h : (WittVector.teichmuller p c - 1) - WittVector.teichmuller p e ∈ Ideal.span {ξ}) :
    V.v (c - 1 - e) < 1 := by
  have hlt := v_constantCoeff_lt_one_of_mem_span hξ h
  have e' : WittVector.constantCoeff (p := p) (R := O)
      ((WittVector.teichmuller p c - 1) - WittVector.teichmuller p e) = c - 1 - e := by
    rw [RingHom.map_sub, RingHom.map_sub, RingHom.map_one, constantCoeff_teichmuller, constantCoeff_teichmuller]
  rwa [e'] at hlt

theorem untiltFieldNorm_teichmuller (hC : UntiltFieldIsValued V) (hξ : IsDistinguished V ξ) (c : O) :
    untiltFieldNorm V ξ (algebraMap (UntiltRing V ξ) (UntiltField V ξ) (Ideal.Quotient.mk _ (WittVector.teichmuller p c))) = V.v c := by
  rw [LaurentExpansion.untiltFieldNorm_algebraMap_mk hC hξ, ((ChartDistanceProperties.untiltNormIsValuation V) ξ hξ).1]

theorem algebraMap_mk_teichmuller_ne_zero (hC : UntiltFieldIsValued V) (hξ : IsDistinguished V ξ) {c : O} (hc : V.v c ≠ 0) :
    algebraMap (UntiltRing V ξ) (UntiltField V ξ) (Ideal.Quotient.mk _ (WittVector.teichmuller p c)) ≠ 0 := by
  intro h
  have hn := untiltFieldNorm_teichmuller hC hξ c
  rw [h, LaurentExpansion.untiltFieldNorm_zero hC hξ] at hn
  exact hc hn.symm

theorem v_eq_one_of_v_sub_one_lt_one {c : O} (hc : V.v (c - 1) < 1) : V.v c = 1 := by
  have h1 : V.v c ≤ 1 := V.le_one c
  refine le_antisymm h1 ?_
  by_contra hlt
  push_neg at hlt
  have h2 : V.v (1 : O) = 1 := V.v.map_one
  have h3 := V.v.map_sub c (c - 1)
  rw [sub_sub_cancel, h2] at h3
  exact absurd h3 (not_le.2 (max_lt hlt hc))

theorem sup_v_lt_one {l : ℕ} (ε : Fin l → O) (hε : ∀ i, V.v (ε i) < 1) :
    Finset.univ.sup (fun i => V.v (ε i)) < 1 :=
  (Finset.sup_lt_iff (by simp)).2 fun i _ => hε i
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.PolydiscEvaluation.DistinguishedQuotient
