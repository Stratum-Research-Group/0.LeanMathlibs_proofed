import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.ChartLiftTeichmuller
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.LiftMonomialNorm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussQuotientTeichmuller
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldNorm
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.CorrespondingLift

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltField UntiltRing untiltNorm untiltFieldNorm UntiltFieldIsValued UntiltNormIsValuation)

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

noncomputable def teichmullerModIdeal (I : Ideal (WittVector p O)) (hp : (p : WittVector p O) ∈ I) :
    O →+* WittVector p O ⧸ I where
  toFun x := Ideal.Quotient.mk I (WittVector.teichmuller p x)
  map_one' := by simp
  map_mul' x y := by simp [map_mul]
  map_zero' := by simp
  map_add' x y := by
    rw [← map_add, Ideal.Quotient.eq]
    have h0 : WittVector.constantCoeff (WittVector.teichmuller p (x + y) -
        (WittVector.teichmuller p x + WittVector.teichmuller p y)) = 0 := by
      rw [map_sub, Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.constantCoeff_teichmuller, RingHom.map_add, Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.constantCoeff_teichmuller,
        Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.constantCoeff_teichmuller, sub_self]
    obtain ⟨z, hz⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PowerSeriesReductionMap.exists_eq_p_mul_of_constantCoeff_eq_zero _ h0
    rw [hz]
    exact I.mul_mem_right _ hp

theorem teichmullerModIdeal_apply (I : Ideal (WittVector p O)) (hp : (p : WittVector p O) ∈ I) (x : O) :
    teichmullerModIdeal I hp x = Ideal.Quotient.mk I (WittVector.teichmuller p x) := rfl

theorem span_pair_eq_of_span_singleton_eq {a ξ ξ' : WittVector p O} (h : Ideal.span {ξ} = Ideal.span {ξ'}) :
    Ideal.span ({a, ξ} : Set (WittVector p O)) = Ideal.span ({a, ξ'} : Set (WittVector p O)) := by
  rw [Set.insert_eq, Set.insert_eq, Ideal.span_union, Ideal.span_union, h]

theorem untiltNorm_congr_of_span_eq (V : PerfectCompleteValuation p O) {ξ ξ' : WittVector p O}
    (h : Ideal.span {ξ} = Ideal.span {ξ'}) (x : WittVector p O) :
    untiltNorm V ξ x = untiltNorm V ξ' x := by
  unfold untiltNorm
  simp_rw [span_pair_eq_of_span_singleton_eq (a := WittVector.teichmuller p _) h]

theorem exists_map_eq_add_mul_of_sub_mem_span {S : Type u} [CommRing S] (τ : S →+* O) {s s' m : S}
    (h : s - s' ∈ Ideal.span ({(p : S), m} : Set S)) : ∃ c, τ s = τ s' + τ m * c := by
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 h
  refine ⟨τ b, ?_⟩
  have := congrArg τ hab
  rw [map_add, map_mul, map_mul, map_natCast, CharP.cast_eq_zero, mul_zero, zero_add,
    map_sub] at this
  linear_combination -this

end

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

theorem mem_adjoinInverse_of_mem {AA : Subalgebra Λ K} {h x : K} (hx : x ∈ AA) : x ∈ adjoinInverse AA h :=
  Algebra.subset_adjoin (Or.inl hx)

theorem inv_mem_adjoinInverse (AA : Subalgebra Λ K) (h : K) : h⁻¹ ∈ adjoinInverse AA h :=
  Algebra.subset_adjoin (Or.inr rfl)

theorem exists_mul_pow_mem_of_mem_adjoinInverse {AA : Subalgebra Λ K} {h : K} (hA : h ∈ AA) (h0 : h ≠ 0) {x : K}
    (hx : x ∈ adjoinInverse AA h) : ∃ (n : ℕ), x * h ^ n ∈ AA := by
  unfold adjoinInverse at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · exact ⟨0, by simpa using hx⟩
    · rw [Set.mem_singleton_iff] at hx
      exact ⟨1, by rw [hx, pow_one, inv_mul_cancel₀ h0]; exact AA.one_mem⟩
  | algebraMap r => exact ⟨0, by simpa using AA.algebraMap_mem r⟩
  | add x y _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨m, hm⟩ := hy
    refine ⟨n + m, ?_⟩
    have e : (x + y) * h ^ (n + m) = (x * h ^ n) * h ^ m + (y * h ^ m) * h ^ n := by ring
    rw [e]
    exact AA.add_mem (AA.mul_mem hn (AA.pow_mem hA m)) (AA.mul_mem hm (AA.pow_mem hA n))
  | mul x y _ _ hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨m, hm⟩ := hy
    refine ⟨n + m, ?_⟩
    have e : (x * y) * h ^ (n + m) = (x * h ^ n) * (y * h ^ m) := by ring
    rw [e]
    exact AA.mul_mem hn hm

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.CorrespondingLift
