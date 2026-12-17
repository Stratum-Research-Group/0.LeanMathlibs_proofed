import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryChartPresentations
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltValueLeLiftsGivenEvalSeminorm.TiltSeminormLifting
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.SeminormWithTopPoint
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltValueLeLifts
section
open NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tilt_value_le_lifts_given_eval_seminorm (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (kb : Type u) [CommRing kb] : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltValueLeLiftsGivenEvalSeminorm V kb := by
  intro hF1 _hAC Kb _ _ _ n S' _ C' A' σ' R a b _hsurj hker hR hxs hNU hP w hw hC
  have top : ∀ x : Kb, x ∈ w.R := fun x => by rw [hw]; exact Algebra.mem_top
  have hp0 : ((p : ℕ) : Kb) = 0 := by
    have h0 : σ' (p : S') = 0 := by
      have : (p : S') ∈ RingHom.ker σ' := by rw [hker]; exact Ideal.subset_span rfl
      exact this
    rw [map_natCast] at h0
    have := congrArg (fun x : A' => (x : Kb)) h0
    simpa using this
  have : CharP Kb p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 hp0
  let _ := C'.τ.toAlgebra
  have : Algebra.EssFiniteType (MvPolynomial (Fin n) ℤ) S' := C'.eft
  have : Algebra.EssFiniteType ℤ S' := Algebra.EssFiniteType.comp ℤ (MvPolynomial (Fin n) ℤ) S'
  obtain ⟨q, -, rfl⟩ := hR
  have hAR : ∀ x ∈ A', x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A' q := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  let ν : S' →+* Kb := A'.val.toRingHom.comp σ'
  let μ : Kb → ℝ≥0 := fun x => ⟨w.v x, w.nonneg x⟩
  have hμ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsMulUltrametricSeminorm μ := by
    refine ⟨NNReal.eq (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltUniformizerSeminorm.toFun_zero w), NNReal.eq w.one, fun x y => NNReal.eq ?_, fun x y => ?_⟩
    · exact w.mul x (top x) y (top y)
    · have h := w.add x (top x) y (top y)
      change μ (x + y) ≤ max (μ x) (μ y)
      rw [← NNReal.coe_le_coe, NNReal.coe_max]; exact h
  have h1 : ∀ s, μ (ν s) ≤ 1 := fun s => by
    rw [← NNReal.coe_le_coe]
    exact (hC.2 _ (hAR _ (σ' s).2)).1
  obtain ⟨τ', hτ'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltValueLeLiftsGivenEvalSeminorm.exists_ringHom_realizing_seminorm V hF1 ν μ hμ h1
  have hx : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C' τ' = τ' (∏ l, C'.coord l ^ C'.α l) := by
    simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer, map_prod, map_pow]
  have hxν : (V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C' τ') : ℝ) = w.v ((σ' (∏ l, C'.coord l ^ C'.α l) : A') : Kb) := by
    rw [hx, hτ']; rfl
  have hne : ((σ' (∏ l, C'.coord l ^ C'.α l) : A') : Kb) ≠ 0 := by
    change ν _ ≠ 0
    rw [map_prod]
    refine Finset.prod_ne_zero_iff.2 fun l _ => ?_
    rw [map_pow]
    by_cases hl : l ∈ C'.xs
    · exact pow_ne_zero _ (hxs l hl)
    · rw [C'.α_zero l hl, pow_zero]; exact one_ne_zero
  have htilt : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V C' τ' := by
    refine ⟨fun h0 => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltUniformizerSeminorm.toFun_ne_zero_of_point_eq_top w hw hne ?_, ?_⟩
    · rw [← hxν, h0, map_zero]; rfl
    · rw [← NNReal.coe_lt_coe, hxν, NNReal.coe_one]
      exact (hC.2 _ hNU.1).2.2 hNU.2
  have := hP τ' htilt
  rw [hτ', hτ', ← NNReal.coe_le_coe] at this
  exact this

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltValueLeLifts
