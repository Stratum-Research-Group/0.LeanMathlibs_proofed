import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CharZeroCompleteIntersection.ResolutionCharZero
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.MvPowerSeriesSurjection
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CharZeroCompleteIntersection.ResidueFieldSection
open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.CohenStructureTheorem

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero

open Filter Topology MvPowerSeries.WithPiTopology in
theorem CoefficientFieldCharZero.exists_surjective_mvPowerSeries_X_mem_maximalIdeal {O A : Type*} [CommRing O] [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] [IsAdicComplete (maximalIdeal A) A] (φ : O →+* A)
    (hφ : Function.Surjective ((residue A).comp φ)) :
    ∃ (m : ℕ) (Φ : MvPowerSeries (Fin m) O →+* A), Function.Surjective Φ ∧
      ∀ i, Φ (MvPowerSeries.X i) ∈ maximalIdeal A := by
  obtain ⟨m, t, ht⟩ :=
    (Submodule.fg_iff_exists_fin_generating_family).1 (IsNoetherian.noetherian (maximalIdeal A))
  have ht' : Ideal.span (Set.range t) = maximalIdeal A := ht
  have htm : ∀ i, t i ∈ maximalIdeal A := fun i => ht' ▸ Ideal.subset_span ⟨i, rfl⟩
  let _iA : WithIdeal A := ⟨maximalIdeal A⟩
  let _uO : UniformSpace O := ⊥
  have : DiscreteTopology O := ⟨rfl⟩
  have hadic : IsAdic (maximalIdeal A) := rfl
  have hc := (IsAdic.isAdicComplete_iff hadic).1 inferInstance
  have : CompleteSpace A := hc.1
  have : T2Space A := hc.2
  have hφc : Continuous φ := continuous_of_discreteTopology
  have ha : MvPowerSeries.HasEval t :=
    ⟨fun i => WithIdeal.isTopologicallyNilpotent_of_mem (htm i), by simp⟩
  refine ⟨m, MvPowerSeries.eval₂Hom hφc ha, fun a => ⟨expansionSeries φ hφ t ht' a, ?_⟩, fun i => ?_⟩
  · have hT : Tendsto (fun N => ((∑ n ∈ Finset.range N, homogeneousPiece φ hφ t ht' a n : MvPolynomial (Fin m) O) :
        MvPowerSeries (Fin m) O)) atTop (𝓝 (expansionSeries φ hφ t ht' a)) := by
      rw [MvPowerSeries.WithPiTopology.tendsto_iff_coeff_tendsto]
      intro α
      apply tendsto_atTop_of_eventually_const (i₀ := α.degree + 1)
      intro N hN
      rw [MvPolynomial.coeff_coe, coeff_sum_homogeneousPiece φ hφ t ht' a α N (by omega)]
      rfl
    have h1 := ((MvPowerSeries.continuous_eval₂ hφc ha).tendsto _).comp hT
    have h0 : Tendsto (fun N => (remainder φ hφ t ht' a N).1) atTop (𝓝 0) := by
      rw [(Ideal.hasBasis_nhds_zero_adic (maximalIdeal A)).tendsto_right_iff]
      intro n _
      filter_upwards [eventually_ge_atTop n] with N hN
      exact Ideal.pow_le_pow_right hN (remainder φ hφ t ht' a N).2
    have h2 : Tendsto (fun N => a - (remainder φ hφ t ht' a N).1) atTop (𝓝 a) := by
      simpa using (tendsto_const_nhds (x := a)).sub h0
    have heq : (MvPowerSeries.eval₂ φ t ∘ fun N => ((∑ n ∈ Finset.range N, homogeneousPiece φ hφ t ht' a n :
        MvPolynomial (Fin m) O) : MvPowerSeries (Fin m) O)) = fun N => a - (remainder φ hφ t ht' a N).1 := by
      funext N
      simp only [Function.comp_apply, MvPowerSeries.eval₂_coe]
      rw [← sub_evalHom_sum_homogeneousPiece φ hφ t ht' a N, sub_sub_cancel]; rfl
    rw [heq] at h1
    rw [MvPowerSeries.coe_eval₂Hom]
    exact tendsto_nhds_unique h1 h2
  · rw [MvPowerSeries.coe_eval₂Hom, MvPowerSeries.eval₂_X]
    exact htm i

theorem cohenStructureTheoremCharZero : CohenStructureTheoremCharZero.{u} := by
  intro A _ _ _ hc h0
  obtain ⟨σ, hσ⟩ := CoefficientFieldCharZero.exists_residueField_section_of_charZero hc h0
  have := hc
  exact CoefficientFieldCharZero.exists_surjective_mvPowerSeries_X_mem_maximalIdeal σ (fun x => ⟨x, hσ x⟩)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero
