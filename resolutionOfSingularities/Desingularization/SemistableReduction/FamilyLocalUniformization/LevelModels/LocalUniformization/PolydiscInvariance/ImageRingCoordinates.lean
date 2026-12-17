import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.PolydiscInvariance.ImageRingOfChart
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.MonomialEmbeddedCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.PartialDerivativeOption
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped NNReal
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases MvPolynomial
universe u

variable {k K Ω : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {η : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.SeminormPoint vk K} {P : K →ₐ[k] Ω} (C : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.FramedSemistableRing η)

theorem boundaryCoord_mem_imageRing_and_lt_one (hP : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsIsometricEmbedding η P) (i : Fin C.r) : P (C.x i) ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.imageRing hP C ∧ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω (P (C.x i)) < 1 := by
  obtain ⟨h1, h2⟩ := (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.mem_nonunitsIn_iff C).1 (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.boundaryCoord_mem_nonunitsIn C i)
  exact ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.mem_imageRing_of_mem C hP h1, (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.normValuation_lt_one_iff hP _).2 h2⟩

theorem interiorCoord_mem_imageRing_and_lt_one (hP : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsIsometricEmbedding η P) (j : Fin C.c) : P (C.y j) ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.imageRing hP C ∧ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω (P (C.y j)) < 1 := by
  obtain ⟨h1, h2⟩ := (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.mem_nonunitsIn_iff C).1 (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.interiorCoord_mem_nonunitsIn C j)
  exact ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.mem_imageRing_of_mem C hP h1, (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.normValuation_lt_one_iff hP _).2 h2⟩

theorem complementaryCoord_mem_nonunitsIn : C.complementaryCoord ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn C.R := by
  rw [C.maxl]; exact Submodule.subset_span (Or.inl (Or.inl (Or.inl (Or.inr rfl))))

theorem frameCoord_mem_nonunitsIn (j : Fin C.s) : C.x' j ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn C.R := by
  rw [C.maxl]; exact Submodule.subset_span (Or.inr ⟨j, rfl⟩)

theorem complementaryCoord_mem_imageRing_and_lt_one (hP : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsIsometricEmbedding η P) : P C.complementaryCoord ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.imageRing hP C ∧ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω (P C.complementaryCoord) < 1 := by
  obtain ⟨h1, h2⟩ := (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.mem_nonunitsIn_iff C).1 (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.complementaryCoord_mem_nonunitsIn C)
  exact ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.mem_imageRing_of_mem C hP h1, (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.normValuation_lt_one_iff hP _).2 h2⟩

theorem frameCoord_mem_imageRing_and_lt_one (hP : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsIsometricEmbedding η P) (j : Fin C.s) : P (C.x' j) ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.imageRing hP C ∧ Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω (P (C.x' j)) < 1 := by
  obtain ⟨h1, h2⟩ := (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.mem_nonunitsIn_iff C).1 (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.frameCoord_mem_nonunitsIn C j)
  exact ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.mem_imageRing_of_mem C hP h1, (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.normValuation_lt_one_iff hP _).2 h2⟩

theorem normValuation_simplexConstant_lt_one (hP : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsIsometricEmbedding η P) : Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω (algebraMap k Ω C.ϖ) < 1 := by
  rw [← P.commutes, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.normValuation_lt_one_iff hP, hP.2.2]; exact_mod_cast C.ϖlt

theorem map_complementaryCoord_mul_prod_eq_simplexConstant : P C.complementaryCoord * ∏ i, P (C.x i) = algebraMap k Ω C.ϖ := by
  rw [← map_prod, ← map_mul, Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.FramedSemistableRing.complementaryCoord, div_mul_cancel₀ _ (Finset.prod_ne_zero_iff.2 fun i _ => C.x_ne i), P.commutes]

theorem exists_sum_coord_of_mem_nonunitsIn {g : K} (hg : g ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn C.R) : ∃ (ϖ : k) (a₀ a' : K) (a : Fin C.r → K) (b : Fin C.c → K) (b' : Fin C.s → K),
    vk ϖ < 1 ∧ a₀ ∈ C.R ∧ a' ∈ C.R ∧ (∀ i, a i ∈ C.R) ∧ (∀ j, b j ∈ C.R) ∧ (∀ j, b' j ∈ C.R) ∧
    g = algebraMap k K ϖ * a₀ + a' * C.complementaryCoord + ∑ i, a i * C.x i + ∑ j, b j * C.y j + ∑ j, b' j * C.x' j := by
  rw [C.maxl] at hg
  change g ∈ Submodule.span C.R _ at hg
  simp only [Submodule.span_union] at hg
  obtain ⟨u4, hu4, u5, hu5, rfl⟩ := Submodule.mem_sup.1 hg
  obtain ⟨u3, hu3, y4, hy4, rfl⟩ := Submodule.mem_sup.1 hu4
  obtain ⟨u2, hu2, y3, hy3, rfl⟩ := Submodule.mem_sup.1 hu3
  obtain ⟨u1, hu1, y2, hy2, rfl⟩ := Submodule.mem_sup.1 hu2
  obtain ⟨ϖ, hϖ, a₀, ha₀, rfl⟩ := (Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.BoundaryMonomials.mem_span_iff_eq_mul_of_valuation_lt_one C).1 hu1
  obtain ⟨a', rfl⟩ := Submodule.mem_span_singleton.1 hy2
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hy3
  obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hy4
  obtain ⟨b', rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hu5
  refine ⟨ϖ, a₀, a', fun i => a i, fun j => b j, fun j => b' j, hϖ, ha₀, a'.2, fun i => (a i).2, fun j => (b j).2,
    fun j => (b' j).2, ?_⟩
  simp only [Subalgebra.smul_def, smul_eq_mul, Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.FramedSemistableRing.complementaryCoord]

theorem exists_sum_coord_of_normValuation_lt_one (hP : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsIsometricEmbedding η P) : ∀ f ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.imageRing hP C, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω f < 1 → ∃ (ϖ : k) (a₀ a' : Ω) (a : Fin C.r → Ω)
    (b : Fin C.c → Ω) (b' : Fin C.s → Ω), Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω (algebraMap k Ω ϖ) < 1 ∧ a₀ ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.imageRing hP C ∧ a' ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.imageRing hP C ∧
    (∀ i, a i ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.imageRing hP C) ∧ (∀ j, b j ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.imageRing hP C) ∧ (∀ j, b' j ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.imageRing hP C) ∧
    f = algebraMap k Ω ϖ * a₀ + a' * P C.complementaryCoord + ∑ i, a i * P (C.x i) + ∑ j, b j * P (C.y j) + ∑ j, b' j * P (C.x' j) := by
  intro f hf hlt
  obtain ⟨g, hg, rfl⟩ := (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.mem_imageRing_iff C hP).1 hf
  have hg' : g ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn C.R := (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.mem_nonunitsIn_iff C).2 ⟨hg, (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.normValuation_lt_one_iff hP g).1 hlt⟩
  obtain ⟨ϖ, a₀, a', a, b, b', hϖ, ha₀, ha', ha, hb, hb', rfl⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.exists_sum_coord_of_mem_nonunitsIn C hg'
  refine ⟨ϖ, P a₀, P a', fun i => P (a i), fun j => P (b j), fun j => P (b' j), ?_, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.mem_imageRing_of_mem C hP ha₀, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.mem_imageRing_of_mem C hP ha',
    fun i => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.mem_imageRing_of_mem C hP (ha i), fun j => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.mem_imageRing_of_mem C hP (hb j), fun j => Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.mem_imageRing_of_mem C hP (hb' j), ?_⟩
  · rw [← P.commutes, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.normValuation_lt_one_iff hP, hP.2.2]; exact_mod_cast hϖ
  · simp only [map_add, map_mul, map_sum, P.commutes]

theorem valuesMulIndependent_boundaryCoord (hP : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsIsometricEmbedding η P) (hC : C.IsChart) : Desingularization.SemistableReduction.TerminalPresentations.ValuesMulIndependent k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (fun i => P (C.x i)) := by
  refine ⟨fun i h => C.x_ne i ((P : K →+* Ω).injective (by rw [map_zero]; exact h)), fun a γ hγ ha => hC.2.1 γ a hγ ?_⟩
  have := congrArg (fun t : ℝ≥0 => (t : ℝ)) ha
  simpa [NNReal.coe_prod, NNReal.coe_zpow, Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.normValuation_apply, hP.2.1, Valuation.comap_apply, Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsIsometricEmbedding.norm_algebraMap hP,
    Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsIsometricEmbedding.normValuation_algebraMap hP] using this

theorem aeval_comp_eq_apply_aeval {ι : Type} (t : ι → K) (p : MvPolynomial ι k) :
    aeval (fun i => P (t i)) p = P (aeval t p) := (MvPolynomial.comp_aeval_apply _ _ _).symm

theorem residuesAlgebraicIndependent_residueCoord (hP : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsIsometricEmbedding η P) : Desingularization.SemistableReduction.TerminalPresentations.ResiduesAlgebraicIndependent k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω) (fun l => P (C.W l)) := by
  intro p hp1 hp2
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.aeval_comp_eq_apply_aeval, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.normValuation_eq_one_iff hP]
  have hPr : Desingularization.SemistableReduction.TerminalPresentations.IsPrimitive vk p := ⟨fun m => by
      have h := hp1 m
      rwa [Valuation.comap_apply, Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsIsometricEmbedding.normValuation_algebraMap hP] at h,
    by
      obtain ⟨m, hm⟩ := hp2
      exact ⟨m, by rwa [Valuation.comap_apply, Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsIsometricEmbedding.normValuation_algebraMap hP] at hm⟩⟩
  have hu := C.res.1 p hPr
  exact (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.isUnitIn_ring_iff C hu.1).1 hu

theorem aeval_optionElim_residueCoord_eq_apply (f : K) (q : MvPolynomial (Option (Fin C.d)) k) :
    aeval (fun o => Option.elim o (P f) (fun l => P (C.W l))) q = P (aeval (fun o => Option.elim o f C.W) q) := by
  rw [← Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.aeval_comp_eq_apply_aeval]; congr 2; funext o; cases o <;> rfl

theorem exists_polynomial_residually_separable_at (hP : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.IsIsometricEmbedding η P) : ∀ f ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.imageRing hP C, ∃ G : Polynomial (MvPolynomial (Fin C.d) (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω))),
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω ((G.map (aeval (fun l => P (C.W l))).toRingHom).eval f) < 1 ∧
    Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω ((Polynomial.derivative (G.map (aeval (fun l => P (C.W l))).toRingHom)).eval f) = 1 := by
  intro f hf
  obtain ⟨g, hg, rfl⟩ := (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.mem_imageRing_iff C hP).1 hf
  obtain ⟨q, hq1, h1, h2⟩ := C.sep g hg
  have hlift : q ∈ Set.range (MvPolynomial.map (algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) k)) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨n, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hc
    exact ⟨⟨q.coeff n, Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ImageSubalgebra.mem_groundValuationRing_of_le_one hP (hq1 n)⟩, rfl⟩
  obtain ⟨q', rfl⟩ := hlift
  set X : Option (Fin C.d) → Ω := fun o => Option.elim o (P g) (fun l => P (C.W l)) with hX
  have hcomp : (algebraMap k Ω).comp (algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) k) = algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) Ω :=
    RingHom.ext fun _ => rfl
  have e1 : (aeval X (MvPolynomial.map (algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) k) q') : Ω) = aeval X q' := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, hcomp, ← MvPolynomial.aeval_def]
  have e2 : (aeval X (pderiv none (MvPolynomial.map (algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) k) q')) : Ω) = aeval X (pderiv none q') := by
    rw [MvPolynomial.pderiv_map, MvPolynomial.aeval_def, MvPolynomial.eval₂_map, hcomp, ← MvPolynomial.aeval_def]
  refine ⟨optionEquivLeft (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.normValuation Ω)) (Fin C.d) q', ?_, ?_⟩
  · rw [← Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.aeval_optionElim_eq_eval_optionEquivLeft, ← e1, hX, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.aeval_optionElim_residueCoord_eq_apply, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.normValuation_lt_one_iff hP]
    exact ((Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.mem_nonunitsIn_iff C).1 h1).2
  · rw [← Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.PullbackChart.aeval_optionElim_pderiv_none, ← e2, hX, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.aeval_optionElim_residueCoord_eq_apply, Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.normValuation_eq_one_iff hP]
    exact (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart.isUnitIn_ring_iff C h2.1).1 h2
end Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CoordinateShiftsOnBalls.ImageChart
