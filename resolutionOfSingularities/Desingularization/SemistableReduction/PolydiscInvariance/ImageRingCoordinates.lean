import Desingularization.SemistableReduction.PolydiscInvariance.ImageRing
open scoped NNReal
namespace Desingularization.SemistableReduction.CubeTranslations.ImageChart
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions MvPolynomial
universe u

variable {k K Ω : Type u} [Field k] [Field K] [Algebra k K] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {η : Desingularization.LogRegularModels.SeminormPoint k K} {P : K →ₐ[k] Ω} (C : LogCoordinateSystem η)

theorem monomialCoord_mem_imageRing (hP : IsIsometricEmbedding η P) (i : Fin C.r) : P (C.x i) ∈ imageRing P C ∧ normValuation Ω (P (C.x i)) < 1 := by
  obtain ⟨h1, h2⟩ := (mem_nonUnits_iff C).1 (monomialCoord_mem_nonUnits C i)
  exact ⟨map_mem_imageRing C h1, (normValuation_map_lt_one_iff hP _).2 h2⟩

theorem regularCoord_mem_imageRing (hP : IsIsometricEmbedding η P) (j : Fin C.c) : P (C.y j) ∈ imageRing P C ∧ normValuation Ω (P (C.y j)) < 1 := by
  obtain ⟨h1, h2⟩ := (mem_nonUnits_iff C).1 (regularCoord_mem_nonUnits C j)
  exact ⟨map_mem_imageRing C h1, (normValuation_map_lt_one_iff hP _).2 h2⟩

theorem exists_eq_sum_mul_coords_of_lt_one (hP : IsIsometricEmbedding η P) : ∀ f ∈ imageRing P C, normValuation Ω f < 1 → ∃ (a : Fin C.r → Ω) (b : Fin C.c → Ω),
    (∀ i, a i ∈ imageRing P C) ∧ (∀ j, b j ∈ imageRing P C) ∧ f = ∑ i, a i * P (C.x i) + ∑ j, b j * P (C.y j) := by
  intro f hf hlt
  obtain ⟨g, hg, rfl⟩ := (mem_imageRing C).1 hf
  have hg' : g ∈ Desingularization.LogRegularModels.nonUnits C.R := (mem_nonUnits_iff C).2 ⟨hg, (normValuation_map_lt_one_iff hP g).1 hlt⟩
  rw [C.maxl] at hg'
  change g ∈ Submodule.span C.R (Set.range C.x ∪ Set.range C.y) at hg'
  rw [Submodule.span_union, Submodule.mem_sup] at hg'
  obtain ⟨u, hu, u', hu', rfl⟩ := hg'
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hu
  obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hu'
  refine ⟨fun i => P (a i), fun j => P (b j), fun i => map_mem_imageRing C (a i).2, fun j => map_mem_imageRing C (b j).2, ?_⟩
  simp [Subalgebra.smul_def, map_add, map_sum, map_mul]

theorem multiplicativelyIndependentValues_monomialCoord (hP : IsIsometricEmbedding η P) (hC : C.IsChart) : Desingularization.MultiplicativelyIndependentValues (normValuation Ω) (fun i => P (C.x i)) := by
  refine ⟨fun i h => C.x_ne i ((P : K →+* Ω).injective (by rw [map_zero]; exact h)), fun a ha => hC.1 a ?_⟩
  have := congrArg (fun t : ℝ≥0 => (t : ℝ)) ha
  simpa [NNReal.coe_prod, NNReal.coe_zpow, PullbackChart.normValuation_apply, hP.2] using this

theorem map_aeval {ι : Type} (t : ι → K) (p : MvPolynomial ι k) :
    aeval (fun i => P (t i)) p = P (aeval t p) := (MvPolynomial.comp_aeval_apply _ _ _).symm

theorem algebraicIndependentResidues_residueCoord (hP : IsIsometricEmbedding η P) : Desingularization.AlgebraicIndependentResidues k (normValuation Ω) (fun l => P (C.W l)) := by
  intro p hp
  rw [map_aeval, normValuation_map_eq_one_iff hP]
  have hu := C.res.1 p hp
  exact (isUnitIn_iff_toFun_eq_one C hu.1).1 hu

theorem map_aeval_option_residueCoord (f : K) (q : MvPolynomial (Option (Fin C.d)) k) :
    aeval (fun o => Option.elim o (P f) (fun l => P (C.W l))) q = P (aeval (fun o => Option.elim o f C.W) q) := by
  rw [← map_aeval]; congr 2; funext o; cases o <;> rfl

theorem exists_residue_separable_polynomial (hP : IsIsometricEmbedding η P) : ∀ f ∈ imageRing P C, ∃ G : Polynomial (MvPolynomial (Fin C.d) k),
    normValuation Ω ((G.map (aeval (fun l => P (C.W l))).toRingHom).eval f) < 1 ∧
    normValuation Ω ((Polynomial.derivative (G.map (aeval (fun l => P (C.W l))).toRingHom)).eval f) = 1 := by
  intro f hf
  obtain ⟨g, hg, rfl⟩ := (mem_imageRing C).1 hf
  obtain ⟨q, h1, h2⟩ := C.sep g hg
  refine ⟨optionEquivLeft k (Fin C.d) q, ?_, ?_⟩
  · rw [← PullbackChart.aeval_optionElim_eq_eval, map_aeval_option_residueCoord, normValuation_map_lt_one_iff hP]
    exact ((mem_nonUnits_iff C).1 h1).2
  · rw [← PullbackChart.aeval_optionElim_pderiv_none, map_aeval_option_residueCoord, normValuation_map_eq_one_iff hP]
    exact (isUnitIn_iff_toFun_eq_one C h2.1).1 h2
end Desingularization.SemistableReduction.CubeTranslations.ImageChart
