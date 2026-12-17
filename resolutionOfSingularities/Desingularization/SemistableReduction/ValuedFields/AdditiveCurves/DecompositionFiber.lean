import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.Presentation
open scoped TensorProduct
open Polynomial

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.FiniteDecomposition

open Desingularization.SemistableReduction.RegularModels.AdditiveCurves.TowerConnectedness

section
variable {R : Type u} [CommRing R] {x : R → ℝ} (hx : IsMultiplicativeSeminorm x)

theorem exists_hom_map {S : Type u} [NormedField S] (φ : R →+* S) (hφ : ∀ r, ‖φ r‖ = x r) :
    ∃ θ : FractionRing (R ⧸ kernelIdeal x hx) →+* S, (∀ r, θ (pointInclusion hx r) = φ r) ∧ ∀ q, ‖θ q‖ = valuationFunction hx q := by
  let φb : R ⧸ kernelIdeal x hx →+* S :=
    Ideal.Quotient.lift _ φ (fun a ha => by rw [← norm_eq_zero, hφ]; exact ha)
  have hinj : Function.Injective φb := by
    rw [injective_iff_map_eq_zero]
    intro d hd
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective d
    rw [Ideal.Quotient.lift_mk] at hd
    rw [Ideal.Quotient.eq_zero_iff_mem, mem_kernelIdeal, ← hφ, hd, norm_zero]
  let θ : FractionRing (R ⧸ kernelIdeal x hx) →+* S := IsFractionRing.lift hinj
  have hθι : ∀ t, θ (pointInclusion hx t) = φ t := by
    intro t
    simp only [θ, pointInclusion, RingHom.comp_apply, IsFractionRing.lift_algebraMap, φb, Ideal.Quotient.lift_mk]
  refine ⟨θ, hθι, fun q => ?_⟩
  letI := instNormedFieldFractionRingQuotientKernelIdeal hx
  obtain ⟨a, b, -, rfl⟩ := inclusion_surjective hx q
  rw [← norm_apply_hom, map_div₀, hθι, hθι, norm_div, norm_div, hφ, hφ, norm_inclusion, norm_inclusion]

end

section
variable {C B K N' : Type u} [NormedField C] [NormedField B] [NormedField K] [NormedField N']
  [IsUltrametricDist B] [IsUltrametricDist K] [IsUltrametricDist N'] [NormedAlgebra C B]
  [NormedAlgebra C K] [NormedAlgebra B K] [IsScalarTower C B K] [NormedAlgebra C N']
  {pb : PowerBasis B K} {x : B ⊗[C] N' → ℝ} {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  {ψ : B ⊗[C] N' →+* Ω} {ρ : Fin pb.dim → Ω} {φ : Fin pb.dim → (K ⊗[C] N' →+* Ω)}

theorem decomposition_mem (hx : x ∈ specPair C B N') (hP : IsPresentation pb x ψ ρ φ) (j : Fin pb.dim) :
    (fun t => ‖φ j t‖) ∈ specPair C K N' := by
  refine mem_of_ringHom (φ j) fun a m => ?_
  have e : (a ⊗ₜ[C] m : K ⊗[C] N') = (a ⊗ₜ 1) * basisInclusion C N' ((1 : B) ⊗ₜ m) := by
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  rw [e, map_mul, norm_mul, hP.iso, hP.hι, hP.hψ, spectralNorm_tmul hx, norm_one, one_mul]

theorem decomposition_restrict (hP : IsPresentation pb x ψ ρ φ) (j : Fin pb.dim) :
    residueInvariant C B K N' (fun t => ‖φ j t‖) = x := by
  funext r
  exact (congrArg norm (hP.hι j r)).trans (hP.hψ r)

theorem decomposition_fiber (hx : x ∈ specPair C B N') (hP : IsPresentation pb x ψ ρ φ) {y : K ⊗[C] N' → ℝ}
    (hy : y ∈ specPair C K N') (hyx : residueInvariant C B K N' y = x) : ∃ j, y = fun t => ‖φ j t‖ := by
  have hx' := isPoint_of_mem hx
  have hy' := isPoint_of_mem hy
  letI := instNormedFieldFractionRingQuotientKernelIdeal hx'
  haveI := instIsUltrametricDistFractionRingQuotient hx'
  letI := instNormedFieldFractionRingQuotientKernelIdeal hy'
  haveI := instIsUltrametricDistFractionRingQuotient hy'
  obtain ⟨g₂, hg₂ι, hg₂⟩ := exists_hom_map hx' ψ hP.hψ
  obtain ⟨g₁, hg₁ι, hg₁⟩ := exists_hom_map hx' ((pointInclusion hy').comp (basisInclusion C N').toRingHom) (fun r => by
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, norm_inclusion]
    exact congrFun hyx r)
  obtain ⟨S, _, _, _, _, f₁, f₂, hf₁, hf₂, hc⟩ :=
    exists_amalgamation _ _ _ g₁ g₂ (fun q => ⟨(hg₁ q).trans (norm_apply_hom hx' q).symm,
      (hg₂ q).trans (norm_apply_hom hx' q).symm⟩)
  let Φ := f₁.comp (pointInclusion hy')
  have hΦι : ∀ r, Φ (basisInclusion C N' r) = f₂ (ψ r) := by
    intro r
    have := RingHom.congr_fun hc (pointInclusion hx' r)
    simp only [RingHom.comp_apply, hg₁ι, hg₂ι, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
    exact this
  have hroot : ((minpoly B pb.gen).map ((f₂.comp ψ).comp
      Algebra.TensorProduct.includeLeftRingHom)).eval (Φ (thetaMap C N' pb)) = 0 := by
    rw [eval_map]
    have e1 : (f₂.comp ψ).comp Algebra.TensorProduct.includeLeftRingHom =
        (Φ.comp Algebra.TensorProduct.includeLeftRingHom).comp (algebraMap B K) := by
      ext b
      simp only [RingHom.comp_apply, Algebra.TensorProduct.includeLeftRingHom_apply, ← hΦι]
      simp
    have e2 : Φ (thetaMap C N' pb) = (Φ.comp Algebra.TensorProduct.includeLeftRingHom) pb.gen := rfl
    rw [e1, e2, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, minpoly.aeval, map_zero]
  rw [show (f₂.comp ψ).comp Algebra.TensorProduct.includeLeftRingHom =
      f₂.comp (ψ.comp Algebra.TensorProduct.includeLeftRingHom) from rfl, ← Polynomial.map_map,
    hP.fac, Polynomial.map_prod, eval_prod, Finset.prod_eq_zero_iff] at hroot
  obtain ⟨j, -, hj⟩ := hroot
  simp only [Polynomial.map_sub, map_X, map_C, eval_sub, eval_X, eval_C, sub_eq_zero] at hj
  refine ⟨j, ?_⟩
  have hΦ : ∀ t, Φ t = f₂ (φ j t) := by
    intro t
    obtain ⟨a, rfl⟩ := coordinates_eq pb t
    simp only [map_sum, map_mul, map_pow, hΦι, hP.hι, hP.gen, hj]
  funext t
  rw [← norm_inclusion hy' t, ← hf₁, ← hf₂]
  exact congrArg norm (hΦ t)

end
end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.FiniteDecomposition
