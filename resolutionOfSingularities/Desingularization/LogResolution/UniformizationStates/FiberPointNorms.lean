import Desingularization.LogResolution.UniformizationStates.FiberPoints
open scoped TensorProduct
open Polynomial

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.FiberPoints

open Desingularization.LogResolution.AlgClosedValuedFields.TowerConnectedness

section
variable {R : Type u} [CommRing R] {x : R → ℝ} (hx : IsMultiplicativeUltrametricSeminorm x)

theorem exists_isometric_factorization_fractionRing {S : Type u} [NormedField S] (φ : R →+* S) (hφ : ∀ r, ‖φ r‖ = x r) :
    ∃ θ : FractionRing (R ⧸ kerIdeal x hx) →+* S, (∀ r, θ (toResidueField hx r) = φ r) ∧ ∀ q, ‖θ q‖ = fractionFieldValue hx q := by
  let φb : R ⧸ kerIdeal x hx →+* S :=
    Ideal.Quotient.lift _ φ (fun a ha => by rw [← norm_eq_zero, hφ]; exact ha)
  have hinj : Function.Injective φb := by
    rw [injective_iff_map_eq_zero]
    intro d hd
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective d
    rw [Ideal.Quotient.lift_mk] at hd
    rw [Ideal.Quotient.eq_zero_iff_mem, mem_kerIdeal, ← hφ, hd, norm_zero]
  let θ : FractionRing (R ⧸ kerIdeal x hx) →+* S := IsFractionRing.lift hinj
  have hθι : ∀ t, θ (toResidueField hx t) = φ t := by
    intro t
    simp only [θ, toResidueField, RingHom.comp_apply, IsFractionRing.lift_algebraMap, φb, Ideal.Quotient.lift_mk]
  refine ⟨θ, hθι, fun q => ?_⟩
  letI := instNormedFieldFractionField hx
  obtain ⟨a, b, -, rfl⟩ := exists_eq_toResidueField_div hx q
  rw [← norm_eq_fractionFieldValue, map_div₀, hθι, hθι, norm_div, norm_div, hφ, hφ, norm_toResidueField, norm_toResidueField]

end

section
variable {C B K N' : Type u} [NormedField C] [NormedField B] [NormedField K] [NormedField N']
  [IsUltrametricDist B] [IsUltrametricDist K] [IsUltrametricDist N'] [NormedAlgebra C B]
  [NormedAlgebra C K] [NormedAlgebra B K] [IsScalarTower C B K] [NormedAlgebra C N']
  {pb : PowerBasis B K} {x : B ⊗[C] N' → ℝ} {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  {ψ : B ⊗[C] N' →+* Ω} {ρ : Fin pb.dim → Ω} {φ : Fin pb.dim → (K ⊗[C] N' →+* Ω)}

theorem norm_mem_tensorSpectrum_of_isFiberPoints (hx : x ∈ tensorSpectrum C B N') (hP : IsFiberPoints pb x ψ ρ φ) (j : Fin pb.dim) :
    (fun t => ‖φ j t‖) ∈ tensorSpectrum C K N' := by
  refine mem_tensorSpectrum_of_ringHom (φ j) fun a m => ?_
  have e : (a ⊗ₜ[C] m : K ⊗[C] N') = (a ⊗ₜ 1) * tensorInclusion C N' ((1 : B) ⊗ₜ m) := by
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  rw [e, map_mul, norm_mul, hP.iso, hP.hι, hP.hψ, apply_tmul_of_mem_tensorSpectrum hx, norm_one, one_mul]

theorem restrictTensor_norm_of_isFiberPoints (hP : IsFiberPoints pb x ψ ρ φ) (j : Fin pb.dim) :
    restrictTensor C B K N' (fun t => ‖φ j t‖) = x := by
  funext r
  exact (congrArg norm (hP.hι j r)).trans (hP.hψ r)

theorem exists_eq_norm_of_isFiberPoints (hx : x ∈ tensorSpectrum C B N') (hP : IsFiberPoints pb x ψ ρ φ) {y : K ⊗[C] N' → ℝ}
    (hy : y ∈ tensorSpectrum C K N') (hyx : restrictTensor C B K N' y = x) : ∃ j, y = fun t => ‖φ j t‖ := by
  have hx' := isMultiplicativeUltrametricSeminorm_of_mem_tensorSpectrum hx
  have hy' := isMultiplicativeUltrametricSeminorm_of_mem_tensorSpectrum hy
  letI := instNormedFieldFractionField hx'
  haveI := instIsUltrametricDistFractionField hx'
  letI := instNormedFieldFractionField hy'
  haveI := instIsUltrametricDistFractionField hy'
  obtain ⟨g₂, hg₂ι, hg₂⟩ := exists_isometric_factorization_fractionRing hx' ψ hP.hψ
  obtain ⟨g₁, hg₁ι, hg₁⟩ := exists_isometric_factorization_fractionRing hx' ((toResidueField hy').comp (tensorInclusion C N').toRingHom) (fun r => by
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, norm_toResidueField]
    exact congrFun hyx r)
  obtain ⟨S, _, _, _, _, f₁, f₂, hf₁, hf₂, hc⟩ :=
    amalgamationProperty _ _ _ g₁ g₂ (fun q => ⟨(hg₁ q).trans (norm_eq_fractionFieldValue hx' q).symm,
      (hg₂ q).trans (norm_eq_fractionFieldValue hx' q).symm⟩)
  let Φ := f₁.comp (toResidueField hy')
  have hΦι : ∀ r, Φ (tensorInclusion C N' r) = f₂ (ψ r) := by
    intro r
    have := RingHom.congr_fun hc (toResidueField hx' r)
    simp only [RingHom.comp_apply, hg₁ι, hg₂ι, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
    exact this
  have hroot : ((minpoly B pb.gen).map ((f₂.comp ψ).comp
      Algebra.TensorProduct.includeLeftRingHom)).eval (Φ (generatorTensor C N' pb)) = 0 := by
    rw [eval_map]
    have e1 : (f₂.comp ψ).comp Algebra.TensorProduct.includeLeftRingHom =
        (Φ.comp Algebra.TensorProduct.includeLeftRingHom).comp (algebraMap B K) := by
      ext b
      simp only [RingHom.comp_apply, Algebra.TensorProduct.includeLeftRingHom_apply, ← hΦι]
      simp
    have e2 : Φ (generatorTensor C N' pb) = (Φ.comp Algebra.TensorProduct.includeLeftRingHom) pb.gen := rfl
    rw [e1, e2, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, minpoly.aeval, map_zero]
  rw [show (f₂.comp ψ).comp Algebra.TensorProduct.includeLeftRingHom =
      f₂.comp (ψ.comp Algebra.TensorProduct.includeLeftRingHom) from rfl, ← Polynomial.map_map,
    hP.fac, Polynomial.map_prod, eval_prod, Finset.prod_eq_zero_iff] at hroot
  obtain ⟨j, -, hj⟩ := hroot
  simp only [Polynomial.map_sub, map_X, map_C, eval_sub, eval_X, eval_C, sub_eq_zero] at hj
  refine ⟨j, ?_⟩
  have hΦ : ∀ t, Φ t = f₂ (φ j t) := by
    intro t
    obtain ⟨a, rfl⟩ := exists_eq_sum_mul_generatorTensor_pow pb t
    simp only [map_sum, map_mul, map_pow, hΦι, hP.hι, hP.gen, hj]
  funext t
  rw [← norm_toResidueField hy' t, ← hf₁, ← hf₂]
  exact congrArg norm (hΦ t)

end
end Desingularization.LogResolution.AlgClosedValuedFields.FiberPoints
