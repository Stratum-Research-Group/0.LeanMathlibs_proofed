import Desingularization.FunctorialResolution.PluckerQuotient.OrbitSeparatingFamily.RepresentationEvaluation
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.PluckerQuotient

open Matrix Desingularization.FunctorialResolution.GroupoidSmoothness
open scoped TensorProduct

noncomputable section

variable {k : Type u} [Field k]

abbrev substituteRepresentation {r L : ℕ} (ρ : Matrix (Fin L) (Fin L) (MvPolynomial (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.GeneralLinearVariables r) k)) {D : Type u} [CommRing D]
    [Algebra k D] (g₀ : GL (Fin r) D) (u v : Dˣ) : MvPolynomial (Fin L) k →ₐ[k] MvPolynomial (Fin L) D :=
  MvPolynomial.aeval (fun i => ∑ j, MvPolynomial.C ((_root_.Desingularization.FunctorialResolution.GroupoidQuotient.representationEval ρ g₀ u v) i j) * MvPolynomial.X j)

lemma mem_map_ker_of_tensor_map_eq_zero {L : ℕ} {B : Type u} [CommRing B] [Algebra k B]
    (φ : MvPolynomial (Fin L) k →ₐ[k] B) {D : Type u} [CommRing D] [Algebra k D] (p : MvPolynomial (Fin L) D)
    (hp : Algebra.TensorProduct.map (AlgHom.id k D) φ ((MvPolynomial.algebraTensorAlgEquiv k D).symm p) = 0) :
    p ∈ Ideal.map (MvPolynomial.map (algebraMap k D)) (RingHom.ker φ.toRingHom) := by
  classical
  have hx : (LinearMap.lTensor D φ.toLinearMap) ((MvPolynomial.algebraTensorAlgEquiv k D).symm p) = 0 := by
    rw [← hp]; rfl
  obtain ⟨y, hy⟩ := (Module.Flat.lTensor_exact D (LinearMap.exact_subtype_ker_map φ.toLinearMap)
    ((MvPolynomial.algebraTensorAlgEquiv k D).symm p)).1 hx
  have hp' : p = MvPolynomial.algebraTensorAlgEquiv k D
      (LinearMap.lTensor D (LinearMap.ker φ.toLinearMap).subtype y) := by
    rw [hy]; simp
  rw [hp']
  clear hy hp' hx hp
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul x q =>
    rw [LinearMap.lTensor_tmul, Submodule.subtype_apply, MvPolynomial.algebraTensorAlgEquiv_tmul,
      Algebra.smul_def]
    refine Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ ?_)
    exact RingHom.mem_ker.2 (LinearMap.mem_ker.1 q.2)
  | add y₁ y₂ h₁ h₂ => rw [map_add, map_add]; exact add_mem h₁ h₂

variable {R : Type u} [CommRing R] [IsDomain R] [Algebra k R] [Algebra.FiniteType k R] {r : ℕ}

namespace OrbitSeparatingFamily

variable {e' : Fin r → ℕ} {I : Ideal (FrameGroupoidRing k R r)} {f₀ : R} (d : OrbitSeparatingFamily k R r e' I f₀)

theorem baseIdeal_stable {f : R} (hff : d.pluckerUnitElement ∣ f) {D : Type u} [CommRing D] [Algebra k D] (g₀ : GL (Fin r) D)
    (u v : Dˣ) (a : MvPolynomial (Fin d.pluckerDim) k) (ha : a ∈ baseIdeal (k := k) f d.pluckerPolynomial d.pluckerDetExponent) :
    substituteRepresentation d.pluckerRepresentation g₀ u v a ∈ Ideal.map (MvPolynomial.map (algebraMap k D)) (baseIdeal (k := k) f d.pluckerPolynomial d.pluckerDetExponent) := by
  classical
  set c := coordinateMap (k := k) f d.pluckerPolynomial d.pluckerDetExponent with hc
  have hca : c a = 0 := RingHom.mem_ker.1 ha
  refine mem_map_ker_of_tensor_map_eq_zero c _ ?_
  let ψ : GroupoidQuotient.MatrixCoordinateLocalization R r f →ₐ[k]
      D ⊗[k] GroupoidQuotient.MatrixCoordinateLocalization R r f := Algebra.TensorProduct.includeRight
  let ι : D →ₐ[k] D ⊗[k] GroupoidQuotient.MatrixCoordinateLocalization R r f :=
    Algebra.TensorProduct.includeLeft
  let g₁ := GeneralLinearGroup.map ι.toRingHom g₀
  let u₁ := Units.map (ι.toRingHom : D →* D ⊗[k] GroupoidQuotient.MatrixCoordinateLocalization R r f) u
  let v₁ := Units.map (ι.toRingHom : D →* D ⊗[k] GroupoidQuotient.MatrixCoordinateLocalization R r f) v
  have hM : GroupoidQuotient.representationEval d.pluckerRepresentation g₁ u₁ v₁ =
      (GroupoidQuotient.representationEval d.pluckerRepresentation g₀ u v).map ι :=
    representationEval_map _ ι g₀ u v
  have hψ : ∀ j, ψ (c (MvPolynomial.X j)) = ↑(pointScale ψ) *
      GroupoidQuotient.invariantEval d.pluckerPolynomial d.pluckerDetExponent (pointBase ψ) (pointFrame ψ) j := by
    intro j
    have := congrArg (fun F => F (MvPolynomial.X j)) (comp_coordinateMap (k := k) (f := f)
      d.pluckerPolynomial d.pluckerDetExponent ψ)
    simpa [hc] using this
  have hrep := congrFun (OrbitSeparatingFamily.representationEval_mulVec_coordinateEval d hff (pointBase ψ)
    (pointFrame ψ) g₁ u₁ v₁ (pointScale ψ) (isUnit_pointBase_apply ψ))
  have key : ∀ b : MvPolynomial (Fin d.pluckerDim) k,
      Algebra.TensorProduct.map (AlgHom.id k D) c ((MvPolynomial.algebraTensorAlgEquiv k D).symm
        (substituteRepresentation d.pluckerRepresentation g₀ u v b)) =
      frameEval f (pointBase ψ) (weightTorus e' u₁ * pointFrame ψ * g₁⁻¹) (v₁ * pointScale ψ)
        (isUnit_pointBase_apply ψ) (c b) := by
    intro b
    let F₁ : MvPolynomial (Fin d.pluckerDim) k →ₐ[k] D ⊗[k] GroupoidQuotient.MatrixCoordinateLocalization R r f :=
      ((Algebra.TensorProduct.map (AlgHom.id k D) c).restrictScalars k).comp
        (((MvPolynomial.algebraTensorAlgEquiv k D (σ := Fin d.pluckerDim)).symm.toAlgHom.restrictScalars k).comp
          (substituteRepresentation d.pluckerRepresentation g₀ u v))
    let F₂ : MvPolynomial (Fin d.pluckerDim) k →ₐ[k] D ⊗[k] GroupoidQuotient.MatrixCoordinateLocalization R r f :=
      (frameEval f (pointBase ψ) (weightTorus e' u₁ * pointFrame ψ * g₁⁻¹) (v₁ * pointScale ψ)
        (isUnit_pointBase_apply ψ)).comp c
    have hF : F₁ = F₂ := by
      apply MvPolynomial.algHom_ext
      intro i
      have h2 : F₂ (MvPolynomial.X i) = _ := congrArg (fun F => F (MvPolynomial.X i))
        (frameEval_comp_coordinateMap (k := k) d.pluckerPolynomial d.pluckerDetExponent (pointBase ψ)
          (weightTorus e' u₁ * pointFrame ψ * g₁⁻¹) (v₁ * pointScale ψ) (isUnit_pointBase_apply ψ))
      rw [h2, MvPolynomial.aeval_X, ← hrep, hM]
      simp only [F₁, AlgHom.comp_apply, AlgHom.restrictScalars_apply, MvPolynomial.aeval_X, map_sum, map_mul,
        Matrix.mulVec, dotProduct, Matrix.map_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hψ j]
      simp [ψ, ι, MvPolynomial.algebraTensorAlgEquiv_symm_X, Algebra.TensorProduct.algebraMap_apply]
    exact congrArg (fun F => F b) hF
  rw [key a, hca, map_zero]

end OrbitSeparatingFamily

end

end Desingularization.FunctorialResolution.PluckerQuotient
