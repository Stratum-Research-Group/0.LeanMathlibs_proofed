import Desingularization.SemistableReduction.TaylorPolydiscs.TangentFiberInverseSubstitution
import Desingularization.SemistableReduction.OrthonormalFrames.DeckTransformations
import Desingularization.CompleteValuedFields.BoundedCoeffs
open scoped NNReal
open MvPowerSeries Desingularization.SemistableReduction.UniversalPolydiscs.UniversalPolydiscFibers

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.AlgebraicIndependenceOfJacobian

section
variable {m : ℕ} {P : Type u} [NormedField P]

lemma jacobianAtOrigin_eq_constantCoeff_jacobian (f : Fin m → MvPowerSeries (Fin m) P) :
    Desingularization.SemistableReduction.UniversalPolydiscs.jacobianAtOrigin f = constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian f) := by
  unfold Desingularization.SemistableReduction.UniversalPolydiscs.jacobianAtOrigin Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian
  rw [RingHom.map_det]
  congr 1
  ext a b
  simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
  rw [← coeff_zero_eq_constantCoeff_apply]
  show _ = (((0 : Fin m →₀ ℕ) b + 1 : ℕ) : P) * coeff (0 + Finsupp.single b 1) (f a)
  simp

lemma jacobianAtOrigin_map {Q : Type u} [NormedField Q] (g : P →+* Q) (f : Fin m → MvPowerSeries (Fin m) P) :
    Desingularization.SemistableReduction.UniversalPolydiscs.jacobianAtOrigin (fun a => map g (f a)) = g (Desingularization.SemistableReduction.UniversalPolydiscs.jacobianAtOrigin f) := by
  unfold Desingularization.SemistableReduction.UniversalPolydiscs.jacobianAtOrigin
  rw [RingHom.map_det]
  congr 1
end

section
variable {σ τ : Type} [Finite σ] {K : Type u} [NormedField K] [IsUltrametricDist K]
open Desingularization.SemistableReduction.AlgClosedValuedFields (CoeffsNormLeOne)

lemma norm_coeff_subst_le_of_forall_norm_coeff_le {a : σ → MvPowerSeries τ K} (ha1 : ∀ i, IsOrderAtLeast 1 (a i)) (ha : ∀ i, CoeffsNormLeOne (a i))
    {f : MvPowerSeries σ K} {c : ℝ} (hc : 0 ≤ c) (hf : ∀ I, ‖coeff I f‖ ≤ c) :
    ∀ J, ‖coeff J (subst a f)‖ ≤ c := by
  intro J
  have has := hasSubst_of_isOrderAtLeast_one ha1
  rw [coeff_subst has, finsum_eq_sum _ (coeff_subst_finite has f J)]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hc fun I _ => ?_
  rw [smul_eq_mul, norm_mul, finsupp_prod_pow_eq_multiset_prod]
  calc ‖coeff I f‖ * ‖coeff J (Multiset.map a (Finsupp.toMultiset I)).prod‖ ≤ c * 1 :=
        mul_le_mul (hf I) (coeffsNormLeOne_multiset_prod a ha _ J) (norm_nonneg _) hc
    _ = c := mul_one c

lemma supNorm_subst_le {a : σ → MvPowerSeries τ K} (ha1 : ∀ i, IsOrderAtLeast 1 (a i)) (ha : ∀ i, CoeffsNormLeOne (a i))
    {f : MvPowerSeries σ K} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.supNorm (subst a f) ≤ Desingularization.NonarchimedeanAnalysis.supNorm f :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f)
    (norm_coeff_subst_le_of_forall_norm_coeff_le ha1 ha (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf))
end

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {K : Type u} [Field K]

noncomputable def linearPartMatrix (E : σ → MvPowerSeries σ K) : Matrix σ σ K :=
  Matrix.of fun a b => coeff (Finsupp.single b 1) (E a)

lemma exists_subst_inverse_of_det_ne_zero {E : σ → MvPowerSeries σ K} (hE0 : ∀ i, constantCoeff (E i) = 0)
    (hdet : (linearPartMatrix E).det ≠ 0) :
    ∃ G : σ → MvPowerSeries σ K, (∀ i, IsOrderAtLeast 1 (G i)) ∧ (∀ i, subst G (E i) = X i) ∧
      (∀ i, subst E (G i) = X i) ∧
      ∀ f : MvPowerSeries σ K, subst G (subst E f) = f := by
  have hAB : linearPartMatrix E * (linearPartMatrix E)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)
  have hE1 : ∀ m l, coeff (Finsupp.single l 1) (E m) = linearPartMatrix E m l := fun _ _ => rfl
  obtain ⟨hG1, -, hGr⟩ := formalInverse_spec hE0 hE1 hAB
  refine ⟨formalInverse E (linearPartMatrix E) (linearPartMatrix E)⁻¹, hG1, hGr, subst_formalInverse_eq_X hE0 hE1 hAB, fun f => ?_⟩
  have hE' : ∀ i, IsOrderAtLeast 1 (E i) := fun i => isOrderAtLeast_one_iff.2 (hE0 i)
  rw [subst_comp_subst_apply (hasSubst_of_isOrderAtLeast_one hE') (hasSubst_of_isOrderAtLeast_one hG1)]
  rw [show (fun s => subst (formalInverse E (linearPartMatrix E) (linearPartMatrix E)⁻¹) (E s)) = X from funext hGr, subst_self]
  rfl
end

section
variable {k L P Q : Type u} [Field k] [CommRing L] [Algebra k L] [CommRing P] [Algebra k P]
  [CommRing Q] [Algebra k Q] {σ : Type}

noncomputable def mapCoeffs (i : P →ₐ[k] Q) (Ψ : L →ₐ[k] MvPowerSeries σ P) : L →ₐ[k] MvPowerSeries σ Q :=
  { (MvPowerSeries.map (i : P →+* Q)).comp (Ψ : L →+* MvPowerSeries σ P) with
    commutes' := fun c => by
      simp [MvPowerSeries.algebraMap_apply] }

@[simp] lemma mapCoeffs_apply (i : P →ₐ[k] Q) (Ψ : L →ₐ[k] MvPowerSeries σ P) (h : L) :
    mapCoeffs i Ψ h = map (i : P →+* Q) (Ψ h) := rfl

noncomputable def substSystem {τ : Type} {a : σ → MvPowerSeries τ Q} (ha : HasSubst a)
    (Ψ : L →ₐ[k] MvPowerSeries σ Q) : L →ₐ[k] MvPowerSeries τ Q :=
  ((substAlgHom ha).restrictScalars k).comp Ψ

@[simp] lemma substSystem_apply {τ : Type} {a : σ → MvPowerSeries τ Q} (ha : HasSubst a)
    (Ψ : L →ₐ[k] MvPowerSeries σ Q) (h : L) : substSystem ha Ψ h = subst a (Ψ h) := by
  simp [substSystem]
end

section
variable {σ : Type} {P Q : Type u} [CommRing P] [CommRing Q]
lemma map_smul (g : P →+* Q) (c : P) (f : MvPowerSeries σ P) : map g (c • f) = g c • map g f := by
  ext I; simp [coeff_map]
end

end Desingularization.SemistableReduction.UniversalPolydiscs.AlgebraicIndependenceOfJacobian
