import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.SubstInverse
import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.ChartData
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SupNorm
open scoped NNReal
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.HullDynamics.FiberBaseChange

universe u
namespace Desingularization.SemistableReduction.RegularModels.HullDynamics.HullAlgebraicity

section
variable {m : ℕ} {P : Type u} [NormedField P]

lemma linearPart_eq_jacobian (f : Fin m → MvPowerSeries (Fin m) P) :
    Desingularization.SemistableReduction.RegularModels.HullDynamics.linearPart f = constantCoeff (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.jacobian f) := by
  unfold Desingularization.SemistableReduction.RegularModels.HullDynamics.linearPart Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.jacobian
  rw [RingHom.map_det]
  congr 1
  ext a b
  simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
  rw [← coeff_zero_eq_constantCoeff_apply]
  show _ = (((0 : Fin m →₀ ℕ) b + 1 : ℕ) : P) * coeff (0 + Finsupp.single b 1) (f a)
  simp

lemma linearPart_map {Q : Type u} [NormedField Q] (g : P →+* Q) (f : Fin m → MvPowerSeries (Fin m) P) :
    Desingularization.SemistableReduction.RegularModels.HullDynamics.linearPart (fun a => map g (f a)) = g (Desingularization.SemistableReduction.RegularModels.HullDynamics.linearPart f) := by
  unfold Desingularization.SemistableReduction.RegularModels.HullDynamics.linearPart
  rw [RingHom.map_det]
  congr 1
end

section
variable {σ τ : Type} [Finite σ] {K : Type u} [NormedField K] [IsUltrametricDist K]
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves (IntegralityCondition)

lemma isBounded_subst {a : σ → MvPowerSeries τ K} (ha1 : ∀ i, order 1 (a i)) (ha : ∀ i, IntegralityCondition (a i))
    {f : MvPowerSeries σ K} {c : ℝ} (hc : 0 ≤ c) (hf : ∀ I, ‖coeff I f‖ ≤ c) :
    ∀ J, ‖coeff J (subst a f)‖ ≤ c := by
  intro J
  have has := hasSubst_of_order_pos ha1
  rw [coeff_subst has, finsum_eq_sum _ (coeff_subst_finite has f J)]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hc fun I _ => ?_
  rw [smul_eq_mul, norm_mul, prod_eq_multiset_prod]
  calc ‖coeff I f‖ * ‖coeff J (Multiset.map a (Finsupp.toMultiset I)).prod‖ ≤ c * 1 :=
        mul_le_mul (hf I) (hasIntegralCoeffs_multiset_prod a ha _ J) (norm_nonneg _) hc
    _ = c := mul_one c

lemma supNorm_subst_le {a : σ → MvPowerSeries τ K} (ha1 : ∀ i, order 1 (a i)) (ha : ∀ i, IntegralityCondition (a i))
    {f : MvPowerSeries σ K} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsBounded f) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (subst a f) ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm f :=
  Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.supNorm_le (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.supNorm_nonneg f)
    (isBounded_subst ha1 ha (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.supNorm_nonneg f) (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.norm_coeff_le_supNorm hf))
end

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {K : Type u} [Field K]

noncomputable def linearMap (E : σ → MvPowerSeries σ K) : Matrix σ σ K :=
  Matrix.of fun a b => coeff (Finsupp.single b 1) (E a)

lemma exists_leftInverse {E : σ → MvPowerSeries σ K} (hE0 : ∀ i, constantCoeff (E i) = 0)
    (hdet : (linearMap E).det ≠ 0) :
    ∃ G : σ → MvPowerSeries σ K, (∀ i, order 1 (G i)) ∧ (∀ i, subst G (E i) = X i) ∧
      (∀ i, subst E (G i) = X i) ∧
      ∀ f : MvPowerSeries σ K, subst G (subst E f) = f := by
  have hAB : linearMap E * (linearMap E)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)
  have hE1 : ∀ m l, coeff (Finsupp.single l 1) (E m) = linearMap E m l := fun _ _ => rfl
  obtain ⟨hG1, -, hGr⟩ := subst_substInverse hE0 hE1 hAB
  refine ⟨inverse E (linearMap E) (linearMap E)⁻¹, hG1, hGr, substInverse_subst hE0 hE1 hAB, fun f => ?_⟩
  have hE' : ∀ i, order 1 (E i) := fun i => order_eq_one_iff.2 (hE0 i)
  rw [subst_comp_subst_apply (hasSubst_of_order_pos hE') (hasSubst_of_order_pos hG1)]
  rw [show (fun s => subst (inverse E (linearMap E) (linearMap E)⁻¹) (E s)) = X from funext hGr, subst_self]
  rfl
end

section
variable {k L P Q : Type u} [Field k] [CommRing L] [Algebra k L] [CommRing P] [Algebra k P]
  [CommRing Q] [Algebra k Q] {σ : Type}

noncomputable def mapAlgebra (i : P →ₐ[k] Q) (Ψ : L →ₐ[k] MvPowerSeries σ P) : L →ₐ[k] MvPowerSeries σ Q :=
  { (MvPowerSeries.map (i : P →+* Q)).comp (Ψ : L →+* MvPowerSeries σ P) with
    commutes' := fun c => by
      simp [MvPowerSeries.algebraMap_apply] }

@[simp] lemma mapAlgHom_apply (i : P →ₐ[k] Q) (Ψ : L →ₐ[k] MvPowerSeries σ P) (h : L) :
    mapAlgebra i Ψ h = map (i : P →+* Q) (Ψ h) := rfl

noncomputable def substAlgHom {τ : Type} {a : σ → MvPowerSeries τ Q} (ha : HasSubst a)
    (Ψ : L →ₐ[k] MvPowerSeries σ Q) : L →ₐ[k] MvPowerSeries τ Q :=
  ((MvPowerSeries.substAlgHom ha).restrictScalars k).comp Ψ

@[simp] lemma substAlgHom_apply {τ : Type} {a : σ → MvPowerSeries τ Q} (ha : HasSubst a)
    (Ψ : L →ₐ[k] MvPowerSeries σ Q) (h : L) : substAlgHom ha Ψ h = subst a (Ψ h) := by
  simp [substAlgHom]
end

section
variable {σ : Type} {P Q : Type u} [CommRing P] [CommRing Q]
lemma map_smul (g : P →+* Q) (c : P) (f : MvPowerSeries σ P) : map g (c • f) = g c • map g f := by
  ext I; simp [coeff_map]
end

end Desingularization.SemistableReduction.RegularModels.HullDynamics.HullAlgebraicity
