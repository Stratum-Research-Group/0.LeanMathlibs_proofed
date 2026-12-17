import Desingularization.LogResolution.IsometricExtensions.TranslationInverse
import Desingularization.LogResolution.IsometricExtensions.FormalInverseIntegrality
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.TranslationComposition

section
variable {m : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

theorem exists_subst_eq_X_of_norm_jacobianAtOrigin_eq_one {hv : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (h0 : ∀ l, constantCoeff (hv l) = 0)
    (hI : ∀ l, CoeffNormLeOne (hv l)) (hlin : ‖jacobianAtOrigin hv‖ = 1) :
    ∃ τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P, (∀ l, constantCoeff (τ l) = 0) ∧ (∀ l, CoeffNormLeOne (τ l)) ∧
      ∀ l, subst τ (hv l) = X l := by
  set A : Matrix (Fin m) (Fin m) P := Matrix.of fun a b => coeff (Finsupp.single b 1) (hv a) with hA
  have hdet : A.det = jacobianAtOrigin hv := rfl
  have hd : ‖A.det‖ = 1 := by rw [hdet, hlin]
  have hu : IsUnit A.det :=
    isUnit_iff_ne_zero.2 (fun h => by rw [h, norm_zero] at hd; exact zero_ne_one hd)
  have hAB : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hu
  have hE1 : ∀ a b, coeff (Finsupp.single b 1) (hv a) = A a b := fun a b => rfl
  have hAint : ∀ i j, ‖A i j‖ ≤ 1 := fun i j => hI i _
  obtain ⟨hO, -, hs⟩ := IntegralFormalInverse.formalInverse_spec h0 hE1 hAB
  exact ⟨IntegralFormalInverse.formalInverse hv A A⁻¹, fun l => IntegralFormalInverse.vanishesBelowDegree_one_iff.1 (hO l),
    IntegralFormalInverse.coeffNormLeOne_formalInverse h0 hE1 hI (IntegralFormalInverse.norm_inv_apply_le_one A hAint hd), hs⟩

lemma subst_subst_eq_self_of_subst_eq_X {hv τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (h0 : ∀ l, constantCoeff (hv l) = 0)
    (hτ0 : ∀ l, constantCoeff (τ l) = 0) (hs : ∀ l, subst τ (hv l) = X l) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) :
    subst τ (subst hv f) = f := by
  rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero h0) (hasSubst_of_constantCoeff_zero hτ0)]
  simp only [hs]
  rw [subst_self]; rfl

lemma hasBoundedCoeffs_subst_and_supNorm_le {σ' : Type} {Q : Type u} [NormedField Q] [IsUltrametricDist Q]
    {a : Fin m → MvPowerSeries σ' Q} (ha0 : ∀ s, constantCoeff (a s) = 0) (ha : ∀ s, CoeffNormLeOne (a s))
    {f : MvPowerSeries (Fin m) Q} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst a f) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (subst a f) ≤ Desingularization.NonarchimedeanAnalysis.supNorm f :=
  ⟨⟨Desingularization.NonarchimedeanAnalysis.supNorm f, norm_coeff_subst_le ha0 ha (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf)⟩,
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f) (norm_coeff_subst_le ha0 ha (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf))⟩

lemma coeffNormLeOne_subst {σ' : Type} {Q : Type u} [NormedField Q] [IsUltrametricDist Q]
    {a : Fin m → MvPowerSeries σ' Q} (ha0 : ∀ s, constantCoeff (a s) = 0) (ha : ∀ s, CoeffNormLeOne (a s))
    {f : MvPowerSeries (Fin m) Q} (hf : CoeffNormLeOne f) : CoeffNormLeOne (subst a f) :=
  norm_coeff_subst_le ha0 ha zero_le_one hf

end

section
variable {k L : Type u} [Field k] [Field L] [Algebra k L] {m n : ℕ} {P : Type u} [Field P]
  [Algebra k P]

def PderivCombinationOf (ex : L →ₐ[k] MvPowerSeries (Fin m) P) (y : Fin n → L) (h : L) : Prop :=
  ∃ e : Fin n → L, ∀ j, MvPowerSeries.pderiv (R := P) j (ex h) =
    ∑ a, ex (e a) * MvPowerSeries.pderiv (R := P) j (ex (y a))

variable {ex : L →ₐ[k] MvPowerSeries (Fin m) P} {y : Fin n → L}

lemma pderivCombinationOf_of_pderiv_eq_zero {h : L} (hc : ∀ j, MvPowerSeries.pderiv (R := P) j (ex h) = 0) : PderivCombinationOf ex y h :=
  ⟨0, fun j => by simp [hc]⟩

lemma pderivCombinationOf_generator (a : Fin n) : PderivCombinationOf ex y (y a) := by
  classical
  refine ⟨Pi.single a 1, fun j => ?_⟩
  rw [Finset.sum_eq_single a (fun b _ hb => by rw [Pi.single_eq_of_ne hb, map_zero, zero_mul])
    (by simp), Pi.single_eq_same, map_one, one_mul]

lemma pderivCombinationOf_add {h₁ h₂ : L} (g₁ : PderivCombinationOf ex y h₁) (g₂ : PderivCombinationOf ex y h₂) : PderivCombinationOf ex y (h₁ + h₂) := by
  obtain ⟨e₁, he₁⟩ := g₁
  obtain ⟨e₂, he₂⟩ := g₂
  refine ⟨e₁ + e₂, fun j => ?_⟩
  simp only [map_add, he₁, he₂, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma pderivCombinationOf_mul {h₁ h₂ : L} (g₁ : PderivCombinationOf ex y h₁) (g₂ : PderivCombinationOf ex y h₂) : PderivCombinationOf ex y (h₁ * h₂) := by
  obtain ⟨e₁, he₁⟩ := g₁
  obtain ⟨e₂, he₂⟩ := g₂
  refine ⟨fun a => h₁ * e₂ a + h₂ * e₁ a, fun j => ?_⟩
  rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, he₁, he₂]
  simp only [map_add, map_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

lemma pderivCombinationOf_inv {h : L} (g : PderivCombinationOf ex y h) : PderivCombinationOf ex y h⁻¹ := by
  by_cases h0 : h = 0
  · subst h0; rw [inv_zero]; exact pderivCombinationOf_of_pderiv_eq_zero (fun j => by simp)
  obtain ⟨e, he⟩ := g
  refine ⟨fun a => -(h⁻¹ * h⁻¹) * e a, fun j => ?_⟩
  have h1 : ex h⁻¹ * ex h = 1 := by rw [← map_mul, inv_mul_cancel₀ h0, map_one]
  have h2 : ex h⁻¹ * MvPowerSeries.pderiv (R := P) j (ex h) + ex h * MvPowerSeries.pderiv (R := P) j (ex h⁻¹) = 0 := by
    have := (MvPowerSeries.pderiv (R := P) j).leibniz (ex h⁻¹) (ex h)
    rw [h1, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at this
    linear_combination -this
  have h3 : MvPowerSeries.pderiv (R := P) j (ex h⁻¹) = -(ex h⁻¹ * ex h⁻¹) * MvPowerSeries.pderiv (R := P) j (ex h) := by
    linear_combination (ex h⁻¹) * h2 - MvPowerSeries.pderiv (R := P) j (ex h⁻¹) * h1
  rw [h3, he]
  simp only [map_mul, map_neg, Finset.mul_sum, mul_assoc]

variable (ex y) in
def pderivCombinationField (B : IntermediateField k L)
    (hB : ∀ b ∈ B, ∀ j, MvPowerSeries.pderiv (R := P) j (ex b) = 0) : IntermediateField B L where
  carrier := {h | PderivCombinationOf ex y h}
  mul_mem' := pderivCombinationOf_mul
  add_mem' := pderivCombinationOf_add
  algebraMap_mem' b := pderivCombinationOf_of_pderiv_eq_zero (hB b b.2)
  inv_mem' _ hh := pderivCombinationOf_inv hh

theorem pderivCombinationOf_of_isSeparable (B : IntermediateField k L)
    (hsep : ∀ g : L, IsSeparable (IntermediateField.adjoin B (Set.range y)) g)
    (hB : ∀ b ∈ B, ∀ j, MvPowerSeries.pderiv (R := P) j (ex b) = 0) (h : L) : PderivCombinationOf ex y h := by
  classical
  set K := IntermediateField.adjoin B (Set.range y)
  have hK : K ≤ pderivCombinationField ex y B hB := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    exact pderivCombinationOf_generator a
  have claim : ∀ g : Polynomial K, ∃ e : Fin n → L, ∀ j,
      MvPowerSeries.pderiv (R := P) j (ex (Polynomial.aeval h g)) =
        ∑ a, ex (e a) * MvPowerSeries.pderiv (R := P) j (ex (y a)) +
          ex (Polynomial.aeval h (Polynomial.derivative g)) * MvPowerSeries.pderiv (R := P) j (ex h) := by
    intro g
    induction g using Polynomial.induction_on with
    | C c =>
      obtain ⟨e, he⟩ := hK c.2
      refine ⟨e, fun j => ?_⟩
      rw [Polynomial.aeval_C, Polynomial.derivative_C, map_zero, map_zero, zero_mul, add_zero]
      exact he j
    | add p q hp hq =>
      obtain ⟨e₁, he₁⟩ := hp
      obtain ⟨e₂, he₂⟩ := hq
      refine ⟨e₁ + e₂, fun j => ?_⟩
      simp only [map_add, he₁, he₂, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      ring
    | monomial d c ih =>
      obtain ⟨e, he⟩ := ih
      refine ⟨fun a => h * e a, fun j => ?_⟩
      have E : (Polynomial.C c * Polynomial.X ^ (d + 1) : Polynomial K) =
          (Polynomial.C c * Polynomial.X ^ d) * Polynomial.X := by ring
      rw [E]
      generalize (Polynomial.C c * Polynomial.X ^ d : Polynomial K) = p at he ⊢
      rw [map_mul, Polynomial.aeval_X, map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, he,
        Polynomial.derivative_mul, Polynomial.derivative_X, mul_one, map_add, map_mul,
        Polynomial.aeval_X]
      simp only [map_add, map_mul]
      rw [mul_add, Finset.mul_sum]
      simp only [mul_assoc]
      ring
  obtain ⟨e, he⟩ := claim (minpoly K h)
  have hw : Polynomial.aeval h (Polynomial.derivative (minpoly K h)) ≠ 0 :=
    (hsep h).aeval_derivative_ne_zero (minpoly.aeval K h)
  set w := Polynomial.aeval h (Polynomial.derivative (minpoly K h))
  refine ⟨fun a => -(w⁻¹ * e a), fun j => ?_⟩
  have h0 := he j
  rw [minpoly.aeval, map_zero, map_zero] at h0
  have h1 : ex w⁻¹ * ex w = 1 := by rw [← map_mul, inv_mul_cancel₀ hw, map_one]
  have : MvPowerSeries.pderiv (R := P) j (ex h) = -(ex w⁻¹ * ∑ a, ex (e a) * MvPowerSeries.pderiv (R := P) j (ex (y a))) := by
    linear_combination (-(ex w⁻¹)) * h0 - MvPowerSeries.pderiv (R := P) j (ex h) * h1
  rw [this]
  simp only [map_neg, map_mul, neg_mul, Finset.mul_sum, Finset.sum_neg_distrib, mul_assoc]

end

end Desingularization.LogResolution.FiberSystems.TranslationComposition
