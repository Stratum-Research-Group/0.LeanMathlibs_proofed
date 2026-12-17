import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.RootPolynomial
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.SubstitutionSupport
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.TowerTaylor

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma isIntegral_subst {B : Fin j → series j P} (hB0 : ∀ a, constantCoeff (B a) = 0) (hBi : ∀ a, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (B a))
    {f : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (subst B f) := by
  rw [← comp_eq_subst hB0]
  have hadm : IsAdmissible 0 B := fun a => ⟨hBi a, by rw [hB0, norm_zero]⟩
  exact isIntegral_iff_mem_filtration.2 (mem_filtration_comp hadm le_rfl zero_le_one zero_le_one (isIntegral_iff_mem_filtration.1 hf))

lemma isIntegral_hasseDeriv (I : Fin j →₀ ℕ) {f : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (hasseDeriv I f) := fun J => by
  rw [coeff_hasseDeriv, norm_mul, norm_prod]
  refine mul_le_one₀ ?_ (norm_nonneg _) (hf _)
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => IsUltrametricDist.norm_natCast_le_one P _

lemma isIntegral_X (b : Fin j) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (X b : series j P) := fun J => by
  rw [coeff_X]; split_ifs <;> simp

lemma isIntegral_C {c : P} (hc : ‖c‖ ≤ 1) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (C c : series j P) := fun J => by
  rw [coeff_C]; split_ifs <;> simp [hc]

lemma isIntegral_rootPoly {p : ℕ} (a : Fin j) {π : P} (hπ : ‖π‖ < 1) (b : Fin j) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (HullDynamics.artinSchreier p a π b : series j P) := by
  unfold HullDynamics.artinSchreier
  split_ifs
  · refine (integralSubring j P).sub_mem ((integralSubring j P).pow_mem (isIntegral_X b) p) ((integralSubring j P).mul_mem (isIntegral_C ?_) (isIntegral_X b))
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hπ.le
  · exact isIntegral_X b

lemma hasBoundedCoeffs_of_isIntegral {f : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) : IsBounded f := ⟨1, hf⟩

lemma supNorm_le_one_of_isIntegral {f : series j P} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm f ≤ 1 := supNorm_le zero_le_one hf

lemma hasseDeriv_single (b : Fin j) (f : series j P) : hasseDeriv (Finsupp.single b 1) f = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.pairing b f := by
  ext J
  rw [coeff_hasseDeriv, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition.coeff_pderiv, Finset.prod_eq_single b]
  · simp
  · intro s _ hs; simp [Finsupp.single_apply, Ne.symm hs]
  · simp

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} [hp : Fact p.Prime] [CharP P p]

variable (p) in
noncomputable def ambientAlgebra (w : Fin j → series j P) (a : Fin j) (π : P) : Fin j → series j P :=
  fun b => subst w (HullDynamics.artinSchreier p a π b : series j P)

lemma twistedPoly_const {w : Fin j → series j P} (hw0 : ∀ m, constantCoeff (w m) = 0) (a : Fin j) (π : P) (b : Fin j) :
    constantCoeff (ambientAlgebra p w a π b) = 0 := by
  rw [ambientAlgebra, HullDynamics.DifferenceSignature.constantCoeff_subst hw0]; exact rootPoly_const a π b

noncomputable def heightValuation {B : Fin j → series j P} (hB0 : ∀ a, constantCoeff (B a) = 0) (f : series j P) : indexBound j P :=
  map (baseSeries hB0) (taylorExpansion f) - C (subst B f)

lemma coeff_correctionPoly {B : Fin j → series j P} (hB0 : ∀ a, constantCoeff (B a) = 0) (f : series j P) (I : Fin j →₀ ℕ) :
    coeff I (heightValuation hB0 f) = subst B (hasseDeriv I f) - if I = 0 then subst B f else 0 := by
  rw [heightValuation, map_sub, coeff_map, coeff_taylor, baseSubst_apply, coeff_C]

lemma correctionPoly_const {B : Fin j → series j P} (hB0 : ∀ a, constantCoeff (B a) = 0) (f : series j P) :
    constantCoeff (heightValuation hB0 f) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_correctionPoly, hasseDeriv_zero, if_pos rfl, sub_self]

theorem derivation_succ {w : Fin j → series j P} (hw0 : ∀ m, constantCoeff (w m) = 0) (a : Fin j) (π : P)
    (v : Fin j → series j P) (m : Fin j) :
    derivative (fun m => subst w (subst (HullDynamics.artinSchreier p a π : Fin j → series j P) (v m))) m =
      subst (derivative w) (subst (ambientNorm p a π) (heightValuation (twistedPoly_const hw0 a π) (v m))) := by
  have hAS := hasSubst_of_constantCoeff_zero (rootPoly_const (p := p) (j := j) a π)
  have hw := hasSubst_of_constantCoeff_zero hw0
  have hN := hasSubst_of_constantCoeff_zero (normalizedRootPoly_const (p := p) (j := j) (P := P) a π)
  have hD := hasSubst_of_constantCoeff_zero (derivation_const w)
  have e0 : subst w (subst (HullDynamics.artinSchreier p a π : Fin j → series j P) (v m)) = subst (ambientAlgebra p w a π) (v m) :=
    subst_comp_subst_apply hAS hw (v m)
  have e1 : derivative (ambientAlgebra p w a π) = fun b => subst (derivative w) (ambientNorm p a π b) := funext (derivation_rootPoly hw0 a π)
  show taylorExpansion (subst w (subst (HullDynamics.artinSchreier p a π : Fin j → series j P) (v m))) -
    C (subst w (subst (HullDynamics.artinSchreier p a π : Fin j → series j P) (v m))) = _
  rw [e0, taylor_subst (twistedPoly_const hw0 a π), e1, ← subst_comp_subst_apply hN hD, heightValuation, subst_sub hN, subst_C,
    subst_sub hD, subst_C]

lemma coeff_derivation (w : Fin j → series j P) (m : Fin j) (I : Fin j →₀ ℕ) :
    coeff I (derivative w m) = hasseDeriv I (w m) - if I = 0 then w m else 0 := by
  rw [derivative, map_sub, coeff_taylor, coeff_C]

lemma derivation_eq_correctionPoly (v : Fin j → series j P) (m : Fin j) :
    derivative v m = heightValuation (B := fun a => (X a : series j P)) (fun a => by simp) (v m) := by
  ext I : 1
  rw [coeff_derivation, coeff_correctionPoly, subst_self]; rfl

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] (O : Subalgebra P (series j P))
  {p : ℕ} [hp : Fact p.Prime] [CharP P p]

variable (p) in
noncomputable def ambientValuationRing (a : Fin j) (π : P) : Fin j → MvPowerSeries (Fin j) O :=
  fun b => if b = a then X b ^ p - C (algebraMap P O (π ^ (p - 1))) * X b else X b

lemma map_reduce_integralRootPoly (a : Fin j) (π : P) (b : Fin j) : map (valuation O) (ambientValuationRing O p a π b) = ambientNorm p a π b := by
  unfold ambientValuationRing ambientNorm; split_ifs <;> simp [map_sub, map_pow, map_mul, map_X, map_C, reduce_apply, algebraMap_powerSeries]

lemma normalizedRootPoly_mem_integers (a : Fin j) (π : P) (b : Fin j) : IsInValuationRing O (ambientNorm p a π b) := fun I => by
  rw [← map_reduce_integralRootPoly O, coeff_map, reduce_apply]; exact (coeff I (ambientValuationRing O p a π b)).2

lemma xiMul_normalizedRootPoly {Q : Type u} [NormedField Q] (ξ : O →+* Q) (a : Fin j) (π : P) (b : Fin j) :
    comparisonMatrix O ξ (ambientNorm p a π b) = HullDynamics.artinSchreier p a (ξ (algebraMap P O π)) b := by
  rw [← map_reduce_integralRootPoly O, comparisonMatrix, liftInteger_map_reduce]
  unfold ambientValuationRing HullDynamics.artinSchreier; split_ifs <;> simp [map_sub, map_pow, map_mul, map_X, map_C]

lemma mem_integers_of_isIntegral (hO : ∀ f, f ∈ O ↔ IsBounded f) {F : indexBound j P} (h : ∀ I, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (coeff I F)) : IsInValuationRing O F :=
  fun I => (hO _).2 (hasBoundedCoeffs_of_isIntegral (h I))

end

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.TowerTaylor
