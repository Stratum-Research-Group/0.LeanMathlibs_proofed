import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.FrobeniusSphericallyComplete
import Desingularization.SemistableReduction.ValuedFields.DimensionThreeDescent.RestrictedSeriesReduction
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DimensionThree Desingularization.SemistableReduction.RegularModels.AffineSemistableModels MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.BasePolynomialFrobenius

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n} {κ : ExtensionKind}
  (Y : ChartDatum p η t j hj κ)

noncomputable def toIntegers : ballSet Y.T.KK →+* integralSubring (n - j) P where
  toFun y := ⟨transitionMap Y ⟨y.1, y.2.1⟩, fun I => (coeff_psi_le Y _ I).trans y.2.2⟩
  map_one' := Subtype.ext (by
    show transitionMap Y ⟨1, _⟩ = 1
    exact map_one (transitionMap Y))
  map_mul' x y := Subtype.ext (by
    show transitionMap Y ⟨x.1 * y.1, _⟩ = transitionMap Y ⟨x.1, _⟩ * transitionMap Y ⟨y.1, _⟩
    rw [← map_mul]; rfl)
  map_zero' := Subtype.ext (by
    show transitionMap Y ⟨0, _⟩ = 0
    exact map_zero (transitionMap Y))
  map_add' x y := Subtype.ext (by
    show transitionMap Y ⟨x.1 + y.1, _⟩ = transitionMap Y ⟨x.1, _⟩ + transitionMap Y ⟨y.1, _⟩
    rw [← map_add]; rfl)

noncomputable def restrictionMap : ballSet Y.T.KK →+* MvPowerSeries (Fin (n - j)) (residue P) :=
  reductionHom.comp (toIntegers Y)

lemma mem_iff_norm_le (y : ballSet Y.T.KK) :
    restrictionMap Y y ∈ constant (Fin (n - j)) (residue P) ↔ ∀ I, I ≠ 0 → ‖coeff I (transitionMap Y ⟨y.1, y.2.1⟩)‖ < 1 :=
  reductionHom_mem_constants_iff (toIntegers Y y)

lemma norm_lt_of_small (y : ballSet Y.T.KK) (hy : ‖(y : P)‖ < 1) : restrictionMap Y y = 0 := by
  ext I
  rw [coeff_zero, restrictionMap, RingHom.comp_apply, coeff_reductionHom]
  exact (residue_eq_zero_iff _).2 ((coeff_psi_le Y _ I).trans_lt hy)

lemma norm_eq_on_extension (y : ballSet Y.T.KK) (hy : (y : P) ∈ Y.T.K') : restrictionMap Y y ∈ constant (Fin (n - j)) (residue P) := by
  classical
  rw [mem_iff_norm_le]
  intro I hI
  rw [psi_apply_mem_subfield Y (x := ⟨y.1, y.2.1⟩) hy, coeff_C, if_neg hI, norm_zero]
  exact zero_lt_one

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n} {κ : ExtensionKind}
  (Y : ChartDatum p η t j hj κ)

lemma sum_mem {r : ℕ} (c : Fin r → P) (hc : ∀ i, c i ∈ Y.T.K') (h : Fin r → K) :
    ∑ i, c i * η (h i) ∈ Y.T.KK :=
  Subfield.sum_mem _ fun i _ => Subfield.mul_mem _ (Y.T.le₂ (hc i)) (Y.T.L_le _)

lemma sum_mem_field {r : ℕ} (c : Fin r → P) (hc : ∀ i, c i ∈ Y.T.K') (h : Fin r → K) :
    (⟨∑ i, c i * η (h i), sum_mem Y c hc h⟩ : Y.T.KK) =
      ∑ i, (⟨c i, Y.T.le₂ (hc i)⟩ : Y.T.KK) * ⟨η (h i), Y.T.L_le _⟩ := by
  apply Subtype.ext
  simp

lemma map_sum_eq {r : ℕ} (c : Fin r → P) (hc : ∀ i, c i ∈ Y.T.K') (h : Fin r → K) :
    transitionMap Y ⟨∑ i, c i * η (h i), sum_mem Y c hc h⟩ = ∑ i, c i • Y.T.H.ex ⟨h i, trivial⟩ := by
  rw [sum_mem_field Y c hc h, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, psi_mem_subfield Y ⟨c i, hc i⟩, psi_eta, smul_eq_C_mul]

lemma coeff_le [Fact p.Prime] [CharP P p] {r : ℕ} (c : Fin r → P) (hc : ∀ i, c i ∈ Y.T.P₀)
    (h : Fin r → K) (I : Fin n →₀ ℕ) :
    ‖coeff I (∑ i, c i • Y.T.Φ (h i))‖ ≤ ‖∑ i, c i * η (h i)‖ := by
  have hcK : ∀ i, c i ∈ Y.T.K' := fun i => Y.T.le₁ (hc i)
  set a : Fin n → MvPowerSeries (Fin n ⊕ Fin 0) P := fun m => X (Sum.inl m) with ha
  have ha0 : ∀ m, constantCoeff (a m) = 0 := fun m => by simp [ha]
  have hsa : HasSubst a := hasSubst_of_constantCoeff_zero ha0
  set π : Fin n ⊕ Fin 0 → MvPowerSeries (Fin n) P := Sum.elim (fun m => X m) (fun _ => 0) with hπ
  have hπ0 : ∀ s, constantCoeff (π s) = 0 := by
    rintro (m | m)
    · simp [hπ]
    · exact m.elim0
  have hπi : ∀ s, IntegralityCondition (π s) := by
    rintro (m | m)
    · intro J; simp only [hπ, Sum.elim_inl, coeff_X]; split_ifs <;> simp
    · exact m.elim0
  have hsπ : HasSubst π := hasSubst_of_constantCoeff_zero hπ0
  have htay : Y.T.taylorExpansion ⟨∑ i, c i * η (h i), sum_mem Y c hcK h⟩ = subst a (∑ i, c i • Y.T.Φ (h i)) := by
    rw [sum_mem_field Y c hcK h, map_sum]
    have : subst a (∑ i, c i • Y.T.Φ (h i)) = substAlgHom hsa (∑ i, c i • Y.T.Φ (h i)) := by
      rw [coe_substAlgHom]
    rw [this, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_smul, coe_substAlgHom, ← Y.T.taylorExpansion_length, smul_eq_C_mul]
    congr 1
    exact taylor_basePolynomial Y (hc i)
  have hback : subst π (subst a (∑ i, c i • Y.T.Φ (h i))) = ∑ i, c i • Y.T.Φ (h i) := by
    rw [subst_comp_subst_apply hsa hsπ]
    have : (fun m => subst π (a m)) = (fun m => (X m : MvPowerSeries (Fin n) P)) := by
      funext m; rw [ha]; simp only; rw [subst_X hsπ]; rfl
    rw [this, subst_self]; rfl
  rw [← hback, ← htay]
  exact Desingularization.SemistableReduction.RegularModels.HullDynamics.HullPoints.norm_coeff_subst_le hπ0 hπi (norm_nonneg _) (Y.T.taylorExpansion_le _) I

end
end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.BasePolynomialFrobenius
