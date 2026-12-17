import Desingularization.SemistableReduction.WeightedGaussCompletion.InitialFieldFrame
import Desingularization.SemistableReduction.WeightedGaussCompletion.ReducedCoefficients
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames Desingularization.SemistableReduction.AffinoidFrames MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.PerfectSubfieldTaylorSubstitution

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n} {κ : DiscQuotientKind}
  (Y : LevelData p η t j hj κ)

noncomputable def taylorIntegral : unitBall Y.T.KK →+* Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.integralSeries (n - j) P where
  toFun y := ⟨taylorSubst Y ⟨y.1, y.2.1⟩, fun I => (norm_coeff_taylorSubst_le Y _ I).trans y.2.2⟩
  map_one' := Subtype.ext (by
    show taylorSubst Y ⟨1, _⟩ = 1
    exact map_one (taylorSubst Y))
  map_mul' x y := Subtype.ext (by
    show taylorSubst Y ⟨x.1 * y.1, _⟩ = taylorSubst Y ⟨x.1, _⟩ * taylorSubst Y ⟨y.1, _⟩
    rw [← map_mul]; rfl)
  map_zero' := Subtype.ext (by
    show taylorSubst Y ⟨0, _⟩ = 0
    exact map_zero (taylorSubst Y))
  map_add' x y := Subtype.ext (by
    show taylorSubst Y ⟨x.1 + y.1, _⟩ = taylorSubst Y ⟨x.1, _⟩ + taylorSubst Y ⟨y.1, _⟩
    rw [← map_add]; rfl)

noncomputable def residueTaylor : unitBall Y.T.KK →+* MvPowerSeries (Fin (n - j)) (Desingularization.NonarchimedeanAnalysis.NormResidueField P) :=
  reduceCoeffs.comp (taylorIntegral Y)

lemma residueTaylor_mem_constants_iff (y : unitBall Y.T.KK) :
    residueTaylor Y y ∈ constants (Fin (n - j)) (Desingularization.NonarchimedeanAnalysis.NormResidueField P) ↔ ∀ I, I ≠ 0 → ‖coeff I (taylorSubst Y ⟨y.1, y.2.1⟩)‖ < 1 :=
  reduceCoeffs_mem_constants_iff (taylorIntegral Y y)

lemma residueTaylor_eq_zero_of_norm_lt_one (y : unitBall Y.T.KK) (hy : ‖(y : P)‖ < 1) : residueTaylor Y y = 0 := by
  ext I
  rw [coeff_zero, residueTaylor, RingHom.comp_apply, coeff_reduceCoeffs]
  exact (residue_eq_zero_iff_norm_lt_one _).2 ((norm_coeff_taylorSubst_le Y _ I).trans_lt hy)

lemma residueTaylor_mem_constants_of_mem_coeffField (y : unitBall Y.T.KK) (hy : (y : P) ∈ Y.T.K') : residueTaylor Y y ∈ constants (Fin (n - j)) (Desingularization.NonarchimedeanAnalysis.NormResidueField P) := by
  classical
  rw [residueTaylor_mem_constants_iff]
  intro I hI
  rw [taylorSubst_of_mem_coeffField Y (x := ⟨y.1, y.2.1⟩) hy, coeff_C, if_neg hI, norm_zero]
  exact zero_lt_one

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n} {κ : DiscQuotientKind}
  (Y : LevelData p η t j hj κ)

lemma sum_mul_mem_ambientField {r : ℕ} (c : Fin r → P) (hc : ∀ i, c i ∈ Y.T.K') (h : Fin r → K) :
    ∑ i, c i * η (h i) ∈ Y.T.KK :=
  Subfield.sum_mem _ fun i _ => Subfield.mul_mem _ (Y.T.le₂ (hc i)) (Y.T.L_le _)

lemma mk_sum_mul_eq_sum_mul {r : ℕ} (c : Fin r → P) (hc : ∀ i, c i ∈ Y.T.K') (h : Fin r → K) :
    (⟨∑ i, c i * η (h i), sum_mul_mem_ambientField Y c hc h⟩ : Y.T.KK) =
      ∑ i, (⟨c i, Y.T.le₂ (hc i)⟩ : Y.T.KK) * ⟨η (h i), Y.T.L_le _⟩ := by
  apply Subtype.ext
  simp

lemma taylorSubst_sum_mul {r : ℕ} (c : Fin r → P) (hc : ∀ i, c i ∈ Y.T.K') (h : Fin r → K) :
    taylorSubst Y ⟨∑ i, c i * η (h i), sum_mul_mem_ambientField Y c hc h⟩ = ∑ i, c i • Y.T.H.ex ⟨h i, trivial⟩ := by
  rw [mk_sum_mul_eq_sum_mul Y c hc h, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, taylorSubst_coeffField Y ⟨c i, hc i⟩, taylorSubst_map_eq_expansion, smul_eq_C_mul]

lemma norm_coeff_sum_smul_tangent_le [Fact p.Prime] [CharP P p] {r : ℕ} (c : Fin r → P) (hc : ∀ i, c i ∈ Y.T.P₀)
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
  have hπi : ∀ s, CoeffsNormLeOne (π s) := by
    rintro (m | m)
    · intro J; simp only [hπ, Sum.elim_inl, coeff_X]; split_ifs <;> simp
    · exact m.elim0
  have hsπ : HasSubst π := hasSubst_of_constantCoeff_zero hπ0
  have htay : Y.T.taylor ⟨∑ i, c i * η (h i), sum_mul_mem_ambientField Y c hcK h⟩ = subst a (∑ i, c i • Y.T.Φ (h i)) := by
    rw [mk_sum_mul_eq_sum_mul Y c hcK h, map_sum]
    have : subst a (∑ i, c i • Y.T.Φ (h i)) = MvPowerSeries.substAlgHom hsa (∑ i, c i • Y.T.Φ (h i)) := by
      rw [coe_substAlgHom]
    rw [this, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_smul, coe_substAlgHom, ← Y.T.taylor_map_eq_subst, smul_eq_C_mul]
    congr 1
    exact taylor_of_mem_perfectField Y (hc i)
  have hback : subst π (subst a (∑ i, c i • Y.T.Φ (h i))) = ∑ i, c i • Y.T.Φ (h i) := by
    rw [subst_comp_subst_apply hsa hsπ]
    have : (fun m => subst π (a m)) = (fun m => (X m : MvPowerSeries (Fin n) P)) := by
      funext m; rw [ha]; simp only; rw [subst_X hsπ]; rfl
    rw [this, subst_self]; rfl
  rw [← hback, ← htay]
  exact Desingularization.SemistableReduction.UniversalPolydiscs.TateAlgebraEvaluation.norm_coeff_subst_le hπ0 hπi (norm_nonneg _) (Y.T.norm_coeff_taylor_le _) I

end
end Desingularization.SemistableReduction.AdditivePolynomials.PerfectSubfieldTaylorSubstitution
