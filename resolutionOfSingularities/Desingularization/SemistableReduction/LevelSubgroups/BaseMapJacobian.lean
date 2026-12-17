import Desingularization.SemistableReduction.LevelSubgroups.AnalyticFrames
import Desingularization.SemistableReduction.TaylorPolydiscs.UniversalPolydiscFiber
import Desingularization.CompleteValuedFields.SupNormEvalTsum
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.AlmostOrthogonalPBasis
import Desingularization.SemistableReduction.LevelSubgroups.BaseVariableExtension
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.FiberBlockHomogeneity
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {n j : ℕ}

lemma isBounded_det {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)) (h : ∀ a b, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (M a b)) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs M.det := by
  let M' : Matrix ι ι (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin n) P) := Matrix.of fun a b => ⟨M a b, h a b⟩
  have h1 : M.det = (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin n) P).val.toRingHom M'.det := by rw [RingHom.map_det]; rfl
  rw [h1]; exact (M'.det).2

lemma hasConstantNorm_of_mul_extendVars (hj : j ≤ n) {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} {h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) (hh : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs h)
    (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (g * extendVars hj h)) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm h := by
  have hc : constantCoeff (g * extendVars hj h) = constantCoeff g * constantCoeff h := by
    rw [map_mul, constantCoeff_extendVars]
  have hc0 := hf.1
  rw [hc] at hc0
  have hg0 : constantCoeff g ≠ 0 := left_ne_zero_of_mul hc0
  have hh0 : constantCoeff h ≠ 0 := right_ne_zero_of_mul hc0
  refine ⟨hh0, fun I => ?_⟩
  have hsup : Desingularization.NonarchimedeanAnalysis.supNorm (g * extendVars hj h) ≤ ‖constantCoeff (g * extendVars hj h)‖ :=
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) hf.2
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul hg (isBounded_extendVars hj hh), supNorm_extendVars hj hh, hc, norm_mul] at hsup
  have hcg : ‖constantCoeff g‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm g := by
    have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hg 0; rwa [coeff_zero_eq_constantCoeff_apply] at this
  have hgpos : 0 < Desingularization.NonarchimedeanAnalysis.supNorm g := lt_of_lt_of_le (norm_pos_iff.2 hg0) hcg
  have hsh : Desingularization.NonarchimedeanAnalysis.supNorm h ≤ ‖constantCoeff h‖ := by
    by_contra hlt
    push Not at hlt
    have : Desingularization.NonarchimedeanAnalysis.supNorm g * ‖constantCoeff h‖ < Desingularization.NonarchimedeanAnalysis.supNorm g * Desingularization.NonarchimedeanAnalysis.supNorm h := mul_lt_mul_of_pos_left hlt hgpos
    nlinarith [norm_nonneg (constantCoeff h)]
  exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hh I).trans hsh

lemma jacobian_eq_det_toSquareBlock_mul_extendVars (hj : j ≤ n) (F : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    (hF : ∀ m : Fin j, F (Fin.castLE hj m) = extendVars hj (β m)) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian F = (Matrix.toSquareBlockProp (Matrix.of fun a b => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (F a)) (fun c : Fin n => j ≤ (c : ℕ))).det *
      extendVars hj (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β) := by
  classical
  unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian
  rw [Matrix.twoBlockTriangular_det _ (fun c : Fin n => j ≤ (c : ℕ))]
  · congr 1
    let eb : Fin j ≃ {a : Fin n // ¬ j ≤ (a : ℕ)} :=
      { toFun := fun m => ⟨Fin.castLE hj m, by simp⟩
        invFun := fun a => ⟨a.1, by have := a.2; omega⟩
        left_inv := fun m => by ext; simp
        right_inv := fun a => by ext; simp }
    rw [← Matrix.det_submatrix_equiv_self eb, ← baseInclusionAlgHom_apply,
      show ∀ X, baseInclusionAlgHom hj X = (baseInclusionAlgHom hj).toRingHom X from fun _ => rfl, RingHom.map_det]
    congr 1
    refine Matrix.ext fun m m' => ?_
    show Desingularization.NonarchimedeanAnalysis.formalPartialDeriv (Fin.castLE hj m') (F (Fin.castLE hj m)) = baseInclusionAlgHom hj (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m' (β m))
    rw [hF, partialDeriv_extendVars, dif_pos (by simp), baseInclusionAlgHom_apply]
    rfl
  · intro i hi c hc
    have hi' : (i : ℕ) < j := by omega
    have : i = Fin.castLE hj ⟨i, hi'⟩ := Fin.ext rfl
    simp only [Matrix.of_apply]
    rw [this, hF, partialDeriv_extendVars, dif_neg (by omega)]
end

section
variable {k : Type u} [Field k] {L : Type u} [Field L] [Algebra k L]

lemma isSeparatingTranscendenceBasisOver_bot {n : ℕ} {x : Fin n → L} (hx : IsSeparatingTranscendenceBasis k x) :
    UniversalPolydiscs.IsSeparatingTranscendenceBasisOver (⊥ : IntermediateField k L) x := by
  have : Algebra.IsAlgebraic k (⊥ : IntermediateField k L) := by
    refine ⟨fun z => ?_⟩
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 z.2
    have : z = algebraMap k (⊥ : IntermediateField k L) c := Subtype.ext hc.symm
    rw [this]; exact isAlgebraic_algebraMap c
  refine ⟨hx.1.extendScalars _, fun g => ?_⟩
  let F1 := IntermediateField.adjoin k (Set.range x)
  let F2 := IntermediateField.adjoin (⊥ : IntermediateField k L) (Set.range x)
  have h2 : F1.toSubfield ≤ F2.toSubfield := by
    rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
    rintro z (⟨c, rfl⟩ | ⟨i, rfl⟩)
    · exact F2.algebraMap_mem ⟨algebraMap k L c, IntermediateField.algebraMap_mem _ c⟩
    · exact IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  have hle : ∀ z ∈ F1, z ∈ F2 := fun z hz => h2 hz
  let ι : F1 →+* F2 :=
    { toFun := fun z => ⟨z, hle z z.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hs : (minpoly F1 g).Separable := hx.2 g
  have hint : IsIntegral F1 g := (hx.2 g).isIntegral
  have hdvd : minpoly F2 g ∣ (minpoly F1 g).map ι := by
    apply minpoly.dvd
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have : (algebraMap F2 L).comp ι = algebraMap F1 L := rfl
    rw [this, ← Polynomial.aeval_def, minpoly.aeval]
  exact Polynomial.Separable.of_dvd (hs.map) hdvd

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K}

lemma isBounded_embedding (S : PowerSeriesModel p η t j) (h : S.M) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (S.Φ h) := ⟨‖η h‖, S.vc.contr h⟩

lemma isBounded_baseMap (S : PowerSeriesModel p η t j) (hj : j ≤ n) (m : Fin j) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (baseMap S hj m) :=
  ⟨‖η (t (Fin.castLE hj m))‖, fun J => by
    rw [baseMap, coeff_fiberCoeff_eq_coeff_add]; exact S.vc.contr _ _⟩

lemma embedding_baseCoord (S : PowerSeriesModel p η t j) (hj : j ≤ n) (m : Fin j) :
    S.Φ ⟨t (Fin.castLE hj m), S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩ = extendVars hj (baseMap S hj m) :=
  eq_extendVars_of_varsSubset_lt hj (S.base ⟨Fin.castLE hj m, m.2⟩)

lemma embedding_eq_extendVars_baseMap_of_eq (S : PowerSeriesModel p η t j) (hj : j ≤ n) (x : Fin n → S.M)
    (hx : ∀ m : Fin j, (x (Fin.castLE hj m) : K) = t (Fin.castLE hj m)) (m : Fin j) :
    S.Φ (x (Fin.castLE hj m)) = extendVars hj (baseMap S hj m) := by
  rw [show x (Fin.castLE hj m) = ⟨t (Fin.castLE hj m), S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩ from
    Subtype.ext (hx m)]
  exact embedding_baseCoord S hj m

theorem hasConstantNorm_jacobian_baseMap (S : PowerSeriesModel p η t j) (hj : j ≤ n) (x : Fin n → S.M)
    (hx : ∀ m : Fin j, (x (Fin.castLE hj m) : K) = t (Fin.castLE hj m))
    (hC : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun a => S.Φ (x a))) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (baseMap S hj)) := by
  classical
  rw [jacobian_eq_det_toSquareBlock_mul_extendVars hj _ _ (embedding_eq_extendVars_baseMap_of_eq S hj x hx)] at hC
  refine hasConstantNorm_of_mul_extendVars hj (isBounded_det _ fun a b => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv (isBounded_embedding S _) _) ?_ hC
  unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian
  exact isBounded_det _ fun a b => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv (isBounded_baseMap S hj a) b

end

end Desingularization.SemistableReduction.AnalyticFrames.FiberBlockHomogeneity
