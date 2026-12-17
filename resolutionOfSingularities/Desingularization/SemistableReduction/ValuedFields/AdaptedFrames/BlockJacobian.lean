import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.AnalyticFrame
import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.Fibrations
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SupNormOfEvaluation
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.TaylorBasis
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.DiskRestriction
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ShiftVariableChange
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {n j : ℕ}

lemma isBounded_det {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι (series n P)) (h : ∀ a b, IsBounded (M a b)) :
    IsBounded M.det := by
  let M' : Matrix ι ι (SeriesComposition.bounded (Fin n) P) := Matrix.of fun a b => ⟨M a b, h a b⟩
  have h1 : M.det = (SeriesComposition.bounded (Fin n) P).val.toRingHom M'.det := by
    rw [RingHom.map_det]
    rfl
  rw [h1]
  exact (M'.det).2

lemma norm_const_of_mul_lift (hj : j ≤ n) {g : series n P} {h : series j P} (hg : IsBounded g) (hh : IsBounded h)
    (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (g * chartLift hj h)) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant h := by
  have hc : constantCoeff (g * chartLift hj h) = constantCoeff g * constantCoeff h := by
    rw [map_mul, constantCoeff_shift]
  have hc0 := hf.1
  rw [hc] at hc0
  have hg0 : constantCoeff g ≠ 0 := left_ne_zero_of_mul hc0
  have hh0 : constantCoeff h ≠ 0 := right_ne_zero_of_mul hc0
  refine ⟨hh0, fun I => ?_⟩
  have hsup : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (g * chartLift hj h) ≤ ‖constantCoeff (g * chartLift hj h)‖ :=
    SeriesComposition.supNorm_le (norm_nonneg _) hf.2
  rw [SeriesComposition.supNorm_mul hg (hasBoundedCoeffs_shift hj hh), supNorm_lift hj hh, hc, norm_mul] at hsup
  have hcg : ‖constantCoeff g‖ ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm g := by
    have := SeriesComposition.norm_coeff_le_supNorm hg 0
    rwa [coeff_zero_eq_constantCoeff_apply] at this
  have hgpos : 0 < Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm g := lt_of_lt_of_le (norm_pos_iff.2 hg0) hcg
  have hsh : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm h ≤ ‖constantCoeff h‖ := by
    by_contra hlt
    push Not at hlt
    have : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm g * ‖constantCoeff h‖ < Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm g * Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm h := mul_lt_mul_of_pos_left hlt hgpos
    nlinarith [norm_nonneg (constantCoeff h)]
  exact (SeriesComposition.norm_coeff_le_supNorm hh I).trans hsh

lemma jacobian_fromBlocks (hj : j ≤ n) (F : Fin n → series n P) (β : Fin j → series j P)
    (hF : ∀ m : Fin j, F (Fin.castLE hj m) = chartLift hj (β m)) :
    GlobalFrames.jacobian F = (Matrix.toSquareBlockProp (Matrix.of fun a b => Desingularization.SemistableReduction.RegularModels.AdditiveCurves.pairing b (F a)) (fun c : Fin n => j ≤ (c : ℕ))).det *
      chartLift hj (GlobalFrames.jacobian β) := by
  classical
  unfold GlobalFrames.jacobian
  rw [Matrix.twoBlockTriangular_det _ (fun c : Fin n => j ≤ (c : ℕ))]
  · congr 1
    let eb : Fin j ≃ {a : Fin n // ¬ j ≤ (a : ℕ)} :=
      { toFun := fun m => ⟨Fin.castLE hj m, by simp⟩
        invFun := fun a => ⟨a.1, by have := a.2; omega⟩
        left_inv := fun m => by ext; simp
        right_inv := fun a => by ext; simp }
    rw [← Matrix.det_submatrix_equiv_self eb, ← liftHom_apply,
      show ∀ X, liftHom hj X = (liftHom hj).toRingHom X from fun _ => rfl, RingHom.map_det]
    congr 1
    refine Matrix.ext fun m m' => ?_
    show Desingularization.SemistableReduction.RegularModels.AdditiveCurves.pairing (Fin.castLE hj m') (F (Fin.castLE hj m)) = liftHom hj (Desingularization.SemistableReduction.RegularModels.AdditiveCurves.pairing m' (β m))
    rw [hF, partialDerivative_shift, dif_pos (by simp), liftHom_apply]
    rfl
  · intro i hi c hc
    have hi' : (i : ℕ) < j := by omega
    have : i = Fin.castLE hj ⟨i, hi'⟩ := Fin.ext rfl
    simp only [Matrix.of_apply]
    rw [this, hF, partialDerivative_shift, dif_neg (by omega)]
end

section
variable {k : Type u} [Field k] {L : Type u} [Field L] [Algebra k L]

lemma relativeSeparableClosure_eq_bot {n : ℕ} {x : Fin n → L} (hx : IsSeparatingBasis k x) :
    HullDynamics.IsRelativelySeparating (⊥ : IntermediateField k L) x := by
  have : Algebra.IsAlgebraic k (⊥ : IntermediateField k L) := by
    refine ⟨fun z => ?_⟩
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 z.2
    have : z = algebraMap k (⊥ : IntermediateField k L) c := Subtype.ext hc.symm
    rw [this]
    exact isAlgebraic_algebraMap c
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

lemma isBounded_phi (S : ChartPredatum p η t j) (h : S.M) : IsBounded (S.Φ h) := ⟨‖η h‖, S.vc.contr h⟩

lemma isBounded_beta (S : ChartPredatum p η t j) (hj : j ≤ n) (m : Fin j) : IsBounded (beta S hj m) :=
  ⟨‖η (t (Fin.castLE hj m))‖, fun J => by
    rw [beta, coeff_variableChange]
    exact S.vc.contr _ _⟩

lemma phi_apply_zero (S : ChartPredatum p η t j) (hj : j ≤ n) (m : Fin j) :
    S.Φ ⟨t (Fin.castLE hj m), S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩ = chartLift hj (beta S hj m) :=
  eq_shift_of_vars_subset hj (S.base ⟨Fin.castLE hj m, m.2⟩)

lemma phi_apply_zero_of_eq (S : ChartPredatum p η t j) (hj : j ≤ n) (x : Fin n → S.M)
    (hx : ∀ m : Fin j, (x (Fin.castLE hj m) : K) = t (Fin.castLE hj m)) (m : Fin j) :
    S.Φ (x (Fin.castLE hj m)) = chartLift hj (beta S hj m) := by
  rw [show x (Fin.castLE hj m) = ⟨t (Fin.castLE hj m), S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩ from
    Subtype.ext (hx m)]
  exact phi_apply_zero S hj m

theorem jacobian_lowerBlock (S : ChartPredatum p η t j) (hj : j ≤ n) (x : Fin n → S.M)
    (hx : ∀ m : Fin j, (x (Fin.castLE hj m) : K) = t (Fin.castLE hj m))
    (hC : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (GlobalFrames.jacobian fun a => S.Φ (x a))) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsLocallyConstant (GlobalFrames.jacobian (beta S hj)) := by
  classical
  rw [jacobian_fromBlocks hj _ _ (phi_apply_zero_of_eq S hj x hx)] at hC
  refine norm_const_of_mul_lift hj (isBounded_det _ fun a b => SeriesComposition.isBounded_pderiv (isBounded_phi S _) _) ?_ hC
  unfold GlobalFrames.jacobian
  exact isBounded_det _ fun a b => SeriesComposition.isBounded_pderiv (isBounded_beta S hj a) b

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ShiftVariableChange
