import Desingularization.SemistableReduction.LevelSubgroups.FiberNorms
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.ModelPointsCorrespondence
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames Desingularization.SemistableReduction.AnalyticFrames.PointwiseOrthonormalFrame

section
variable {k P : Type u} [Field k] [NormedField P] [Algebra k P] [IsUltrametricDist P] [CompleteSpace P]
  {σ : Type} [LinearOrder σ] [Finite σ]

lemma continuous_of_norm_eq (g : P ≃ₐ[k] P) (hg : ∀ x, ‖g x‖ = ‖x‖) : Continuous g :=
  (AddMonoidHomClass.isometry_of_norm g hg).continuous

omit [IsUltrametricDist P] [CompleteSpace P] [LinearOrder σ] [Finite σ] in
lemma map_monomialEval (g : P ≃ₐ[k] P) (a : σ → P) (I : σ →₀ ℕ) :
    g (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a I) = Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (fun m => g (a m)) I := by
  simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod, map_prod, map_pow]

lemma apply_eval_eq_eval_map (g : P ≃ₐ[k] P) (hg : ∀ x, ‖g x‖ = ‖x‖) {a : σ → P} (ha : ∀ m, ‖a m‖ < 1)
    {f : MvPowerSeries σ P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    g (Desingularization.NonarchimedeanAnalysis.evalTsum a f) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => g (a m)) (map (g : P →+* P) f) := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_monomialEval ha hf).map_tsum g (continuous_of_norm_eq g hg)]
  congr 1; funext I
  rw [map_mul, map_monomialEval, coeff_map]; rfl

end

section
variable {P : Type u} [NormedField P] {n j : ℕ}

lemma monomialEval_mapDomain_castLE (hj : j ≤ n) (b : Fin n → P) (d : Fin j →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval b (Finsupp.mapDomain (Fin.castLE hj) d) = Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (fun m => b (Fin.castLE hj m)) d := by
  unfold Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval
  exact Finsupp.prod_mapDomain_index_inj (castLE_injective hj)

lemma monomialEval_mapDomain_val (b : Fin n → P) (e : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval b (Finsupp.mapDomain Subtype.val e) = Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (fun v : Desingularization.NonarchimedeanAnalysis.FrameIndex n j => b v.1) e := by
  unfold Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval
  exact Finsupp.prod_mapDomain_index_inj Subtype.val_injective

lemma eval_extendVars (hj : j ≤ n) (b : Fin n → P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    Desingularization.NonarchimedeanAnalysis.evalTsum b (extendVars hj f) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => b (Fin.castLE hj m)) f := by
  classical
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
  have hs : Function.support (fun I => coeff I (extendVars hj f) * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval b I) ⊆
      Set.range (Finsupp.mapDomain (Fin.castLE hj) : (Fin j →₀ ℕ) → (Fin n →₀ ℕ)) := by
    intro I hI
    by_cases hr : SupportInBase j I
    · exact ⟨restrictBase hj I, mapDomain_castLE_restrictBase hj hr⟩
    · exfalso; apply hI; simp only; rw [coeff_extendVars, if_neg hr, zero_mul]
  rw [← (Finsupp.mapDomain_injective (castLE_injective hj)).tsum_eq hs]
  congr 1; funext d; rw [coeff_mapDomain_castLE_extendVars, monomialEval_mapDomain_castLE]

noncomputable def joinCoords (hj : j ≤ n) (y : Fin j → P) (w : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → P) : Fin n → P :=
  fun i => if h : (i : ℕ) < j then y ⟨i, h⟩ else w ⟨i, not_lt.1 h⟩

lemma joinCoords_castLE (hj : j ≤ n) (y : Fin j → P) (w : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → P) (m : Fin j) :
    joinCoords hj y w (Fin.castLE hj m) = y m := by
  simp [joinCoords, m.2]

lemma joinCoords_val (hj : j ≤ n) (y : Fin j → P) (w : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → P) (v : Desingularization.NonarchimedeanAnalysis.FrameIndex n j) :
    joinCoords hj y w v.1 = w v := by
  have : ¬ ((v.1 : ℕ) < j) := not_lt.2 v.2
  simp [joinCoords, this]

lemma joinCoords_self (hj : j ≤ n) (c : Fin n → P) :
    joinCoords hj (fun m => c (Fin.castLE hj m)) (fun v => c v.1) = c := by
  funext i
  by_cases h : (i : ℕ) < j
  · simp only [joinCoords, dif_pos h]; rfl
  · simp only [joinCoords, dif_neg h]

lemma norm_joinCoords_lt_one (hj : j ≤ n) {y : Fin j → P} (hy : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y) {w : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → P} (hw : ∀ v, ‖w v‖ < 1) :
    ∀ i, ‖joinCoords hj y w i‖ < 1 := by
  intro i
  by_cases h : (i : ℕ) < j
  · simp only [joinCoords, dif_pos h]; exact hy _
  · simp only [joinCoords, dif_neg h]; exact hw _

lemma monomialEval_joinCoords (hj : j ≤ n) (y : Fin j → P) (w : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → P) (I : Fin n →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (joinCoords hj y w) I = Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval y (restrictBase hj I) * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval w (restrictFrameIndex I) := by
  conv_lhs => rw [← mapDomain_restrictBase_add_mapDomain_restrictFrameIndex hj I]
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_add, monomialEval_mapDomain_castLE, monomialEval_mapDomain_val]
  congr 2
  · funext m; exact joinCoords_castLE hj y w m
  · funext v; exact joinCoords_val hj y w v

lemma restrictBase_add_mapDomain (hj : j ≤ n) (d : Fin j →₀ ℕ) (e : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    restrictBase hj (Finsupp.mapDomain (Fin.castLE hj) d + Finsupp.mapDomain Subtype.val e) = d := by
  ext m; rw [restrictBase_apply, Finsupp.add_apply, mapDomain_castLE_apply_castLE, mapDomain_val_apply_castLE, add_zero]

lemma restrictFiber_add_mapDomain (hj : j ≤ n) (d : Fin j →₀ ℕ) (e : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    restrictFrameIndex (Finsupp.mapDomain (Fin.castLE hj) d + Finsupp.mapDomain Subtype.val e) = e := by
  ext v; rw [restrictFrameIndex_apply, Finsupp.add_apply, mapDomain_castLE_apply_frameIndex, mapDomain_val_apply_frameIndex, zero_add]

noncomputable def splitExponent (hj : j ≤ n) : (Fin n →₀ ℕ) ≃ (Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) × (Fin j →₀ ℕ) where
  toFun I := (restrictFrameIndex I, restrictBase hj I)
  invFun q := Finsupp.mapDomain (Fin.castLE hj) q.2 + Finsupp.mapDomain Subtype.val q.1
  left_inv I := mapDomain_restrictBase_add_mapDomain_restrictFrameIndex hj I
  right_inv q := by ext1 <;> simp [restrictBase_add_mapDomain, restrictFiber_add_mapDomain]

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {n j : ℕ}

theorem evalTsum_fiberAt (hj : j ≤ n) {y : Fin j → P} (hy : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y) {w : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → P} (hw : ∀ v, ‖w v‖ < 1)
    {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) : Desingularization.NonarchimedeanAnalysis.evalTsum w (restrictFiberAt hj y F) = Desingularization.NonarchimedeanAnalysis.evalTsum (joinCoords hj y w) F := by
  set E := splitExponent hj
  set T : (Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) × (Fin j →₀ ℕ) → P :=
    fun q => coeff q.2 (frameCoeff hj F q.1) * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval y q.2 * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval w q.1 with hTdef
  have hT : ∀ q, coeff (E.symm q) F * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (joinCoords hj y w) (E.symm q) = T q := by
    rintro ⟨e, d⟩
    simp only [hTdef, E, splitExponent, Equiv.coe_fn_symm_mk, monomialEval_joinCoords, restrictBase_add_mapDomain, restrictFiber_add_mapDomain, coeff_fiberCoeff_eq_coeff_add]
    ring
  have hsum : Summable T := by
    have h0 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_monomialEval (norm_joinCoords_lt_one hj hy hw) hF
    have h1 := (E.symm.summable_iff).2 h0
    have : ((fun I => coeff I F * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (joinCoords hj y w) I) ∘ E.symm) = T := funext hT
    rwa [this] at h1
  have hsl : ∀ e, Summable fun d => T (e, d) := fun e =>
    (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_monomialEval hy (hasBoundedCoeffs_fiberCoeff_of_hasBoundedCoeffs hj hF e)).mul_right (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval w e)
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq (joinCoords hj y w), ← E.symm.tsum_eq, funext hT, hsum.tsum_prod' hsl,
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
  congr 1; funext e
  rw [coeff_fiberAt_eq_evalTsum_fiberCoeff, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, ← tsum_mul_right]

end

section
variable {P : Type u} [NormedField P]

noncomputable def rename {σ τ : Type} (e : σ ≃ τ) (f : MvPowerSeries σ P) : MvPowerSeries τ P :=
  fun I => coeff (Finsupp.equivMapDomain e.symm I) f

lemma coeff_rename {σ τ : Type} (e : σ ≃ τ) (f : MvPowerSeries σ P) (I : τ →₀ ℕ) :
    coeff I (rename e f) = coeff (Finsupp.equivMapDomain e.symm I) f := rfl

lemma supNorm_rename {σ τ : Type} (e : σ ≃ τ) (f : MvPowerSeries σ P) : Desingularization.NonarchimedeanAnalysis.supNorm (rename e f) = Desingularization.NonarchimedeanAnalysis.supNorm f := by
  unfold Desingularization.NonarchimedeanAnalysis.supNorm
  simp only [coeff_rename]
  exact (Finsupp.domCongr e.symm).toEquiv.iSup_comp (g := fun J => ‖coeff J f‖)

lemma isBounded_rename {σ τ : Type} (e : σ ≃ τ) {f : MvPowerSeries σ P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (rename e f) := by
  obtain ⟨C, hC⟩ := hf; exact ⟨C, fun I => by rw [coeff_rename]; exact hC _⟩

lemma eval_rename {σ τ : Type} (e : σ ≃ τ) (f : MvPowerSeries σ P) (w : τ → P) :
    Desingularization.NonarchimedeanAnalysis.evalTsum w (rename e f) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => w (e m)) f := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, ← (Finsupp.domCongr e).toEquiv.tsum_eq]
  congr 1; funext J
  show coeff (Finsupp.equivMapDomain e.symm (Finsupp.equivMapDomain e J)) f *
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval w (Finsupp.equivMapDomain e J) = coeff J f * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (fun m => w (e m)) J
  rw [← Finsupp.equivMapDomain_trans, Equiv.self_trans_symm, Finsupp.equivMapDomain_refl]
  unfold Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval; rw [Finsupp.prod_equivMapDomain]

theorem supNorm_le_of_forall_norm_eval_le {k : Type u} [Field k] [Algebra k P] [IsUltrametricDist P] (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P)
    {σ : Type} [Fintype σ] {f : MvPowerSeries σ P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) {W : ℝ}
    (hW : ∀ w : σ → P, (∀ m, ‖w m‖ < 1) → ‖Desingularization.NonarchimedeanAnalysis.evalTsum w f‖ ≤ W) : Desingularization.NonarchimedeanAnalysis.supNorm f ≤ W := by
  set e := Fintype.equivFin σ
  by_contra hlt; push Not at hlt
  rw [← supNorm_rename e f] at hlt
  obtain ⟨a, ha, hgt⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_norm_evalTsum_of_isLargeValuedField hP (isBounded_rename e hf) hlt
  rw [eval_rename] at hgt
  exact absurd (hW _ (fun m => ha (e m))) (not_le.2 hgt)

end
end Desingularization.SemistableReduction.AnalyticFrames.ModelPointsCorrespondence
