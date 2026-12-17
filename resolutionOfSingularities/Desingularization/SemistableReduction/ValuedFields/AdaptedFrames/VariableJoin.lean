import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.BlockNorm
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BlockJoin
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence

section
variable {k P : Type u} [Field k] [NormedField P] [Algebra k P] [IsUltrametricDist P] [CompleteSpace P]
  {σ : Type} [LinearOrder σ] [Finite σ]

lemma continuous_of_algEquiv (g : P ≃ₐ[k] P) (hg : ∀ x, ‖g x‖ = ‖x‖) : Continuous g :=
  (AddMonoidHomClass.isometry_of_norm g hg).continuous

omit [IsUltrametricDist P] [CompleteSpace P] [LinearOrder σ] [Finite σ] in
lemma monomial_map (g : P ≃ₐ[k] P) (a : σ → P) (I : σ →₀ ℕ) :
    g (SeriesComposition.monomial a I) = SeriesComposition.monomial (fun m => g (a m)) I := by
  simp [SeriesComposition.monomial, Finsupp.prod, map_prod, map_pow]

lemma evalAt_section (g : P ≃ₐ[k] P) (hg : ∀ x, ‖g x‖ = ‖x‖) {a : σ → P} (ha : ∀ m, ‖a m‖ < 1)
    {f : MvPowerSeries σ P} (hf : IsBounded f) :
    g (evalAt a f) = evalAt (fun m => g (a m)) (map (g : P →+* P) f) := by
  rw [SeriesComposition.eval_eq_tsum, SeriesComposition.eval_eq_tsum, (SeriesComposition.summable_eval ha hf).map_tsum g (continuous_of_algEquiv g hg)]
  congr 1; funext I
  rw [map_mul, monomial_map, coeff_map]; rfl

end

section
variable {P : Type u} [NormedField P] {n j : ℕ}

lemma monomial_mapCoeffs (hj : j ≤ n) (b : Fin n → P) (d : Fin j →₀ ℕ) :
    SeriesComposition.monomial b (Finsupp.mapDomain (Fin.castLE hj) d) = SeriesComposition.monomial (fun m => b (Fin.castLE hj m)) d := by
  unfold SeriesComposition.monomial
  exact Finsupp.prod_mapDomain_index_inj (castLE_injective hj)

lemma monomial_mapVariables (b : Fin n → P) (e : valuationVector n j →₀ ℕ) :
    SeriesComposition.monomial b (Finsupp.mapDomain Subtype.val e) = SeriesComposition.monomial (fun v : valuationVector n j => b v.1) e := by
  unfold SeriesComposition.monomial
  exact Finsupp.prod_mapDomain_index_inj Subtype.val_injective

lemma evalAt_lift (hj : j ≤ n) (b : Fin n → P) (f : series j P) :
    evalAt b (chartLift hj f) = evalAt (fun m => b (Fin.castLE hj m)) f := by
  classical
  rw [SeriesComposition.eval_eq_tsum, SeriesComposition.eval_eq_tsum]
  have hs : Function.support (fun I => coeff I (chartLift hj f) * SeriesComposition.monomial b I) ⊆
      Set.range (Finsupp.mapDomain (Fin.castLE hj) : (Fin j →₀ ℕ) → (Fin n →₀ ℕ)) := by
    intro I hI
    by_cases hr : MemSubring j I
    · exact ⟨Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence.restrict hj I, map_restrict hj hr⟩
    · exfalso; apply hI; simp only; rw [coeff_lift, if_neg hr, zero_mul]
  rw [← (Finsupp.mapDomain_injective (castLE_injective hj)).tsum_eq hs]
  congr 1; funext d; rw [coeff_lift_map, monomial_mapCoeffs]

noncomputable def join (hj : j ≤ n) (y : Fin j → P) (w : valuationVector n j → P) : Fin n → P :=
  fun i => if h : (i : ℕ) < j then y ⟨i, h⟩ else w ⟨i, not_lt.1 h⟩

lemma join_castLE (hj : j ≤ n) (y : Fin j → P) (w : valuationVector n j → P) (m : Fin j) :
    join hj y w (Fin.castLE hj m) = y m := by
  simp [join, m.2]

lemma join_variables (hj : j ≤ n) (y : Fin j → P) (w : valuationVector n j → P) (v : valuationVector n j) :
    join hj y w v.1 = w v := by
  have : ¬ ((v.1 : ℕ) < j) := not_lt.2 v.2
  simp [join, this]

lemma join_self (hj : j ≤ n) (c : Fin n → P) :
    join hj (fun m => c (Fin.castLE hj m)) (fun v => c v.1) = c := by
  funext i
  by_cases h : (i : ℕ) < j
  · simp only [join, dif_pos h]; rfl
  · simp only [join, dif_neg h]

lemma mem_domain_join (hj : j ≤ n) {y : Fin j → P} (hy : IsInDomain y) {w : valuationVector n j → P} (hw : ∀ v, ‖w v‖ < 1) :
    ∀ i, ‖join hj y w i‖ < 1 := by
  intro i
  by_cases h : (i : ℕ) < j
  · simp only [join, dif_pos h]; exact hy _
  · simp only [join, dif_neg h]; exact hw _

lemma monomial_join (hj : j ≤ n) (y : Fin j → P) (w : valuationVector n j → P) (I : Fin n →₀ ℕ) :
    SeriesComposition.monomial (join hj y w) I = SeriesComposition.monomial y (Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence.restrict hj I) * SeriesComposition.monomial w (restrictValuation I) := by
  conv_lhs => rw [← split_eq hj I]
  rw [SeriesComposition.monomial_add, monomial_mapCoeffs, monomial_mapVariables]
  congr 2
  · funext m; exact join_castLE hj y w m
  · funext v; exact join_variables hj y w v

lemma restrict_split (hj : j ≤ n) (d : Fin j →₀ ℕ) (e : valuationVector n j →₀ ℕ) :
    Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence.restrict hj (Finsupp.mapDomain (Fin.castLE hj) d + Finsupp.mapDomain Subtype.val e) = d := by
  ext m; rw [restrict_apply, Finsupp.add_apply, mapBlock_castLE, mapVector_castLE, add_zero]

lemma restrictVariables_split (hj : j ≤ n) (d : Fin j →₀ ℕ) (e : valuationVector n j →₀ ℕ) :
    restrictValuation (Finsupp.mapDomain (Fin.castLE hj) d + Finsupp.mapDomain Subtype.val e) = e := by
  ext v; rw [restrictVector_apply, Finsupp.add_apply, mapBlock_variable, mapVector_variable, zero_add]

noncomputable def splitEquiv (hj : j ≤ n) : (Fin n →₀ ℕ) ≃ (valuationVector n j →₀ ℕ) × (Fin j →₀ ℕ) where
  toFun I := (restrictValuation I, Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence.restrict hj I)
  invFun q := Finsupp.mapDomain (Fin.castLE hj) q.2 + Finsupp.mapDomain Subtype.val q.1
  left_inv I := split_eq hj I
  right_inv q := by ext1 <;> simp [restrict_split, restrictVariables_split]

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {n j : ℕ}

theorem evalAt_fiber (hj : j ≤ n) {y : Fin j → P} (hy : IsInDomain y) {w : valuationVector n j → P} (hw : ∀ v, ‖w v‖ < 1)
    {F : series n P} (hF : IsBounded F) : evalAt w (fiberAt hj y F) = evalAt (join hj y w) F := by
  set E := splitEquiv hj
  set T : (valuationVector n j →₀ ℕ) × (Fin j →₀ ℕ) → P :=
    fun q => coeff q.2 (coordinateValuation hj F q.1) * SeriesComposition.monomial y q.2 * SeriesComposition.monomial w q.1 with hTdef
  have hT : ∀ q, coeff (E.symm q) F * SeriesComposition.monomial (join hj y w) (E.symm q) = T q := by
    rintro ⟨e, d⟩
    simp only [hTdef, E, splitEquiv, Equiv.coe_fn_symm_mk, monomial_join, restrict_split, restrictVariables_split, coeff_coeffSeq]
    ring
  have hsum : Summable T := by
    have h0 := SeriesComposition.summable_eval (mem_domain_join hj hy hw) hF
    have h1 := (E.symm.summable_iff).2 h0
    have : ((fun I => coeff I F * SeriesComposition.monomial (join hj y w) I) ∘ E.symm) = T := funext hT
    rwa [this] at h1
  have hsl : ∀ e, Summable fun d => T (e, d) := fun e =>
    (SeriesComposition.summable_eval hy (hasBoundedCoeffs_coeffSeq hj hF e)).mul_right (SeriesComposition.monomial w e)
  rw [SeriesComposition.eval_eq_tsum (join hj y w), ← E.symm.tsum_eq, funext hT, hsum.tsum_prod' hsl,
    SeriesComposition.eval_eq_tsum]
  congr 1; funext e
  rw [coeff_fiberAt, SeriesComposition.eval_eq_tsum, ← tsum_mul_right]

end

section
variable {P : Type u} [NormedField P]

noncomputable def rename {σ τ : Type} (e : σ ≃ τ) (f : MvPowerSeries σ P) : MvPowerSeries τ P :=
  fun I => coeff (Finsupp.equivMapDomain e.symm I) f

lemma coeff_rename {σ τ : Type} (e : σ ≃ τ) (f : MvPowerSeries σ P) (I : τ →₀ ℕ) :
    coeff I (rename e f) = coeff (Finsupp.equivMapDomain e.symm I) f := rfl

lemma supNorm_rename {σ τ : Type} (e : σ ≃ τ) (f : MvPowerSeries σ P) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (rename e f) = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm f := by
  unfold Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm
  simp only [coeff_rename]
  exact (Finsupp.domCongr e.symm).toEquiv.iSup_comp (g := fun J => ‖coeff J f‖)

lemma isBounded_rename {σ τ : Type} (e : σ ≃ τ) {f : MvPowerSeries σ P} (hf : IsBounded f) : IsBounded (rename e f) := by
  obtain ⟨C, hC⟩ := hf; exact ⟨C, fun I => by rw [coeff_rename]; exact hC _⟩

lemma evalAt_rename {σ τ : Type} (e : σ ≃ τ) (f : MvPowerSeries σ P) (w : τ → P) :
    evalAt w (rename e f) = evalAt (fun m => w (e m)) f := by
  rw [SeriesComposition.eval_eq_tsum, SeriesComposition.eval_eq_tsum, ← (Finsupp.domCongr e).toEquiv.tsum_eq]
  congr 1; funext J
  show coeff (Finsupp.equivMapDomain e.symm (Finsupp.equivMapDomain e J)) f *
    SeriesComposition.monomial w (Finsupp.equivMapDomain e J) = coeff J f * SeriesComposition.monomial (fun m => w (e m)) J
  rw [← Finsupp.equivMapDomain_trans, Equiv.self_trans_symm, Finsupp.equivMapDomain_refl]
  unfold SeriesComposition.monomial; rw [Finsupp.prod_equivMapDomain]

theorem supNorm_le_of_forall_evalAt {k : Type u} [Field k] [Algebra k P] [IsUltrametricDist P] (hP : LargeAction k P)
    {σ : Type} [Fintype σ] {f : MvPowerSeries σ P} (hf : IsBounded f) {W : ℝ}
    (hW : ∀ w : σ → P, (∀ m, ‖w m‖ < 1) → ‖evalAt w f‖ ≤ W) : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm f ≤ W := by
  set e := Fintype.equivFin σ
  by_contra hlt; push Not at hlt
  rw [← supNorm_rename e f] at hlt
  obtain ⟨a, ha, hgt⟩ := SeriesComposition.exists_point_gt_of_large hP (isBounded_rename e hf) hlt
  rw [evalAt_rename] at hgt
  exact absurd (hW _ (fun m => ha (e m))) (not_le.2 hgt)

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BlockJoin
