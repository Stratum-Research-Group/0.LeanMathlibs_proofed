import Desingularization.SemistableReduction.InitialFrames.CompletedLevelField
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.BasisSpanApproximation
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n}
  {κ : DiscQuotientKind} [CharP k p] [Fact p.Prime] {Y : LevelData p η t j hj κ}

omit [CharP k p] in
lemma norm_ambientCoords_le_one (m : Fin n ⊕ Fin 0) : ‖(Y.T.ε m : P)‖ ≤ 1 :=
  (Y.T.opbK.2 0 (fun _ => ⟨0, (Fact.out : p.Prime).pos⟩)).2 m

omit [CharP k p] [Fact p.Prime] [IsUltrametricDist P] in
lemma map_extendVars {Q : Type u} [NormedField Q] (i : P →+* Q) (W : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    map i (extendVars hj W) = subst (fun m => (X (Fin.castLE hj m) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q)) (map i W) := by
  rw [extendVars, map_subst (Desingularization.SemistableReduction.AnalyticFrames.PointwiseOrthonormalFrame.hasSubst_X_castLE hj)]
  congr 1; funext m; simp [map_X]

lemma evalAt_levelSeries_eq_zero (hTP : TaylorPoints.{u} k p) (hM : ∀ h : Y.S.M, η h ∈ Y.KKj) (E : BigIsometricExtension k P) [CompleteSpace E.Q]
    {a : Fin j → E.Q} (ha : ∀ m, ‖a m‖ < 1) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hψ : ∀ y, ‖taylorEvalHom Y E ha y - E.i y‖ ≤ ρ * ‖y‖) (g : E.Q ≃ₐ[k] E.Q)
    (hg : ∀ y : Y.KKj, g (E.i y) = taylorEvalHom Y E ha y) (hu : ∀ l, g (E.i (Y.T.u l : P)) = E.i (Y.T.u l : P))
    (m : Fin j) : Desingularization.NonarchimedeanAnalysis.evalTsum a (map (E.i : P →+* E.Q) (Y.w m)) = 0 := by
  have hq : p ^ Y.S.a ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  set C' := ρ ^ (1 / ((p ^ Y.S.a : ℕ) : ℝ)) with hC'
  have hC'0 : 0 ≤ C' := rpow_one_div_nonneg hρ0
  have hC'1 : C' < 1 := rpow_one_div_lt_one hq hρ0 hρ1
  have hgK : ∀ x ∈ Y.T.KK, ‖g (E.i x) - E.i x‖ ≤ C' * ‖x‖ := fun x hx =>
    norm_algEquiv_sub_le_rpow_mul_of_mem_ambientField hM E (taylorEvalHom Y E ha) hρ0 hψ g hg hx
  let _ : LinearOrder (Fin n ⊕ Fin 0) := LinearOrder.lift' finSumFinEquiv finSumFinEquiv.injective
  let φ : Y.T.KK →+* E.Q := ((g : E.Q →+* E.Q).comp (E.i : P →+* E.Q)).comp Y.T.KK.subtype
  have hφ : ∀ x, ‖φ x - E.i x‖ ≤ C' * ‖x‖ := fun x => hgK x x.2
  have hTay := (hTP K P η n 0 j Y.T.toTangentSetting Y.T.big E).2 φ C' hC'1 hφ
  set b : Fin n ⊕ Fin 0 → E.Q := fun m => φ (Y.T.ε m) - E.i (Y.T.ε m) with hbdef
  have hb : ∀ m, ‖b m‖ < 1 := fun m =>
    (hφ _).trans_lt (lt_of_le_of_lt (mul_le_of_le_one_right hC'0 (norm_ambientCoords_le_one m)) hC'1)
  have hbddT : ∀ x : Y.T.KK, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map (E.i : P →+* E.Q) (Y.T.taylor x)) := fun x =>
    ⟨‖x‖, fun I => by rw [coeff_map]; exact (E.iso _).trans_le (Y.T.norm_coeff_taylor_le x I)⟩
  have hcs : HasSubst Y.c := hasSubst_of_constantCoeff_zero fun m => (Y.c_int m).2
  have hεKK : ∀ l, (Y.εj l : P) ∈ Y.T.KK := fun l => by
    rw [Y.KK_eq]; exact (le_sup_left : Y.KKj ≤ _) (Y.εj l).2
  have hcl : ∀ l, Desingularization.NonarchimedeanAnalysis.evalTsum b (map (E.i : P →+* E.Q) (Y.c l)) = extendByZero n a l := by
    intro l
    have e1 : Y.c l = Y.T.taylor ⟨_, hεKK l⟩ - C (Y.εj l : P) := by
      rw [Y.taylor_eq_subst_coordSeries (Y.εj l) (hεKK l), Y.tayj_ε, subst_add hcs, subst_C, subst_X hcs]; ring
    rw [e1, map_sub, map_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hb (hbddT _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, ← hTay]
    show g (E.i (Y.εj l)) - E.i (Y.εj l) = _
    rw [hg, taylorEvalHom_completedCoord]; ring
  have e2 : Desingularization.NonarchimedeanAnalysis.evalTsum b (map (E.i : P →+* E.Q) (Y.T.st m)) = 0 := by
    rw [Y.T.st_eq, map_sub, map_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hb (hbddT _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, ← hTay]
    show g (E.i (Y.T.u m : P)) - E.i (Y.T.u m : P) = 0
    rw [hu, sub_self]
  have hwq := Y.st.quot.1 m
  have hupb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map (E.i : P →+* E.Q) (extendVars hj (Y.w m))) := ⟨1, fun I => by
    rw [coeff_map]
    exact (E.iso _).trans_le (Desingularization.SemistableReduction.AnalyticFrames.PointwiseOrthonormalFrame.norm_coeff_extendVars_le hj _ I 1 zero_le_one hwq.1)⟩
  rw [Y.w_eq, map_subst hcs, ShiftedMonomials.evalAt_subst (fun l => by rw [constantCoeff_map, (Y.c_int l).2, map_zero])
    (fun l I => by rw [coeff_map]; exact (E.iso _).trans_le ((Y.c_int l).1 I)) hb hupb] at e2
  have hf : (fun l => Desingularization.NonarchimedeanAnalysis.evalTsum b (map (E.i : P →+* E.Q) (Y.c l))) = extendByZero n a := funext hcl
  rw [hf, map_extendVars, ShiftedMonomials.evalAt_subst (fun l => constantCoeff_X _)
    (fun l I => by rw [coeff_X]; split_ifs <;> simp) (norm_extendByZero_lt_one E ha)
    ⟨1, fun I => by rw [coeff_map]; exact (E.iso _).trans_le (hwq.1 I)⟩] at e2
  simpa [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X, extendByZero_castLE] using e2

theorem exists_root_levelSeries_and_algEquiv_eq_on_levelField (hTL : UniversalPolydiscs.TowerProperties.{u} p) (hUU : UniversalPolydiscs.TaylorMapUniquenessDisplacement.{u} p) (hTP : TaylorPoints.{u} k p)
    (hM : ∀ h : Y.S.M, η h ∈ Y.KKj) (E : BigIsometricExtension k P) (σ : E.Q ≃ₐ[k] E.Q)
    (hσ : IsIsometryFixing (E.i '' Y.T.K') σ) :
    ∃ (a : Fin j → E.Q) (g : E.Q ≃ₐ[k] E.Q), Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a ∧ Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g ∧
      (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (map (E.i : P →+* E.Q) (Y.w m)) = 0) ∧
      (∀ x : Y.KKj, g (E.i x) = Desingularization.NonarchimedeanAnalysis.evalTsum (extendByZero n a) (map (E.i : P →+* E.Q) (Y.tayj x))) ∧
      ∀ x ∈ Y.Kj, g (E.i x) = σ (E.i x) := by
  have := completeSpace_of_sphericallyComplete E.big.sph
  obtain ⟨D⟩ := nonempty_quotientTowerData hTL Y
  have ha := norm_levelCoordDisplacement_lt_one D E σ hσ
  have hψ := norm_taylorEvalHom_sub_le Y E ha (uniformConstant_nonneg D) (uniformConstant_lt_one D) (norm_levelCoordDisplacement_le_uniformConstant D E σ hσ)
  have hKj : ∀ x (hx : x ∈ Y.Kj), taylorEvalHom Y E ha ⟨x, Y.Kj_le hx⟩ = σ (E.i x) := fun x hx =>
    taylorEvalHom_eq_of_mem_levelField D E σ hσ hUU hx
  have hk : ∀ (c : k) (hc : algebraMap k P c ∈ Y.KKj), taylorEvalHom Y E ha ⟨_, hc⟩ = algebraMap k E.Q c := by
    intro c hc
    have h1 : algebraMap k P c ∈ Y.Kj := by
      rw [Y.Kj_eq]; exact (le_sup_left : Y.T.K' ≤ _) (Y.T.le₁ (Y.T.P₀_k c))
    exact (hKj _ h1).trans (by rw [E.i.commutes, AlgEquiv.commutes])
  obtain ⟨g, hgG, hg⟩ := exists_algEquiv_eq_of_norm_sub_le E (taylorEvalHom Y E ha) (uniformConstant_lt_one D) hψ hk
  have hgKj : ∀ x ∈ Y.Kj, g (E.i x) = σ (E.i x) := fun x hx =>
    (hg ⟨x, Y.Kj_le hx⟩).trans (hKj x hx)
  have hu : ∀ l, g (E.i (Y.T.u l : P)) = E.i (Y.T.u l : P) := fun l => by
    have h1 : (Y.T.u l : P) ∈ Y.Kj := by rw [Y.Kj_eq]; exact (le_sup_left : Y.T.K' ≤ _) (Y.T.u l).2
    rw [hgKj _ h1]; exact hσ.2 _ ⟨_, (Y.T.u l).2, rfl⟩
  exact ⟨levelCoordDisplacement (Y := Y) E σ, g, ha, hgG, evalAt_levelSeries_eq_zero hTP hM E ha (uniformConstant_nonneg D) (uniformConstant_lt_one D) hψ g hg hu, hg,
    hgKj⟩

end

lemma evalAt_zero {σ : Type} {P : Type u} [NormedField P] (f : MvPowerSeries σ P) :
    Desingularization.NonarchimedeanAnalysis.evalTsum (0 : σ → P) f = constantCoeff f := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, tsum_eq_single 0]
  · simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_zero]
  · intro I hI
    obtain ⟨m, hm⟩ : ∃ m, I m ≠ 0 := by
      by_contra h; push Not at h; exact hI (Finsupp.ext h)
    have : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (0 : σ → P) I = 0 := by
      unfold Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval Finsupp.prod
      exact Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hm) (by simp [hm])
    rw [this, mul_zero]

end Desingularization.SemistableReduction.AffinoidFrames.BasisSpanApproximation
