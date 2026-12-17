import Desingularization.SemistableReduction.InitialFrames.JacobianSubstitution
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.TensorLiftHulls

section
variable {Q : Type u} [NormedField Q] {n j : ℕ}

lemma fiberAt_zero (hj : j ≤ n) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q) : restrictFiberAt hj (0 : Fin j → Q) f = restrictToFrameVariables (j := j) f := by
  classical
  ext I
  show Desingularization.NonarchimedeanAnalysis.evalTsum 0 (frameCoeff hj f I) = coeff (Finsupp.mapDomain Subtype.val I) f
  unfold Desingularization.NonarchimedeanAnalysis.evalTsum
  rw [tsum_eq_single 0]
  · rw [Finsupp.prod_zero_index, mul_one]
    show coeff (Finsupp.mapDomain (Fin.castLE hj) 0 + Finsupp.mapDomain Subtype.val I) f = _
    rw [Finsupp.mapDomain_zero, zero_add]
  · intro I' hI'
    obtain ⟨m, hm⟩ : ∃ m, m ∈ I'.support := by
      by_contra h; push Not at h; exact hI' (Finsupp.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem h))
    rw [Finsupp.prod, Finset.prod_eq_zero hm (by simp [zero_pow (Finsupp.mem_support_iff.1 hm)]),
      mul_zero]

lemma restrictFiber_map {R S : Type u} [CommRing R] [CommRing S] (i : R →+* S) (f : MvPowerSeries (Fin n) R) :
    restrictToFrameVariables (j := j) (MvPowerSeries.map i f) = MvPowerSeries.map i (restrictToFrameVariables (j := j) f) := by
  ext I; rw [coeff_map]; exact coeff_map i _ f

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n} {κ : DiscQuotientKind}

noncomputable def liftedCoords (Y : LevelData p η t j hj κ) : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P := fun l => subst Y.T.lift (Y.c l)

lemma hasSubst_originLift (Y : LevelData p η t j hj κ) : HasSubst Y.T.lift :=
  hasSubst_of_constantCoeff_zero fun a => (Y.T.lift_int a).2
lemma hasSubst_coordSeries (Y : LevelData p η t j hj κ) : HasSubst Y.c :=
  hasSubst_of_constantCoeff_zero fun m => (Y.c_int m).2

lemma constantCoeff_liftedCoords (Y : LevelData p η t j hj κ) (l : Fin n) : constantCoeff (liftedCoords Y l) = 0 :=
  constantCoeff_subst_eq_zero (hasSubst_originLift Y) (fun a => (Y.T.lift_int a).2) (Y.c_int l).2

lemma coeffsNormLeOne_liftedCoords (Y : LevelData p η t j hj κ) (l : Fin n) : CoeffsNormLeOne (liftedCoords Y l) := fun I =>
  Desingularization.PolydiscAutomorphisms.SubstitutionInverse.norm_coeff_subst_le_of_norm_coeff_le_one (fun a I => (Y.T.lift_int a).1 I) (fun a => (Y.T.lift_int a).2)
    zero_le_one (fun I => (Y.c_int l).1 I) I

lemma hasSubst_liftedCoords (Y : LevelData p η t j hj κ) : HasSubst (liftedCoords Y) :=
  hasSubst_of_constantCoeff_zero (constantCoeff_liftedCoords Y)

lemma expansion_eq_subst_liftedCoords (Y : LevelData p η t j hj κ)
    (htj : ∀ h : Y.S.M, ∃ hx : η h ∈ Y.KKj, Y.tayj ⟨η h, hx⟩ = Y.S.Φ h) (h : Y.S.M) :
    Y.T.H.ex ⟨h, trivial⟩ = subst (liftedCoords Y) (Y.S.Φ h) := by
  obtain ⟨hx, he⟩ := htj h
  rw [← Y.T.lift_L h, ← he]
  have := Y.taylor_eq_subst_coordSeries ⟨η h, hx⟩ (Y.T.L_le h)
  rw [show (⟨η (h : K), Y.T.L_le h⟩ : Y.T.KK) = ⟨((⟨η h, hx⟩ : Y.KKj) : P), Y.T.L_le h⟩ from rfl, this]
  exact subst_comp_subst_apply (hasSubst_coordSeries Y) (hasSubst_originLift Y) _

lemma liftedCoords_eq_zero_of_lt (Y : LevelData p η t j hj κ) (l : Fin n) (hl : (l : ℕ) < j) : liftedCoords Y l = 0 := by
  have hX : HasSubst (fun m : Fin j => (X (Fin.castLE hj m) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)) :=
    hasSubst_of_constantCoeff_zero fun m => by simp
  have hz := eq_zero_of_subst_eq_zero_of_jacobian_ne_zero (w := Y.w) (fun i => (Y.st.quot.1 i).2) Y.st.quot.2.1.1
    (ρ := fun b : Fin j => liftedCoords Y (Fin.castLE hj b)) (fun b => constantCoeff_liftedCoords Y _) (fun i => by
      have h1 := Y.T.lift_st i
      rw [Y.w_eq i, subst_comp_subst_apply (hasSubst_coordSeries Y) (hasSubst_originLift Y)] at h1
      change subst (liftedCoords Y) (subst (fun m : Fin j => (X (Fin.castLE hj m) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)) (Y.w i)) = 0 at h1
      rw [subst_comp_subst_apply hX (hasSubst_liftedCoords Y)] at h1
      simpa only [subst_X (hasSubst_liftedCoords Y)] using h1)
  have := congrFun hz ⟨l, hl⟩
  simpa using this

lemma expansion_eq_subst_restrictFiber (Y : LevelData p η t j hj κ)
    (htj : ∀ h : Y.S.M, ∃ hx : η h ∈ Y.KKj, Y.tayj ⟨η h, hx⟩ = Y.S.Φ h) (h : Y.S.M) :
    Y.T.H.ex ⟨h, trivial⟩ = subst (fun v : Desingularization.NonarchimedeanAnalysis.FrameIndex n j => liftedCoords Y v.1) (restrictToFrameVariables (j := j) (Y.S.Φ h)) :=
  (expansion_eq_subst_liftedCoords Y htj h).trans (subst_eq_subst_restrictFiber _ (constantCoeff_liftedCoords Y) (liftedCoords_eq_zero_of_lt Y) _)

lemma norm_coeff_restrictFiber_embedding_le (Y : LevelData p η t j hj κ) (h : Y.S.M) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    ‖coeff I (restrictToFrameVariables (j := j) (Y.S.Φ h))‖ ≤ ‖η h‖ :=
  Y.S.vc.contr h _

theorem supNorm_hull_le_supNorm_restrictFiber (Y : LevelData p η t j hj κ)
    (htj : ∀ h : Y.S.M, ∃ hx : η h ∈ Y.KKj, Y.tayj ⟨η h, hx⟩ = Y.S.Φ h) (E : BigIsometricExtension k P) {r : ℕ}
    (c : Fin r → E.Q) (h : Fin r → Y.S.M) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ s, c s • MvPowerSeries.map (E.i : P →+* E.Q) (restrictToFrameVariables (j := j) (Y.S.Φ (h s)))) ∧
    Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • MvPowerSeries.map (E.i : P →+* E.Q) (Y.T.H.ex ⟨h s, trivial⟩)) ≤
      Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • MvPowerSeries.map (E.i : P →+* E.Q) (restrictToFrameVariables (j := j) (Y.S.Φ (h s)))) := by
  classical
  have hiso : ∀ x, ‖(E.i : P →+* E.Q) x‖ = ‖x‖ := fun x => E.iso x
  set a : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) E.Q := fun v => MvPowerSeries.map (E.i : P →+* E.Q) (liftedCoords Y v.1) with ha
  have ha0 : ∀ v, constantCoeff (a v) = 0 := fun v => by
    simp [ha, ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_liftedCoords]
  have ha1 : ∀ v, CoeffsNormLeOne (a v) := fun v I => by
    simp only [ha, coeff_map]; rw [hiso]; exact coeffsNormLeOne_liftedCoords Y _ I
  have hs : HasSubst a := hasSubst_of_constantCoeff_zero ha0
  have hρv : HasSubst (fun v : Desingularization.NonarchimedeanAnalysis.FrameIndex n j => liftedCoords Y v.1) := hasSubst_of_constantCoeff_zero fun v => constantCoeff_liftedCoords Y _
  have heq : (∑ s, c s • MvPowerSeries.map (E.i : P →+* E.Q) (Y.T.H.ex ⟨h s, trivial⟩)) =
      subst a (∑ s, c s • MvPowerSeries.map (E.i : P →+* E.Q) (restrictToFrameVariables (j := j) (Y.S.Φ (h s)))) := by
    rw [← coe_substAlgHom hs, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smul, coe_substAlgHom hs, expansion_eq_subst_restrictFiber Y htj, map_subst hρv]
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ s, c s • MvPowerSeries.map (E.i : P →+* E.Q) (restrictToFrameVariables (j := j) (Y.S.Φ (h s)))) := by
    refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun s _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ ⟨‖η (h s)‖, fun I => ?_⟩
    rw [coeff_map, hiso]; exact norm_coeff_restrictFiber_embedding_le Y _ I
  refine ⟨hb, ?_⟩
  rw [heq]
  exact (isBounded_subst_and_supN_le ha1 ha0 hb).2

end
end Desingularization.SemistableReduction.AffinoidFrames.TensorLiftHulls
