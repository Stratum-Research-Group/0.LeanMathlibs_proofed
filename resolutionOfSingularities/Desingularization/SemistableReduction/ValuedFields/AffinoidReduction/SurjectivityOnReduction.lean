import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.RadicalSurjectivity
import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.Hulls
open scoped NNReal
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.TowerInversion Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.RenameSurjectivity

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

lemma RenameSurjectivity.lift_eq_rename {n j : ℕ} {P : Type u} [NormedField P] (hj : j ≤ n) (f : series j P) :
    chartLift hj f = reindex (Fin.castLE hj) f := rfl

lemma RenameSurjectivity.isIntegral_map_ringEquiv {n : ℕ} {E F : Type u} [NormedField E] [NormedField F] (φ : E →+* F)
    (hφ : ∀ x, ‖φ x‖ = ‖x‖) {f : series n E} (hf : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral f ∧ constantCoeff f = 0) :
    Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (map φ f) ∧ constantCoeff (map φ f) = 0 := by
  refine ⟨isIntegral_map φ (fun x hx => by rw [hφ]; exact hx) hf.1, ?_⟩
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hf.2,
    map_zero]

lemma RenameSurjectivity.hasBoundedCoeffs_map_ringEquiv {σ : Type} {E F : Type u} [NormedField E] [NormedField F] (φ : E →+* F)
    (hφ : ∀ x, ‖φ x‖ = ‖x‖) {f : MvPowerSeries σ E} (hf : IsBounded f) : IsBounded (map φ f) := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨C, fun I => ?_⟩
  rw [coeff_map, hφ]
  exact hC I

theorem surjective_on_reduction {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]
    (hTL : HullDynamics.towerOfExtensions.{u} p) : surjectiveLayer k p := by
  intro K P _ _ _ _ _ v ι n t s j hj S κ w β _ _ _ _ _ hSt E L Y
  obtain ⟨r, hr⟩ := hSt.tow
  have hYw := Y.tow r hr
  have : CharP E.Q p := charP_of_injective_algebraMap (algebraMap k E.Q).injective p
  have : CompleteSpace E.Q := completeSpace_of_sphericallyComplete E.big.sph
  have hM : HullDynamics.IsMaximallyComplete E.Q := ⟨E.big.ac, E.big.sph, E.big.onto⟩
  have hL := hTL j E.Q hM r Y.w hYw
  have hwI : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (Y.w m) ∧ constantCoeff (Y.w m) = 0 := hL.1.1
  obtain ⟨c', hR, hc⟩ := Y.c_rad
  have hcI : ∀ m, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (c' m) ∧ constantCoeff (c' m) = 0 :=
    fun m => ⟨fun I => (hR.1.1 m).1 I, (hR.1.1 m).2⟩
  have hsc' : HasSubst c' := hasSubst_of_constantCoeff_zero fun m => (hcI m).2
  have hsU := hasSubst_rename (P := E.Q) (Fin.castLE hj)
  have hsL := hasSubst_rename (P := E.Q) (σ := Fin n) (τ := Fin n ⊕ Fin 0) Sum.inl
  have hsw : HasSubst Y.w := hasSubst_of_constantCoeff_zero fun m => (hwI m).2
  have hst : ∀ i, Y.st' i = reindex Sum.inl (subst c' (chartLift hj (Y.w i))) := by
    intro i
    rw [Y.w_eq i]
    unfold reindex
    rw [subst_comp_subst_apply hsc' hsL]
    congr 1
    funext m
    rw [hc m]
  have hcA : IsAdmissible 0 c' := fun m => ⟨(hcI m).1, by rw [(hcI m).2, norm_zero]⟩
  refine ⟨fun g hg => ?_, fun E' z hz => ?_⟩
  · have e1 : subst Y.st' g = reindex Sum.inl (subst c' (chartLift hj (subst Y.w g))) := by
      have hA : HasSubst (fun i => chartLift hj (Y.w i)) := hasSubst_of_constantCoeff_zero fun i =>
        constantCoeff_subst_eq_zero hsU (fun s => constantCoeff_X _) (hwI i).2
      have hB : HasSubst (fun i => subst c' (chartLift hj (Y.w i))) :=
        hasSubst_of_constantCoeff_zero fun i =>
          constantCoeff_subst_eq_zero hsc' (fun m => (hcI m).2)
            (constantCoeff_subst_eq_zero hsU (fun s => constantCoeff_X _) (hwI i).2)
      have s1 : chartLift hj (subst Y.w g) = subst (fun i => chartLift hj (Y.w i)) g :=
        subst_comp_subst_apply hsw hsU g
      have s2 : subst c' (subst (fun i => chartLift hj (Y.w i)) g) =
          subst (fun i => subst c' (chartLift hj (Y.w i))) g :=
        subst_comp_subst_apply hA hsc' g
      have s3 : reindex Sum.inl (subst (fun i => subst c' (chartLift hj (Y.w i))) g) =
          subst (fun i => reindex (τ := Fin n ⊕ Fin 0) Sum.inl (subst c' (chartLift hj (Y.w i)))) g :=
        subst_comp_subst_apply hB hsL g
      rw [funext hst, s1, s2, s3]
    obtain ⟨hgb, hgs⟩ := hL.2.1 g hg
    have hub := AnalyticFrame.DeckTransformationExistence.hasBoundedCoeffs_lift hj hgb
    have hcb : IsBounded (subst c' (chartLift hj (subst Y.w g))) := by
      rw [← comp_eq_subst (fun m => (hcI m).2)]
      exact hasBoundedCoeffs_comp hcA le_rfl zero_le_one hub
    have hcs : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (subst c' (chartLift hj (subst Y.w g))) = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (chartLift hj (subst Y.w g)) := by
      apply le_antisymm
      · rw [← comp_eq_subst (fun m => (hcI m).2)]
        exact supNorm_comp_le hcA le_rfl zero_le_one hub
      · refine supNorm_le (supNorm_nonneg _) fun I => ?_
        obtain ⟨I', hI'⟩ := hR.1.2 _ hub I
        exact hI'.trans (norm_coeff_le_supNorm hcb I')
    rw [e1, supNorm_rename Sum.inl_injective hcb, hcs, AnalyticFrame.DeckTransformationExistence.supNorm_lift hj hgb, hgs]
  · have : CharP E'.Q p := charP_of_injective_algebraMap (algebraMap k E'.Q).injective p
    have : CompleteSpace E'.Q := completeSpace_of_sphericallyComplete E'.big.sph
    set ι' : E.Q →+* E'.Q := (E'.i : E.Q →+* E'.Q)
    have hι' : ∀ x, ‖ι' x‖ = ‖x‖ := E'.iso
    have hc := (hL.2.2.2 E'.Q ι' hι').2.2 E'.big.ac z hz
    have hne : {a | IsInDomain a ∧ ∀ m, evalAt a (map ι' (Y.w m)) = z m}.Nonempty := by
      rw [← Set.encard_ne_zero, hc]
      exact_mod_cast pow_ne_zero r hp.out.ne_zero
    obtain ⟨b, hb, hbz⟩ := hne
    set b' : Fin n → E'.Q := fun m => if h : (m : ℕ) < j then b ⟨m, h⟩ else 0
    have hb' : IsInDomain b' := by
      intro m
      simp only [b']
      split_ifs
      · exact hb _
      · simp
    have hbb : (fun m : Fin j => b' (Fin.castLE hj m)) = b := by
      funext m
      simp [b', m.2]
    obtain ⟨a0, ha0, ha0e⟩ := surjective_of_radical E.big E'.big ι' hι' hR hb'
    refine ⟨Sum.elim a0 (fun x => x.elim0), ?_, fun i => ?_⟩
    · rintro (m | x)
      · exact ha0 m
      · exact x.elim0
    have hcF : ∀ l, Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames.IsIntegral (map ι' (c' l)) ∧ constantCoeff (map ι' (c' l)) = 0 := fun l =>
      isIntegral_map_ringEquiv ι' hι' (hcI l)
    have hwb : IsBounded (map ι' (chartLift hj (Y.w i))) :=
      hasBoundedCoeffs_map_ringEquiv ι' hι' (AnalyticFrame.DeckTransformationExistence.hasBoundedCoeffs_lift hj (hwI i).1.isBounded)
    rw [hst i, map_rename, eval_rename Sum.inl_injective]
    simp only [Sum.elim_inl]
    rw [map_subst hsc', eval_subst hcF ha0 hwb, funext ha0e, lift_eq_rename, map_rename,
      eval_rename (Fin.castLE_injective hj), hbb, hbz]

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
