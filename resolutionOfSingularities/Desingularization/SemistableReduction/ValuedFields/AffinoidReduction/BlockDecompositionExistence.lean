import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.AmbientMap
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.WeightedBlocks
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels Desingularization.SemistableReduction.RegularModels.HullDynamics Desingularization.SemistableReduction.RegularModels.UniversalSplitting.JacobianInverse

variable {k : Type u} [Field k] {p : ℕ}

theorem exists_block_decomposition (hVC : valuationCompatibleFiber k p) (hVol : fiberVolume k p) (hFH : fiberHom k)
    {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} (hj : j ≤ n) (S : ChartPredatum p η t j) (hP : LargeAction k P)
    (y : valuationVector n j → S.M)
    (hy : IsRelativelySeparating (⊥ : IntermediateField k S.M) (Sum.elim (fun m : basisSet n j => (⟨t m.1, S.base_mem m⟩ : S.M)) y))
    (a : Fin n → P) (g : P ≃ₐ[k] P) (ha : IsInDomain a) (hg : ∀ x, ‖g x‖ = ‖x‖)
    (hga : ∀ h : S.M, g (η h) = evalAt a (S.Φ h)) (r : ℕ) (c : Fin r → P) (h : Fin r → S.M) :
    blockBound S hj (fun m => a (Fin.castLE hj m)) (fun s => g (c s)) h = blockBound S hj 0 c h := by
  haveI : CompleteSpace P := SeriesComposition.completeSpace_of_sphericallyComplete hP.sph
  haveI := SeriesComposition.infinite_residueField_of_large hP
  have hR : IsRelativelySeparating (⊥ : IntermediateField k S.M) (baseTranslation S y) := by
    rw [translation_eq S y hj]; exact isSeparable_comp hy _
  have hF : IsFibration (⊥ : IntermediateField k S.M) (baseTranslation S y) (η.comp S.M.val) S.Φ :=
    (hVC S.M P n _ S.Φ S.vc).1 _ (isSeparableBasis_of_isSeparable hR)
  obtain ⟨g', τ, Ψa, -, hg'η, -, -, -, hΨa, hΨaF⟩ := (hFH S.M P n ⊥ (baseTranslation S y) _ S.Φ hP hR hF).2 a ha
  set Q1 : S.M →ₐ[k] P := (g : P →ₐ[k] P).comp (η.comp S.M.val) with hQ1
  have hQ : (g' : P →ₐ[k] P).comp (η.comp S.M.val) = Q1 := by
    ext x
    have e1 := hg'η x
    have e2 := hga x
    simp only [AlgHom.comp_apply] at e1
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Q1]
    exact e1.trans e2.symm
  rw [hQ] at hΨaF
  have hΦg : IsValuationCompatible p Q1 (ambientMap g S.Φ) := isCompatible_mapAlg g hg S.vc
  have hΨaVC : IsValuationCompatible p Q1 Ψa := (hVol S.M P n ⊥ (baseTranslation S y) Q1 Ψa hP hR hΨaF).2.2.2 rfl _ hΦg
  set b : basisSet n j → S.M := fun m => ⟨t m.1, S.base_mem m⟩ with hb
  have hS : ∀ m ∈ {m' : Fin n | (m' : ℕ) < j},
      SupportedIn {m' : Fin n | (m' : ℕ) < j} ((fun l => C (a l) + X l : Fin n → series n P) m) := by
    intro m hm
    exact AnalyticFrame.FiberCoefficients.add_mem_supported _ (AnalyticFrame.FiberCoefficients.C_mem_supported _ _) (AnalyticFrame.FiberCoefficients.X_mem_supported _ hm)
  obtain ⟨Ψ1, hΨ1, hΨ1F⟩ := (hVC S.M P n Q1 Ψa hΨaVC).2 j b y hy (fun m => by
    rw [hΨa]; exact dependsOnlyOn_comp hS (S.base m))
  obtain ⟨Ψ2, hΨ2, hΨ2F⟩ := (hVC S.M P n Q1 (ambientMap g S.Φ) hΦg).2 j b y hy (fun m => by
    rw [mapAlg_apply]; exact dependsOnlyOn_map g (S.base m))
  have hiso : iso (AlgHom.id k P) := fun x => rfl
  obtain ⟨τ1, hτ1, hτ1e⟩ := hΨ1F.univ P (AlgHom.id k P) hiso (valuationVector n j) Ψ2
    (by rw [AlgHom.id_comp]; exact hΨ2F.ctr)
  obtain ⟨τ2, hτ2, hτ2e⟩ := hΨ2F.univ P (AlgHom.id k P) hiso (valuationVector n j) Ψ1
    (by rw [AlgHom.id_comp]; exact hΨ1F.ctr)
  have hbd1 : ∀ s, IsBounded (Ψ1 (h s)) := fun s => ⟨_, hΨ1F.ctr.contr (h s)⟩
  have hbd2 : ∀ s, IsBounded (Ψ2 (h s)) := fun s => ⟨_, hΨ2F.ctr.contr (h s)⟩
  set B1 := ∑ s, g (c s) • Ψ1 (h s) with hB1d
  set B2 := ∑ s, g (c s) • Ψ2 (h s) with hB2d
  have hB1 : IsBounded B1 := SeriesComposition.hasBoundedCoeffs_sum _ _ fun s _ => SeriesComposition.hasBoundedCoeffs_smul _ (hbd1 s)
  have hB2 : IsBounded B2 := SeriesComposition.hasBoundedCoeffs_sum _ _ fun s _ => SeriesComposition.hasBoundedCoeffs_smul _ (hbd2 s)
  have e12 : B2 = subst τ1 B1 := by
    rw [hB1d, subst_sum_smul (hasSubst_of_constantCoeff_zero fun m => (hτ1 m).2)]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hτ1e, map_id_algHom]
  have e21 : B1 = subst τ2 B2 := by
    rw [hB2d, subst_sum_smul (hasSubst_of_constantCoeff_zero fun m => (hτ2 m).2)]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hτ2e, map_id_algHom]
  have l12 : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm B2 ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm B1 := by
    rw [e12]; exact supNorm_subst_le (fun m => (hτ1 m).2) (fun m => (hτ1 m).1) hB1
  have hSupNormLe : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm B1 ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm B2 := by
    rw [e21]; exact supNorm_subst_le (fun m => (hτ2 m).2) (fun m => (hτ2 m).1) hB2
  have eR : B2 = MvPowerSeries.map (g : P →+* P) (∑ s, c s • Desingularization.SemistableReduction.RegularModels.AdditiveCurves.fiber (j := j) (S.Φ (h s))) := by
    rw [hB2d, map_sum]; refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smul_gen, hΨ2, mapAlg_apply, AnalyticFrame.FiberCoefficients.fiber_map]
  set ab : Fin j → P := fun m => a (Fin.castLE hj m) with hab_def
  have hab : IsInDomain ab := fun m => ha _
  have hbdΦ : ∀ x : S.M, IsBounded (S.Φ x) := fun x => ⟨_, S.vc.contr x⟩
  set A := ∑ s, g (c s) • fiberAt hj ab (S.Φ (h s)) with hAd
  have hbdA : ∀ s, IsBounded (fiberAt hj ab (S.Φ (h s))) :=
    fun s => AnalyticFrame.DeckTransformationExistence.hasBoundedCoeffs_fiberAt hj hab (hbdΦ _)
  have hA : IsBounded A := SeriesComposition.hasBoundedCoeffs_sum _ _ fun s _ => SeriesComposition.hasBoundedCoeffs_smul _ (hbdA s)
  have evA : ∀ x : valuationVector n j → P, (∀ m, ‖x m‖ < 1) →
      evalAt x A = ∑ s, g (c s) * evalAt (point ab x) (S.Φ (h s)) := by
    intro x hx
    rw [hAd, evalAt_sum_smul hx _ _ hbdA]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [evalAt_fiberAt hj hab hx (hbdΦ _)]
  have h0 : IsInDomain (0 : Fin j → P) := fun m => by simp
  have evB : ∀ x : valuationVector n j → P, (∀ m, ‖x m‖ < 1) →
      evalAt x B1 = ∑ s, g (c s) * evalAt (point ab (fun v => a v.1 + x v)) (S.Φ (h s)) := by
    intro x hx
    rw [hB1d, evalAt_sum_smul hx _ _ hbd1]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hpt0 : IsInDomain (point (0 : Fin j → P) x) := fun m => by
      unfold point; split_ifs
      · simp
      · exact hx _
    rw [hΨ1, ← AnalyticFrame.FiberCoefficients.fiber_zero hj, evalAt_fiberAt hj h0 hx ⟨_, hΨaVC.contr (h s)⟩, hΨa,
      show (fun l => C (a l) + X l : Fin n → series n P) = SeriesComposition.recenter a from rfl,
      SeriesComposition.evalAt_recenter ha hpt0 (hbdΦ _)]
    congr 2
    funext m
    unfold point
    split_ifs with hm
    · simp [hab_def]
    · rfl
  have hsub : ∀ u w : P, ‖u‖ < 1 → ‖w‖ < 1 → ‖u - w‖ < 1 := fun u w hu hw => by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hu (by rwa [norm_neg]))
  have hadd : ∀ u w : P, ‖u‖ < 1 → ‖w‖ < 1 → ‖u + w‖ < 1 := fun u w hu hw =>
    (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hu hw)
  have lAB : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm A ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm B1 := by
    refine supNorm_le_of_points hP.onto hA hB1 fun x hx =>
      ⟨fun v => x v - a v.1, fun m => hsub _ _ (hx m) (ha _), ?_⟩
    rw [evA x hx, evB _ fun m => hsub _ _ (hx m) (ha _)]
    simp only [add_sub_cancel, le_refl]
  have lBA : Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm B1 ≤ Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm A := by
    refine supNorm_le_of_points hP.onto hB1 hA fun x hx =>
      ⟨fun v => a v.1 + x v, fun m => hadd _ _ (ha _) (hx m), ?_⟩
    rw [evA _ fun m => hadd _ _ (ha _) (hx m), evB x hx]
  calc blockBound S hj ab (fun s => g (c s)) h = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm A := rfl
    _ = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm B1 := le_antisymm lAB lBA
    _ = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm B2 := le_antisymm hSupNormLe l12
    _ = Desingularization.SemistableReduction.RegularModels.AdditiveCurves.supNorm (∑ s, c s • Desingularization.SemistableReduction.RegularModels.AdditiveCurves.fiber (j := j) (S.Φ (h s))) := by rw [eR, supNorm_map_of_iso g hg]
    _ = blockBound S hj 0 c h := by
      unfold blockBound
      simp_rw [AnalyticFrame.FiberCoefficients.fiber_zero hj]

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.WeightedBlocks
