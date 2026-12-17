import Desingularization.LogResolution.OrthonormalFrames.CompMapCoeffs
import Desingularization.LogResolution.IsometricExtensions.ResidueFieldCardinalityBound
import Desingularization.LogResolution.IsometricExtensions.PBasisTwistedDerivation
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.CoefficientComposition
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.ArtinSchreierFlows.BaseChangeConjugation

variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]

theorem blockNorm_eq_blockNorm_zero_of_cardLtResidueField (hVC : VirtualCoordinatesIsFiberSystem k p) (hVol : FiberSystemBaseChangeAndVolume k p) (hFH : FiberSystemHomogeneous k)
    {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} (hj : j ≤ n) (S : TangentModelData p η t j) (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P)
    (y : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → S.M)
    (hy : IsRelativePBasis (⊥ : IntermediateField k S.M) (Sum.elim (fun m : Desingularization.NonarchimedeanAnalysis.FinBelow n j => (⟨t m.1, S.base_mem m⟩ : S.M)) y))
    (a : Fin n → P) (g : P ≃ₐ[k] P) (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) (hg : ∀ x, ‖g x‖ = ‖x‖)
    (hga : ∀ h : S.M, g (η h) = Desingularization.NonarchimedeanAnalysis.evalTsum a (S.Φ h)) (r : ℕ) (c : Fin r → P) (h : Fin r → S.M)
    (hsm : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range η)) :
    blockNorm S hj (fun m => a (Fin.castLE hj m)) (fun s => g (c s)) h = blockNorm S hj 0 c h := by
  have : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hP.sph
  have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.infinite_residueField_of_isLargeValuedField hP
  have hsm0 : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range (η.comp S.M.val)) := by
    have hsub : Set.range (η.comp S.M.val) ⊆ Set.range η := by
      rintro _ ⟨h, rfl⟩; exact ⟨h.1, rfl⟩
    exact ⟨(Cardinal.mk_le_mk_of_subset hsub).trans_lt hsm.1, hsm.2⟩
  have hR : IsRelativePBasis (⊥ : IntermediateField k S.M) (modelBasis S y) := by
    rw [modelBasis_eq S y hj]; exact isRelativePBasis_comp_equiv hy _
  obtain ⟨l0, τ0, hτ0, hτ0T⟩ := Desingularization.LogResolution.FiberSystems.TwistedDerivationPBasis.exists_isPBasis_of_isRelativePBasis_bot p hR
  have hF : IsFiberSystem (⊥ : IntermediateField k S.M) (modelBasis S y) (η.comp S.M.val) S.Φ :=
    Desingularization.LogResolution.FiberSystems.TwistedDerivationPBasis.isFiberSystem_of_isVirtualCoordinates_of_isPBasis p S.vc (modelBasis S y) τ0 hτ0 hτ0T
  obtain ⟨g', τ, Ψa, -, hg'η, -, -, -, hΨa, hΨaF⟩ := (hFH S.M P n ⊥ (modelBasis S y) _ S.Φ hP hR hF hsm0).2 a ha
  set Q1 : S.M →ₐ[k] P := (g : P →ₐ[k] P).comp (η.comp S.M.val) with hQ1
  have hQ : (g' : P →ₐ[k] P).comp (η.comp S.M.val) = Q1 := by
    ext x
    have e1 := hg'η x
    have e2 := hga x
    simp only [AlgHom.comp_apply] at e1
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Q1]
    exact e1.trans e2.symm
  rw [hQ] at hΨaF
  have hsmQ : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range Q1) := Desingularization.LogResolution.FiberSystems.ResidueFieldCardAlgEquiv.cardLtResidueField_range_comp_algEquiv _ g hsm0
  have hΦg : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p Q1 (compMapCoeffs g S.Φ) := isVirtualCoordinates_compMapCoeffs g hg S.vc
  have hΨaVC : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p Q1 Ψa := (hVol S.M P n ⊥ (modelBasis S y) Q1 Ψa hP hR hΨaF hsmQ).2.2.2 rfl _ hΦg
  set b : Desingularization.NonarchimedeanAnalysis.FinBelow n j → S.M := fun m => ⟨t m.1, S.base_mem m⟩ with hb
  have hS : ∀ m ∈ {m' : Fin n | (m' : ℕ) < j},
      Desingularization.NonarchimedeanAnalysis.VarsSubset {m' : Fin n | (m' : ℕ) < j} ((fun l => C (a l) + X l : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) m) := by
    intro m hm
    exact AnalyticFrames.RootComponentDecomposition.varsSubset_add _ (AnalyticFrames.RootComponentDecomposition.varsSubset_C _ _) (AnalyticFrames.RootComponentDecomposition.varsSubset_X _ hm)
  obtain ⟨Ψ1, hΨ1, hΨ1F⟩ := (hVC S.M P n Q1 Ψa hΨaVC hsmQ).2 j b y hy (fun m => by
    rw [hΨa]; exact varsSubset_comp hS (S.base m))
  obtain ⟨Ψ2, hΨ2, hΨ2F⟩ := (hVC S.M P n Q1 (compMapCoeffs g S.Φ) hΦg hsmQ).2 j b y hy (fun m => by
    rw [compMapCoeffs_apply]; exact varsSubset_map g (S.base m))
  have hiso : IsIsometric (AlgHom.id k P) := fun x => rfl
  obtain ⟨τ1, hτ1, hτ1e⟩ := hΨ1F.univ P (AlgHom.id k P) hiso (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) Ψ2
    (by rw [AlgHom.id_comp]; exact hΨ2F.ctr)
  obtain ⟨τ2, hτ2, hτ2e⟩ := hΨ2F.univ P (AlgHom.id k P) hiso (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) Ψ1
    (by rw [AlgHom.id_comp]; exact hΨ1F.ctr)
  have hbd1 : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Ψ1 (h s)) := fun s => ⟨_, hΨ1F.ctr.contr (h s)⟩
  have hbd2 : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Ψ2 (h s)) := fun s => ⟨_, hΨ2F.ctr.contr (h s)⟩
  set B1 := ∑ s, g (c s) • Ψ1 (h s) with hB1d
  set B2 := ∑ s, g (c s) • Ψ2 (h s) with hB2d
  have hB1 : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs B1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun s _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (hbd1 s)
  have hB2 : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs B2 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun s _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (hbd2 s)
  have e12 : B2 = subst τ1 B1 := by
    rw [hB1d, subst_sum_smul (hasSubst_of_constantCoeff_zero fun m => (hτ1 m).2)]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hτ1e, map_algHom_id]
  have e21 : B1 = subst τ2 B2 := by
    rw [hB2d, subst_sum_smul (hasSubst_of_constantCoeff_zero fun m => (hτ2 m).2)]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hτ2e, map_algHom_id]
  have l12 : Desingularization.NonarchimedeanAnalysis.supNorm B2 ≤ Desingularization.NonarchimedeanAnalysis.supNorm B1 := by
    rw [e12]; exact supNorm_subst_le (fun m => (hτ1 m).2) (fun m => (hτ1 m).1) hB1
  have hSupNormLe : Desingularization.NonarchimedeanAnalysis.supNorm B1 ≤ Desingularization.NonarchimedeanAnalysis.supNorm B2 := by
    rw [e21]; exact supNorm_subst_le (fun m => (hτ2 m).2) (fun m => (hτ2 m).1) hB2
  have eR : B2 = MvPowerSeries.map (g : P →+* P) (∑ s, c s • restrictToFiber (j := j) (S.Φ (h s))) := by
    rw [hB2d, map_sum]; refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_algEquiv_smul, hΨ2, compMapCoeffs_apply, AnalyticFrames.RootComponentDecomposition.restrictToFiber_map]
  set ab : Fin j → P := fun m => a (Fin.castLE hj m) with hab_def
  have hab : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc ab := fun m => ha _
  have hbdΦ : ∀ x : S.M, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (S.Φ x) := fun x => ⟨_, S.vc.contr x⟩
  set A := ∑ s, g (c s) • restrictToFiberAt hj ab (S.Φ (h s)) with hAd
  have hbdA : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (restrictToFiberAt hj ab (S.Φ (h s))) := fun s => AnalyticFrames.PointwiseOrthonormalFrame.hasBoundedCoeffs_fiberAt hj hab (hbdΦ _)
  have hA : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs A := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun s _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (hbdA s)
  have evA : ∀ x : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → P, (∀ m, ‖x m‖ < 1) →
      Desingularization.NonarchimedeanAnalysis.evalTsum x A = ∑ s, g (c s) * Desingularization.NonarchimedeanAnalysis.evalTsum (appendPoint ab x) (S.Φ (h s)) := by
    intro x hx
    rw [hAd, evalTsum_sum_smul hx _ _ hbdA]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [evalTsum_fiberAt hj hab hx (hbdΦ _)]
  have h0 : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (0 : Fin j → P) := fun m => by simp
  have evB : ∀ x : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → P, (∀ m, ‖x m‖ < 1) →
      Desingularization.NonarchimedeanAnalysis.evalTsum x B1 = ∑ s, g (c s) * Desingularization.NonarchimedeanAnalysis.evalTsum (appendPoint ab (fun v => a v.1 + x v)) (S.Φ (h s)) := by
    intro x hx
    rw [hB1d, evalTsum_sum_smul hx _ _ hbd1]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hpt0 : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (appendPoint (0 : Fin j → P) x) := fun m => by
      unfold appendPoint; split_ifs
      · simp
      · exact hx _
    rw [hΨ1, ← AnalyticFrames.RootComponentDecomposition.fiberAt_zero hj, evalTsum_fiberAt hj h0 hx ⟨_, hΨaVC.contr (h s)⟩, hΨa,
      show (fun l => C (a l) + X l : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.translateSubst a from rfl,
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp_translateSubst ha hpt0 (hbdΦ _)]
    congr 2
    funext m
    unfold appendPoint
    split_ifs with hm
    · simp [hab_def]
    · rfl
  have hsub : ∀ u w : P, ‖u‖ < 1 → ‖w‖ < 1 → ‖u - w‖ < 1 := fun u w hu hw => by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hu (by rwa [norm_neg]))
  have hadd : ∀ u w : P, ‖u‖ < 1 → ‖w‖ < 1 → ‖u + w‖ < 1 := fun u w hu hw =>
    (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hu hw)
  have lAB : Desingularization.NonarchimedeanAnalysis.supNorm A ≤ Desingularization.NonarchimedeanAnalysis.supNorm B1 := by
    refine supNorm_le_of_forall_exists_norm_evalTsum_le hP.onto hA hB1 fun x hx => ⟨fun v => x v - a v.1, fun m => hsub _ _ (hx m) (ha _), ?_⟩
    rw [evA x hx, evB _ fun m => hsub _ _ (hx m) (ha _)]
    simp only [add_sub_cancel, le_refl]
  have lBA : Desingularization.NonarchimedeanAnalysis.supNorm B1 ≤ Desingularization.NonarchimedeanAnalysis.supNorm A := by
    refine supNorm_le_of_forall_exists_norm_evalTsum_le hP.onto hB1 hA fun x hx => ⟨fun v => a v.1 + x v, fun m => hadd _ _ (ha _) (hx m), ?_⟩
    rw [evA _ fun m => hadd _ _ (ha _) (hx m), evB x hx]
  calc blockNorm S hj ab (fun s => g (c s)) h = Desingularization.NonarchimedeanAnalysis.supNorm A := rfl
    _ = Desingularization.NonarchimedeanAnalysis.supNorm B1 := le_antisymm lAB lBA
    _ = Desingularization.NonarchimedeanAnalysis.supNorm B2 := le_antisymm hSupNormLe l12
    _ = Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • restrictToFiber (j := j) (S.Φ (h s))) := by rw [eR, supNorm_map_of_isometry g hg]
    _ = blockNorm S hj 0 c h := by
      unfold blockNorm
      simp_rw [AnalyticFrames.RootComponentDecomposition.fiberAt_zero hj]

end Desingularization.LogResolution.DeckTransformations.CoefficientComposition
