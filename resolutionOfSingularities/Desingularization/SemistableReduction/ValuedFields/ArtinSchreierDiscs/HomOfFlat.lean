import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.IsometricEquiv
import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierDiscs.QuotientPoints
open MvPowerSeries Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.HullDynamics

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.JacobianInverse

section
variable {Q : Type u} [NormedField Q] {j : ℕ}

lemma map_symm_map (g : Q ≃+* Q) (f : GlobalFrames.series j Q) :
    map (g.symm : Q →+* Q) (map (g : Q →+* Q) f) = f := by
  ext I; simp [coeff_map]

lemma map_map_symm (g : Q ≃+* Q) (f : GlobalFrames.series j Q) :
    map (g : Q →+* Q) (map (g.symm : Q →+* Q) f) = f := by
  ext I; simp [coeff_map]

lemma constantCoeff_subst_zero [IsUltrametricDist Q] {w : Fin j → GlobalFrames.series j Q}
    (hw : ∀ m, constantCoeff (w m) = 0) (f : GlobalFrames.series j Q) :
    constantCoeff (subst w f) = constantCoeff f := by
  rw [← comp_eq_subst hw, constantCoeff_comp]
  simp only [hw]
  exact evalAt_zero f

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K}

theorem hom_of_flat (hVol : fiberVolume k p) (hFH : fiberHom k) (hCF : HasConstantFibers k p)
    (hPts : quotientPoints k p) (hQBC : quotientBaseChange k p) (S : AdditiveCurves.ChartPredatum p η t j) (hj : j ≤ n)
    (hP : AdditiveCurves.LargeAction k P) (y : AdditiveCurves.valuationVector n j → S.M)
    (hR : IsRelativelySeparating (⊥ : IntermediateField k S.M) (baseTranslation S y))
    (hF : IsFibration (⊥ : IntermediateField k S.M) (baseTranslation S y) (η.comp S.M.val) S.Φ)
    (hCN : GlobalFrames.IsLocallyConstant (GlobalFrames.jacobian (AffineSemistableModels.beta S hj))) {w β' : Fin j → GlobalFrames.series j P}
    (hSt : AffineSemistableModels.IsTowerLevel S hj .flat w β') (hJ' : GlobalFrames.IsLocallyConstant (GlobalFrames.jacobian β')) (E : AffineSemistableModels.FieldExtensionData k P)
    (S' : AdditiveCurves.ChartPredatum p (E.i.comp η) t j) (hS' : AffineSemistableModels.IsBaseChange S E S') (a' : Fin j → E.Q)
    (ha' : GlobalFrames.IsInDomain a') :
    ∃ (g : E.Q ≃+* E.Q) (τ : Fin j → GlobalFrames.series j E.Q), (∀ m, constantCoeff (τ m) = a' m) ∧
      GlobalFrames.IsConjugate g τ (fun m => map (E.i : P →+* E.Q) (β' m)) (fun m => map (E.i : P →+* E.Q) (β' m))
        ((fun (δ : Fin j → GlobalFrames.series j P) m => map (E.i : P →+* E.Q) (δ m)) ''
          (∅ : Set (Fin j → GlobalFrames.series j P)))
        ((fun (δ : Fin j → GlobalFrames.series j P) m => map (E.i : P →+* E.Q) (δ m)) ''
          (∅ : Set (Fin j → GlobalFrames.series j P))) := by
  haveI : CompleteSpace E.Q := completeSpace_of_sphericallyComplete E.big.sph
  let ι : P →+* E.Q := E.i
  let wt : Fin j → GlobalFrames.series j E.Q := fun m => map ι (w m)
  let bt : Fin j → GlobalFrames.series j E.Q := fun m => map ι (β' m)
  let Bt : Fin j → GlobalFrames.series j E.Q := fun m => map ι (AffineSemistableModels.beta S hj m)
  have hQw : GlobalFrames.IsQuotient p wt := hQBC j P w E hP hSt.quot
  have hwt0 : ∀ m, GlobalFrames.IsIntegral (wt m) ∧ constantCoeff (wt m) = 0 := hQw.1
  have hwc : ∀ m, constantCoeff (wt m) = 0 := fun m => (hwt0 m).2
  obtain ⟨hiso, hpts⟩ := hPts j E.Q wt E.big hQw
  obtain ⟨b, hb, hbw⟩ := (hpts a' ha').1
  obtain ⟨g, τ, hτc, hgiso, hτA, hτβ, -, -⟩ :=
    hom_of_forall hVol hFH S hj hP y hR hF hCN E.i E.iso E.big b hb
  have hgiso' : ∀ x, ‖(g : E.Q →+* E.Q) x‖ = ‖x‖ := hgiso
  have hgs : ∀ x, ‖(g.symm : E.Q →+* E.Q) x‖ = ‖x‖ := isometry_symm g hgiso
  have hbt : ∀ m, IsBounded (bt m) := fun m => hasBoundedCoeffs_map _ E.iso (hSt.fac m).1
  have hBtb : ∀ m, IsBounded (Bt m) := fun m => hasBoundedCoeffs_map _ E.iso (hasBoundedCoeffs_inverse S hj m)
  have hwtb : ∀ m, IsBounded (wt m) := fun m => ⟨1, (hwt0 m).1⟩
  have hS0 : HasSubst wt := hasSubst_of_constantCoeff_zero hwc
  have hBt : ∀ m, Bt m = subst wt (bt m) := fun m => by
    show map ι (AffineSemistableModels.beta S hj m) = subst wt (map ι (β' m))
    rw [(hSt.fac m).2, map_subst (hasSubst_of_constantCoeff_zero fun l => (hSt.quot.1 l).2)]
  have hsep : ∀ c c' : Fin j → E.Q, GlobalFrames.IsInDomain c → GlobalFrames.IsInDomain c' →
      ((∀ m, evalAt c (wt m) = evalAt c' (wt m)) ↔ ∀ m, evalAt c (Bt m) = evalAt c' (Bt m)) := by
    intro c c' hc hc'
    refine (hSt.sepE E S' hS' c c' hc hc').trans ?_
    show AffineSemistableModels.pairing S' hj c c' ↔ _
    unfold AffineSemistableModels.pairing
    simp only [inverse_baseChange S hj E S' hS']
    exact ⟨fun h => h.2.2, fun h => ⟨hc, hc', h⟩⟩
  have hτpt : ∀ c : Fin j → E.Q, GlobalFrames.IsInDomain c → GlobalFrames.IsInDomain (fun m => evalAt c (τ m)) ∧
      ∀ F, IsBounded F → evalAt c (GlobalFrames.comparison τ F) = evalAt (fun m => evalAt c (τ m)) F := by
    intro c hc
    obtain ⟨ρ', h0, h1, hb', hc'⟩ := exists_radius_of_large hb hc
    have hA : IsAdmissible ρ' τ := fun m => ⟨(hτA.1 m).1, by rw [hτc]; exact hb' m⟩
    exact ⟨fun m => lt_of_le_of_lt (norm_evalAt_le hA h0 h1.le hc' m) h1,
      fun F hF => evalAt_comp hA h0 h1 hc' hF⟩
  obtain ⟨ρ, hρ0, hρ1, hρb, hρa⟩ := exists_radius_of_large hb ha'
  have hadmτ : IsAdmissible ρ τ := fun m => ⟨(hτA.1 m).1, by rw [hτc]; exact hρb m⟩
  have hadmw : IsAdmissible ρ wt := fun m => ⟨(hwt0 m).1, by rw [hwc, norm_zero]; exact hρ0⟩
  let Fm : Fin j → GlobalFrames.series j E.Q := fun m => map (g.symm : E.Q →+* E.Q) (GlobalFrames.comparison τ (wt m))
  have hFb : ∀ m, IsBounded (Fm m) := fun m =>
    hasBoundedCoeffs_map _ hgs (hasBoundedCoeffs_comp hadmτ hρ0 hρ1.le (hwtb m))
  have hgpt : ∀ c : Fin j → E.Q, GlobalFrames.IsInDomain c → GlobalFrames.IsInDomain (fun m => g (c m)) :=
    fun c hc m => by rw [hgiso]; exact hc m
  have hconst : ∀ m, ∀ c c' : Fin j → E.Q, GlobalFrames.IsInDomain c → GlobalFrames.IsInDomain c' →
      (∀ l, evalAt c (wt l) = evalAt c' (wt l)) → evalAt c (Fm m) = evalAt c' (Fm m) := by
    intro m c c' hc hc' hcc
    have hX := hasBoundedCoeffs_comp hadmτ hρ0 hρ1.le (hwtb m)
    simp only [Fm]
    rw [evalAt_map_equiv g.symm (isometry_symm g hgiso) hc hX,
      evalAt_map_equiv g.symm (isometry_symm g hgiso) hc' hX]
    congr 1
    simp only [RingEquiv.symm_symm]
    have hgc := hgpt c hc
    have hgc' := hgpt c' hc'
    rw [(hτpt _ hgc).2 _ (hwtb m), (hτpt _ hgc').2 _ (hwtb m)]
    have hB : ∀ l, evalAt c (Bt l) = evalAt c' (Bt l) := (hsep c c' hc hc').1 hcc
    have key : ∀ l, evalAt (fun m => evalAt (fun m => g (c m)) (τ m)) (Bt l) =
        evalAt (fun m => evalAt (fun m => g (c' m)) (τ m)) (Bt l) := by
      intro l
      rw [← (hτpt _ hgc).2 _ (hBtb l), ← (hτpt _ hgc').2 _ (hBtb l), hτβ l,
        evalAt_map_equiv g hgiso hgc (hBtb l), evalAt_map_equiv g hgiso hgc' (hBtb l)]
      simp only [RingEquiv.symm_apply_apply]
      rw [hB l]
    exact (hsep _ _ (hτpt _ hgc).1 (hτpt _ hgc').1).2 key m
  choose hh hhb hhs hhe using fun m => hCF j E.Q wt (Fm m) E.big hQw (hFb m) (hconst m)
  let τ' : Fin j → GlobalFrames.series j E.Q := fun m => map (g : E.Q →+* E.Q) (hh m)
  let Wg : Fin j → GlobalFrames.series j E.Q := fun l => map (g : E.Q →+* E.Q) (wt l)
  have hWc : ∀ l, constantCoeff (Wg l) = 0 := fun l => by
    simp only [Wg]; rw [constantCoeff_map, hwc, map_zero]
  have hSW : HasSubst Wg := hasSubst_of_constantCoeff_zero hWc
  have hadmW : IsAdmissible ρ Wg := fun l => ⟨fun I => by
    simp only [Wg]; rw [coeff_map, hgiso']; exact (hwt0 l).1 I, by rw [hWc, norm_zero]; exact hρ0⟩
  have hτw : ∀ m, GlobalFrames.comparison τ (wt m) = subst Wg (τ' m) := fun m => by
    have : GlobalFrames.comparison τ (wt m) = map (g : E.Q →+* E.Q) (Fm m) := (map_map_symm g _).symm
    rw [this, hhe m, map_subst hS0]
  have hτ'c : ∀ m, constantCoeff (τ' m) = a' m := fun m => by
    have h1 : constantCoeff (hh m) = constantCoeff (Fm m) := by
      rw [hhe m, constantCoeff_subst_zero hwc]
    have h2 : constantCoeff (Fm m) = (g.symm : E.Q →+* E.Q) (a' m) := by
      simp only [Fm]
      rw [constantCoeff_map, constantCoeff_comp]
      simp only [hτc]
      rw [hbw m]
    simp only [τ']
    rw [constantCoeff_map, h1, h2]
    simp
  have hτ'i : ∀ m, GlobalFrames.IsIntegral (τ' m) := fun m I => by
    simp only [τ']
    rw [coeff_map, hgiso']
    calc ‖coeff I (hh m)‖ ≤ supNorm (hh m) := norm_coeff_le_supNorm (hhb m) I
      _ = supNorm (Fm m) := hhs m
      _ = supNorm (GlobalFrames.comparison τ (wt m)) := supNorm_map_of_isometry _ hgs _
      _ ≤ supNorm (wt m) := supNorm_comp_le hadmτ hρ0 hρ1.le (hwtb m)
      _ ≤ 1 := supNorm_le zero_le_one (hwt0 m).1
  have hadmτ' : IsAdmissible ρ τ' := fun m => ⟨hτ'i m, by rw [hτ'c]; exact hρa m⟩
  have hmsub : ∀ X, map (g.symm : E.Q →+* E.Q) (subst Wg X) =
      subst wt (map (g.symm : E.Q →+* E.Q) X) := by
    intro X
    rw [map_subst hSW]
    congr 1
    funext i
    exact map_symm_map g (wt i)
  have hconj : ∀ l, GlobalFrames.comparison τ' (bt l) = map (g : E.Q →+* E.Q) (bt l) := by
    intro l
    have h1 : GlobalFrames.comparison τ (Bt l) = GlobalFrames.comparison Wg (GlobalFrames.comparison τ' (bt l)) := by
      rw [hBt l, ← comp_eq_subst hwc, comp_comp hadmτ hadmw hρ0 hρ1 (hbt l)]
      rw [show (fun m => GlobalFrames.comparison τ (wt m)) = fun m => GlobalFrames.comparison Wg (τ' m) from
        funext fun m => by rw [hτw m, comp_eq_subst hWc]]
      rw [← comp_comp hadmW hadmτ' hρ0 hρ1 (hbt l)]
    have h2 : map (g : E.Q →+* E.Q) (Bt l) = subst Wg (map (g : E.Q →+* E.Q) (bt l)) := by
      rw [hBt l, map_subst hS0]
    rw [hτβ l, h2, comp_eq_subst hWc] at h1
    have h3 := congrArg (map (g.symm : E.Q →+* E.Q)) h1
    rw [hmsub, hmsub, map_symm_map] at h3
    have hX : IsBounded (map (g.symm : E.Q →+* E.Q) (GlobalFrames.comparison τ' (bt l))) :=
      hasBoundedCoeffs_map _ hgs (hasBoundedCoeffs_comp hadmτ' hρ0 hρ1.le (hbt l))
    have h4 : bt l = map (g.symm : E.Q →+* E.Q) (GlobalFrames.comparison τ' (bt l)) := by
      have hd : subst wt (bt l - map (g.symm : E.Q →+* E.Q) (GlobalFrames.comparison τ' (bt l))) = 0 := by
        rw [subst_sub hS0, h3, sub_self]
      have hs := hiso _ (hasBoundedCoeffs_sub (hbt l) hX)
      rw [hd, supNorm_zero] at hs
      exact sub_eq_zero.1 (eq_zero_of_supNorm_eq_zero (hasBoundedCoeffs_sub (hbt l) hX) hs.symm)
    calc GlobalFrames.comparison τ' (bt l) = map (g : E.Q →+* E.Q) (map (g.symm : E.Q →+* E.Q) (GlobalFrames.comparison τ' (bt l))) :=
          (map_map_symm g _).symm
      _ = map (g : E.Q →+* E.Q) (bt l) := by rw [← h4]
  have hJt : GlobalFrames.IsLocallyConstant (GlobalFrames.jacobian bt) := by
    have : GlobalFrames.jacobian bt = map ι (GlobalFrames.jacobian β') := jacobian_map ι β'
    rw [this]; exact norm_constantCoeff_map ι E.iso hJ'
  have hjac := isUnit_constantCoeff_jacobian hadmτ' hρ0 hρ1 hbt hJt (g : E.Q →+* E.Q) hgiso' hconj
    (fun m => by rw [hτ'c]; exact ha' m)
  exact ⟨g, τ', hτ'c, hgiso, ⟨fun m => ⟨hτ'i m, by rw [hτ'c]; exact ha' m⟩, hjac⟩, hconj,
    by simp, by simp⟩

end

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.JacobianInverse
