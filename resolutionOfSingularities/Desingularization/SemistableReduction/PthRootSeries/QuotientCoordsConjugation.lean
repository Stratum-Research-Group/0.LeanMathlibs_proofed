import Desingularization.SemistableReduction.PthRootSeries.IsometryEquivEval
import Desingularization.SemistableReduction.PthRootSeries.QuotientBaseChange
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.UniversalPolydiscs

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.BaseChangeJacobian

section
variable {Q : Type u} [NormedField Q] {j : ℕ}

lemma map_symm_map (g : Q ≃+* Q) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) :
    map (g.symm : Q →+* Q) (map (g : Q →+* Q) f) = f := by
  ext I; simp [coeff_map]

lemma map_map_symm (g : Q ≃+* Q) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) :
    map (g : Q →+* Q) (map (g.symm : Q →+* Q) f) = f := by
  ext I; simp [coeff_map]

lemma constantCoeff_subst_of_constantCoeff_eq_zero [IsUltrametricDist Q] {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q}
    (hw : ∀ m, constantCoeff (w m) = 0) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) :
    constantCoeff (subst w f) = constantCoeff f := by
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hw, constantCoeff_comp_eq_evalAt]
  simp only [hw]
  exact evalAt_zero f

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K}

theorem exists_conj_quotientCoords_of_isBaseChange (hVol : UniversalPolydiscFiberBaseChangeAndVolume k p) (hFH : UniversalPolydiscFiberIsHomogeneous k) (hCF : FactorsThroughQuotientPolydiscOfFiberConstant k p)
    (hPts : QuotientPolydiscSurjectiveIsometric k p) (hQBC : QuotientBaseChange k p) (S : AlgClosedValuedFields.PowerSeriesModel p η t j) (hj : j ≤ n)
    (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (y : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → S.M)
    (hR : IsSeparatingTranscendenceBasisOver (⊥ : IntermediateField k S.M) (modelBasis S y))
    (hF : IsUniversalPolydiscFiber (⊥ : IntermediateField k S.M) (modelBasis S y) (η.comp S.M.val) S.Φ)
    (hCN : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (AffinoidFrames.baseMap S hj))) {w β' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hSt : AffinoidFrames.IsQuotientCoordinates S hj .flat w β') (hJ' : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β')) (E : AffinoidFrames.BigIsometricExtension k P)
    (S' : AlgClosedValuedFields.PowerSeriesModel p (E.i.comp η) t j) (hS' : AffinoidFrames.IsBaseChange S E S') (a' : Fin j → E.Q)
    (ha' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a') :
    ∃ (g : E.Q ≃+* E.Q) (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q), (∀ m, constantCoeff (τ m) = a' m) ∧
      Desingularization.NonarchimedeanAnalysis.Polydisc.IsConjugatePair g τ (fun m => map (E.i : P →+* E.Q) (β' m)) (fun m => map (E.i : P →+* E.Q) (β' m))
        ((fun (δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) m => map (E.i : P →+* E.Q) (δ m)) ''
          (∅ : Set (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)))
        ((fun (δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) m => map (E.i : P →+* E.Q) (δ m)) ''
          (∅ : Set (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))) := by
  haveI : CompleteSpace E.Q := completeSpace_of_sphericallyComplete E.big.sph
  let ι : P →+* E.Q := E.i
  let wt : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q := fun m => map ι (w m)
  let bt : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q := fun m => map ι (β' m)
  let Bt : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q := fun m => map ι (AffinoidFrames.baseMap S hj m)
  have hQw : Desingularization.NonarchimedeanAnalysis.Polydisc.IsQuotientPolydisc p wt := hQBC j P w E hP hSt.quot
  have hwt0 : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (wt m) ∧ constantCoeff (wt m) = 0 := hQw.1
  have hwc : ∀ m, constantCoeff (wt m) = 0 := fun m => (hwt0 m).2
  obtain ⟨hiso, hpts⟩ := hPts j E.Q wt E.big hQw
  obtain ⟨b, hb, hbw⟩ := (hpts a' ha').1
  obtain ⟨g, τ, hτc, hgiso, hτA, hτβ, -, -⟩ :=
    exists_isConjugatePair_map_baseMap_constantCoeff_eq hVol hFH S hj hP y hR hF hCN E.i E.iso E.big b hb
  have hgiso' : ∀ x, ‖(g : E.Q →+* E.Q) x‖ = ‖x‖ := hgiso
  have hgs : ∀ x, ‖(g.symm : E.Q →+* E.Q) x‖ = ‖x‖ := norm_symm_apply_of_isometry g hgiso
  have hbt : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (bt m) := fun m => isBounded_map_of_isometry _ E.iso (hSt.fac m).1
  have hBtb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Bt m) := fun m => isBounded_map_of_isometry _ E.iso (isBounded_baseMap S hj m)
  have hwtb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (wt m) := fun m => ⟨1, (hwt0 m).1⟩
  have hS0 : HasSubst wt := hasSubst_of_constantCoeff_zero hwc
  have hBt : ∀ m, Bt m = subst wt (bt m) := fun m => by
    show map ι (AffinoidFrames.baseMap S hj m) = subst wt (map ι (β' m))
    rw [(hSt.fac m).2, map_subst (hasSubst_of_constantCoeff_zero fun l => (hSt.quot.1 l).2)]
  have hsep : ∀ c c' : Fin j → E.Q, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc c → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc c' →
      ((∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum c (wt m) = Desingularization.NonarchimedeanAnalysis.evalTsum c' (wt m)) ↔ ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum c (Bt m) = Desingularization.NonarchimedeanAnalysis.evalTsum c' (Bt m)) := by
    intro c c' hc hc'
    refine (hSt.sepE E S' hS' c c' hc hc').trans ?_
    show AffinoidFrames.SameBaseValue S' hj c c' ↔ _
    unfold AffinoidFrames.SameBaseValue
    simp only [baseMap_baseChange S hj E S' hS']
    exact ⟨fun h => h.2.2, fun h => ⟨hc, hc', h⟩⟩
  have hτpt : ∀ c : Fin j → E.Q, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc c → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum c (τ m)) ∧
      ∀ F, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F → Desingularization.NonarchimedeanAnalysis.evalTsum c (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ F) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum c (τ m)) F := by
    intro c hc
    obtain ⟨ρ', h0, h1, hb', hc'⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_norm_le_of_two_inOpenUnitPolydisc hb hc
    have hA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ' τ := fun m => ⟨(hτA.1 m).1, by rw [hτc]; exact hb' m⟩
    exact ⟨fun m => lt_of_le_of_lt (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_apply_le hA h0 h1.le hc' m) h1,
      fun F hF => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp hA h0 h1 hc' hF⟩
  obtain ⟨ρ, hρ0, hρ1, hρb, hρa⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_norm_le_of_two_inOpenUnitPolydisc hb ha'
  have hadmτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ := fun m => ⟨(hτA.1 m).1, by rw [hτc]; exact hρb m⟩
  have hadmw : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ wt := fun m => ⟨(hwt0 m).1, by rw [hwc, norm_zero]; exact hρ0⟩
  let Fm : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q := fun m => map (g.symm : E.Q →+* E.Q) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (wt m))
  have hFb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Fm m) := fun m =>
    isBounded_map_of_isometry _ hgs (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hadmτ hρ0 hρ1.le (hwtb m))
  have hgpt : ∀ c : Fin j → E.Q, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc c → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (fun m => g (c m)) :=
    fun c hc m => by rw [hgiso]; exact hc m
  have hconst : ∀ m, ∀ c c' : Fin j → E.Q, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc c → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc c' →
      (∀ l, Desingularization.NonarchimedeanAnalysis.evalTsum c (wt l) = Desingularization.NonarchimedeanAnalysis.evalTsum c' (wt l)) → Desingularization.NonarchimedeanAnalysis.evalTsum c (Fm m) = Desingularization.NonarchimedeanAnalysis.evalTsum c' (Fm m) := by
    intro m c c' hc hc' hcc
    have hX := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hadmτ hρ0 hρ1.le (hwtb m)
    simp only [Fm]
    rw [evalAt_map_equiv g.symm (norm_symm_apply_of_isometry g hgiso) hc hX,
      evalAt_map_equiv g.symm (norm_symm_apply_of_isometry g hgiso) hc' hX]
    congr 1
    simp only [RingEquiv.symm_symm]
    have hgc := hgpt c hc
    have hgc' := hgpt c' hc'
    rw [(hτpt _ hgc).2 _ (hwtb m), (hτpt _ hgc').2 _ (hwtb m)]
    have hB : ∀ l, Desingularization.NonarchimedeanAnalysis.evalTsum c (Bt l) = Desingularization.NonarchimedeanAnalysis.evalTsum c' (Bt l) := (hsep c c' hc hc').1 hcc
    have key : ∀ l, Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => g (c m)) (τ m)) (Bt l) =
        Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => g (c' m)) (τ m)) (Bt l) := by
      intro l
      rw [← (hτpt _ hgc).2 _ (hBtb l), ← (hτpt _ hgc').2 _ (hBtb l), hτβ l,
        evalAt_map_equiv g hgiso hgc (hBtb l), evalAt_map_equiv g hgiso hgc' (hBtb l)]
      simp only [RingEquiv.symm_apply_apply]
      rw [hB l]
    exact (hsep _ _ (hτpt _ hgc).1 (hτpt _ hgc').1).2 key m
  choose hh hhb hhs hhe using fun m => hCF j E.Q wt (Fm m) E.big hQw (hFb m) (hconst m)
  let τ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q := fun m => map (g : E.Q →+* E.Q) (hh m)
  let Wg : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q := fun l => map (g : E.Q →+* E.Q) (wt l)
  have hWc : ∀ l, constantCoeff (Wg l) = 0 := fun l => by
    simp only [Wg]; rw [constantCoeff_map, hwc, map_zero]
  have hSW : HasSubst Wg := hasSubst_of_constantCoeff_zero hWc
  have hadmW : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ Wg := fun l => ⟨fun I => by
    simp only [Wg]; rw [coeff_map, hgiso']; exact (hwt0 l).1 I, by rw [hWc, norm_zero]; exact hρ0⟩
  have hτw : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (wt m) = subst Wg (τ' m) := fun m => by
    have : Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (wt m) = map (g : E.Q →+* E.Q) (Fm m) := (map_map_symm g _).symm
    rw [this, hhe m, map_subst hS0]
  have hτ'c : ∀ m, constantCoeff (τ' m) = a' m := fun m => by
    have h1 : constantCoeff (hh m) = constantCoeff (Fm m) := by
      rw [hhe m, constantCoeff_subst_of_constantCoeff_eq_zero hwc]
    have h2 : constantCoeff (Fm m) = (g.symm : E.Q →+* E.Q) (a' m) := by
      simp only [Fm]
      rw [constantCoeff_map, constantCoeff_comp_eq_evalAt]
      simp only [hτc]
      rw [hbw m]
    simp only [τ']
    rw [constantCoeff_map, h1, h2]
    simp
  have hτ'i : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (τ' m) := fun m I => by
    simp only [τ']
    rw [coeff_map, hgiso']
    calc ‖coeff I (hh m)‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (hh m) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hhb m) I
      _ = Desingularization.NonarchimedeanAnalysis.supNorm (Fm m) := hhs m
      _ = Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (wt m)) := supNorm_map_of_isometry _ hgs _
      _ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (wt m) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_le hadmτ hρ0 hρ1.le (hwtb m)
      _ ≤ 1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one (hwt0 m).1
  have hadmτ' : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ' := fun m => ⟨hτ'i m, by rw [hτ'c]; exact hρa m⟩
  have hmsub : ∀ X, map (g.symm : E.Q →+* E.Q) (subst Wg X) =
      subst wt (map (g.symm : E.Q →+* E.Q) X) := by
    intro X
    rw [map_subst hSW]
    congr 1
    funext i
    exact map_symm_map g (wt i)
  have hconj : ∀ l, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ' (bt l) = map (g : E.Q →+* E.Q) (bt l) := by
    intro l
    have h1 : Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (Bt l) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp Wg (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ' (bt l)) := by
      rw [hBt l, ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hwc, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp hadmτ hadmw hρ0 hρ1 (hbt l)]
      rw [show (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (wt m)) = fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp Wg (τ' m) from
        funext fun m => by rw [hτw m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hWc]]
      rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp hadmW hadmτ' hρ0 hρ1 (hbt l)]
    have h2 : map (g : E.Q →+* E.Q) (Bt l) = subst Wg (map (g : E.Q →+* E.Q) (bt l)) := by
      rw [hBt l, map_subst hS0]
    rw [hτβ l, h2, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hWc] at h1
    have h3 := congrArg (map (g.symm : E.Q →+* E.Q)) h1
    rw [hmsub, hmsub, map_symm_map] at h3
    have hX : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map (g.symm : E.Q →+* E.Q) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ' (bt l))) :=
      isBounded_map_of_isometry _ hgs (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hadmτ' hρ0 hρ1.le (hbt l))
    have h4 : bt l = map (g.symm : E.Q →+* E.Q) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ' (bt l)) := by
      have hd : subst wt (bt l - map (g.symm : E.Q →+* E.Q) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ' (bt l))) = 0 := by
        rw [subst_sub hS0, h3, sub_self]
      have hs := hiso _ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hbt l) hX)
      rw [hd, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero] at hs
      exact sub_eq_zero.1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_supNorm_eq_zero (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hbt l) hX) hs.symm)
    calc Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ' (bt l) = map (g : E.Q →+* E.Q) (map (g.symm : E.Q →+* E.Q) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ' (bt l))) :=
          (map_map_symm g _).symm
      _ = map (g : E.Q →+* E.Q) (bt l) := by rw [← h4]
  have hJt : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian bt) := by
    have : Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian bt = map ι (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β') := jacobian_map ι β'
    rw [this]; exact constNorm_map_of_isometry ι E.iso hJ'
  have hjac := norm_constantCoeff_jacobian_eq_one hadmτ' hρ0 hρ1 hbt hJt (g : E.Q →+* E.Q) hgiso' hconj
    (fun m => by rw [hτ'c]; exact ha' m)
  exact ⟨g, τ', hτ'c, hgiso, ⟨fun m => ⟨hτ'i m, by rw [hτ'c]; exact ha' m⟩, hjac⟩, hconj,
    by simp, by simp⟩

end

end Desingularization.SemistableReduction.ArtinSchreierDiscs.BaseChangeJacobian
