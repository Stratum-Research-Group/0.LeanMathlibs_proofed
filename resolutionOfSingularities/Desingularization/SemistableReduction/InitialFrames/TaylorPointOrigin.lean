import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.InitialFrames.LowerTriangularRelations
import Desingularization.SemistableReduction.OrthonormalFrames.OrthonormalFlag
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AffinoidFrames.LinearRelationEvaluation

theorem taylorPointEqOrigin_of_forallFrameBall {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hLevelTaylorMapProperties : LevelTaylorMapProperties k p .inv) (hBC : FiberCombinationSupNormEqAtConjugatePoint k p) (hHull : FiberCombinationSupNormEqHullSupNorm k p .inv) (hNu : FiberCombinationSupNormInvariantUnderCoeffIsometry k p)
    (hBall : ForallFrameBall k p) (hTay : TaylorPoints k p) (hSt : StateBaseChangeExists k p) : TaylorPointEqOrigin k p := by
  intro K P _ _ _ _ _ v η n t s j hj hv hF hsj Y F r b hb E e φ he hφ hB0 hbφ hW
  have hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P := Y.T.big
  have : CompleteSpace E.Q := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete E.big.sph
  have : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hP.sph
  obtain ⟨S', hS', -⟩ := hSt K P v η hF.vff hF.thick hv n t j Y.S E hP
  obtain ⟨a, ha, hae⟩ := Y.T.st_surj E e he
  obtain ⟨g, hgG, hg⟩ := (hTay K P η n 0 j Y.T.toTangentSetting hP E).1 a ha
  have hgn := norm_apply_eq hgG
  have hst0' : ∀ i, constantCoeff (Y.T.st i) = 0 := fun i => by
    rw [Y.T.st_eq, map_sub, Y.T.constantCoeff_taylor, constantCoeff_C, sub_self]
  have hu1 : ∀ i, ‖(Y.T.u i : P)‖ ≤ 1 := fun i =>
    (Y.T.opb.2 0 (fun _ => ⟨0, (Fact.out : p.Prime).pos⟩)).2 i
  have hst0 : ∀ i, constantCoeff (map (E.i : P →+* E.Q) (Y.T.st i)) = 0 := fun i => by
    rw [constantCoeff_map, hst0' i, map_zero]
  have hst1 : ∀ i, CoeffsNormLeOne (map (E.i : P →+* E.Q) (Y.T.st i)) := fun i I => by
    rw [coeff_map]; refine (E.iso _).trans_le ?_
    rw [Y.T.st_eq, map_sub]
    refine (norm_sub_le_max _ _).trans (max_le ((Y.T.norm_coeff_taylor_le _ I).trans (hu1 i)) ?_)
    rw [coeff_C]; split_ifs <;> simp [hu1 i]
  have hgφ : ∀ x : Y.T.K', g (E.i x) = φ x := by
    intro x
    have h1 := hg ⟨x, Y.T.le₂ x.2⟩
    rw [Y.tay'_eq x, map_subst (hasSubst_of_constantCoeff_zero hst0'),
      evalAt_subst hst0 hst1 ha ⟨‖x‖, fun I => by rw [coeff_map]; exact (E.iso _).trans_le (Y.tay'_le x I)⟩] at h1
    rw [h1, hφ x]
    congr 1; funext i; exact hae i
  let Q' : K →ₐ[k] E.Q := ((g : E.Q ≃ₐ[k] E.Q).toAlgHom.comp E.i).comp η
  have hQ' : ∀ h, Q' h = g (E.i (η h)) := fun h => rfl
  have hB0' : ∀ h ∈ Y.T.B₀, Q' h = E.i (η h) := fun h hh =>
    (hgφ ⟨η h, Y.T.B₀_le h hh⟩).trans (hB0 ⟨η h, Y.T.B₀_le h hh⟩ ⟨h, hh, rfl⟩)
  have hfix : ∀ y ∈ Subfield.closure (η '' Y.T.B₀ ∪ Set.range fun s => (b s : P)),
      g (E.i y) = E.i y := by
    intro y hy
    refine RingHom.eqOn_field_closure (f := ((g : E.Q ≃ₐ[k] E.Q) : E.Q →+* E.Q).comp (E.i : P →+* E.Q))
      (g := (E.i : P →+* E.Q)) ?_ hy
    rintro _ (⟨h, hh, rfl⟩ | ⟨s, rfl⟩)
    · exact hB0' h hh
    · exact (hgφ (b s)).trans (hbφ s)
  have hlin := sum_map_mul_eq_zero_of_linear_relation (⇑η) (E.i : P →+* E.Q) (⇑Q') (Y.T.K' : Set P)
    (Subfield.closure (η '' Y.T.B₀ ∪ Set.range fun s => (b s : P)) : Set P) hb.rel (by
      intro r' gg d hd hsum
      calc ∑ s, E.i (d s) * Q' (gg s) = ∑ s, g (E.i (d s)) * g (E.i (η (gg s))) := by
            refine Finset.sum_congr rfl fun s _ => ?_; rw [hfix _ (hd s)]; rfl
        _ = g (E.i (∑ s, d s * η (gg s))) := by simp [map_sum, map_mul]
        _ = 0 := by rw [hsum]; simp)
  have hrel := eval₂_eq_zero_of_linear_relations (η : K →+* P) (E.i : P →+* E.Q) (Q' : K →+* E.Q) (Y.T.K' : Set P) hlin
  set M2 : Matrix (Fin F.M) (Fin F.M) E.Q := Matrix.of fun a l => φ ⟨F.A a l, F.A_mem a l⟩ with hM2
  have hdet : IsUnit M2.det := by
    refine isUnit_det_of_lowerTriangular M2 (fun a l hal => ?_) (fun a => ?_)
    · have h0 : (⟨F.A a l, F.A_mem a l⟩ : Y.T.K') = 0 := Subtype.ext (F.tri a l hal)
      simp only [hM2, Matrix.of_apply, h0, map_zero]
    · simp only [hM2, Matrix.of_apply]
      exact (map_ne_zero φ).2 fun h0 => (F.diag a).2 (congrArg Subtype.val h0)
  have hnorm : ∀ a, ‖∑ l, E.i (F.A a l) * Q' (F.h l)‖ ≤ 1 := by
    intro a
    refine norm_sum_mul_le_one_of_norm_mul_inv_le_one (F.A.map E.i) M2 (fun a l => (hW a l).1) hdet (fun l => Q' (F.h l)) (fun a => ?_) a
    have : ∑ l, M2 a l * Q' (F.h l) = g (E.i (F.x a)) := by
      rw [F.x_eq a, map_sum, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul, map_mul, hQ']
      simp only [hM2, Matrix.of_apply]
      rw [← hgφ]
    rw [this, hgn, E.iso]; exact F.x_le a
  obtain ⟨σ, hσ, z, hz, hQz⟩ := hBall K P v η hF.vff hF.thick hv n 0 j (n - j) Y.T F E Q' hB0' hrel hnorm
  obtain ⟨gz, hgzG, hgz, hgzN⟩ := Y.T.H.trans E z hz
  set γ : E.Q ≃ₐ[k] E.Q := gz.trans σ with hγdef
  have hγ : ∀ h : K, γ (E.i (η h)) = g (E.i (η h)) := by
    intro h
    rw [← hQ', hQz h, hγdef, AlgEquiv.trans_apply]
    congr 1; exact hgz ⟨h, trivial⟩
  have hγiso : ∀ x, ‖γ x‖ = ‖x‖ := fun x => by
    rw [hγdef, AlgEquiv.trans_apply, hσ.1, norm_apply_eq hgzG]
  have hc0 : ∀ m, constantCoeff (map (E.i : P →+* E.Q) (Y.c m)) = 0 := fun m => by
    rw [constantCoeff_map, (Y.c_int m).2, map_zero]
  have hc1 : ∀ m, CoeffsNormLeOne (map (E.i : P →+* E.Q) (Y.c m)) := fun m I => by
    rw [coeff_map]; exact (E.iso _).trans_le ((Y.c_int m).1 I)
  set ap : Fin n → E.Q := fun m => Desingularization.NonarchimedeanAnalysis.evalTsum a (map (E.i : P →+* E.Q) (Y.c m)) with hap
  have hap1 : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc ap := fun m => norm_evalAt_lt_one (hc0 m) (hc1 m) ha
  have hgΦ : ∀ h : Y.S.M, g (E.i (η h)) = Desingularization.NonarchimedeanAnalysis.evalTsum ap (map (E.i : P →+* E.Q) (Y.S.Φ h)) := by
    intro h
    obtain ⟨hx, htj⟩ := (hLevelTaylorMapProperties K P v η n t s j hj hv hF hsj Y).2.1 h
    have h1 := hg ⟨η h, Y.T.L_le h⟩
    have h2 := Y.taylor_eq_subst_coordSeries ⟨η h, hx⟩ (Y.T.L_le h)
    rw [htj] at h2
    have hcs : HasSubst Y.c := hasSubst_of_constantCoeff_zero fun m => (Y.c_int m).2
    rw [h1, h2, map_subst hcs, evalAt_subst hc0 hc1 ha ⟨‖η h‖, fun I => by
      rw [coeff_map]; exact (E.iso _).trans_le (Y.S.vc.contr h I)⟩]
  have hγΦ : ∀ h : S'.M, γ ((E.i.comp η) h) = Desingularization.NonarchimedeanAnalysis.evalTsum ap (S'.Φ h) := by
    intro h
    have hm : (h : K) ∈ Y.S.M := by rw [← hS'.1]; exact h.2
    rw [hS'.2 ⟨h, hm⟩ h rfl, ← hgΦ ⟨h, hm⟩]
    exact hγ h
  have hconj := hBC K E.Q v (E.i.comp η) hF.vff hF.thick (fun g => by
      rw [AlgHom.comp_apply, E.iso, hv]) n t j hj S' E.big hF.sep ap γ hap1 hγiso hγΦ
  have hNK := hNu K P v η n t s j hj hv hF hsj Y E S' hS' σ hσ
  have hHullSupNormEq := hHull K P v η n t s j hj hv hF hsj Y E S' hS'
  have hN : ∀ (r : ℕ) (c : Fin r → E.Q) (h' : Fin r → S'.M),
      fiberCombinationSupNorm S' hj 0 (fun s => γ (c s)) h' = fiberCombinationSupNorm S' hj 0 c h' := by
    intro r c h'
    have e1 : (fun s => γ (c s)) = fun s => σ (gz (c s)) := rfl
    rw [e1, hNK r (fun s => gz (c s)) h', hHullSupNormEq, hHullSupNormEq]
    exact hgzN r c (fun s => ⟨(h' s).1, trivial⟩)
  set a' : Fin j → E.Q := fun m => ap (Fin.castLE hj m) with ha'def
  have ha' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a' := fun m => hap1 _
  have h0 : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (0 : Fin j → E.Q) := fun m => by simp
  have hbeta : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a' (baseMap S' hj m) = Desingularization.NonarchimedeanAnalysis.evalTsum 0 (baseMap S' hj m) := by
    intro m
    have hb0 := S'.base ⟨Fin.castLE hj m, m.2⟩
    set f := S'.Φ ⟨t (Fin.castLE hj m), S'.base_mem ⟨Fin.castLE hj m, m.2⟩⟩ with hfdef
    have hfb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := ⟨_, fun I => S'.vc.contr _ I⟩
    have hvb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (frameCoeff hj f 0) := Desingularization.SemistableReduction.AffinoidFrames.FiberExpansions.hasBoundedCoeffs_fiberCoeff hj hfb 0
    have e1 : baseMap S' hj m = frameCoeff hj f 0 := rfl
    have htB : t (Fin.castLE hj m) ∈ Y.T.B₀ := by
      rw [Y.B₀_eq]; exact IntermediateField.subset_adjoin _ _ ⟨Fin.castLE hj m, m.2, rfl⟩
    rw [e1, evalAt_zero, ← evalAt_extendVars hj hap1 hvb, ← eq_extendVars_fiberCoeff hj hb0, ← hγΦ]
    rw [← coeff_zero_eq_constantCoeff_apply, Desingularization.SemistableReduction.AffinoidFrames.FiberExpansions.coeff_fiberCoeff, Desingularization.SemistableReduction.AffinoidFrames.FiberExpansions.combinedExponent_zero,
      coeff_zero_eq_constantCoeff_apply, hfdef, S'.vc.const]
    exact (hγ _).trans (hB0' _ htB)
  have hSame : HasSameFiberSupNorms S' hj a' 0 := by
    refine ⟨⟨ha', h0, hbeta⟩, fun r c h' => ?_⟩
    have e1 := hconj r (fun s => γ.symm (c s)) h'
    have e2 := hN r (fun s => γ.symm (c s)) h'
    simp only [AlgEquiv.apply_symm_apply] at e1 e2
    rw [e1, e2]
  have hw := (Y.st.sepE E S' hS' a' 0 ha' h0).2 hSame
  have hwi : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map (E.i : P →+* E.Q) (Y.w m)) := fun m =>
    ⟨1, fun I => by rw [coeff_map]; exact (E.iso _).trans_le ((Y.st.quot.1 m).1 I)⟩
  funext i
  have hcs : HasSubst Y.c := hasSubst_of_constantCoeff_zero fun m => (Y.c_int m).2
  rw [Pi.zero_apply, ← hae i, Y.w_eq i, map_subst hcs, map_extendVars,
    evalAt_subst hc0 hc1 ha (Desingularization.SemistableReduction.AnalyticFrames.FiberBlockHomogeneity.isBounded_extendVars hj (hwi i)), evalAt_extendVars hj hap1 (hwi i)]
  change Desingularization.NonarchimedeanAnalysis.evalTsum a' _ = 0
  rw [hw i, evalAt_zero, constantCoeff_map, (Y.st.quot.1 i).2, map_zero]

end Desingularization.SemistableReduction.AffinoidFrames
