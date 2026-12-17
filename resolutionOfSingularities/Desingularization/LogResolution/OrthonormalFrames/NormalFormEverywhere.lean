import Desingularization.LogResolution.PurelyInseparableApproximation.DeckTransformation
import Desingularization.LogResolution.UniformizationStates.NormComparisonWindow
import Desingularization.LogResolution.IsometricExtensions.FiberSystem
import Desingularization.LogResolution.AbhyankarInequality.SpectralValuation
import Desingularization.LogResolution.OrthonormalFrames.PFiniteValuedFrame
import Desingularization.LogResolution.OrthonormalFrames.IdentitySubstitution
import Desingularization.LogResolution.OrthonormalFrames.ValuationIndependence
import Desingularization.LogResolution.OrthonormalFrames.ValuationPBasis
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.ValuationPBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P] {p n : ℕ}

noncomputable def wholeFieldTangentModel (ι : K →ₐ[k] P) (t : Fin n → K) (Φ : K →ₐ[k] MvPowerSeries (Fin n) P)
    (hΦ : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p ι Φ) : TangentModelData p ι t n where
  M := ⊤
  a := 0
  pow_mem _ := IntermediateField.mem_top
  base_mem _ := IntermediateField.mem_top
  Φ := Φ.comp (IntermediateField.topEquiv (F := k) (E := K)).toAlgHom
  vc :=
    { const := fun h => hΦ.const h.1
      contr := fun h I => hΦ.contr h.1 I
      gen := fun N m c hc => by
        obtain ⟨r, h, a, h1, h2⟩ := hΦ.gen N m c hc
        exact ⟨r, fun s => ⟨h s, IntermediateField.mem_top⟩, a, h1, h2⟩ }
  base m := fun _ _ m' _ => m'.2

lemma hasNormDetectingFibers_at_full_level {ι : K →ₐ[k] P} {t : Fin n → K} (S : TangentModelData p ι t n) : S.HasNormDetectingFibers := by
  classical
  have : IsEmpty (Desingularization.NonarchimedeanAnalysis.FrameIndex n n) := ⟨fun l => absurd l.2 (not_le.2 l.1.2)⟩
  refine ⟨isEmptyElim, fun l => isEmptyElim l, fun G I => ⟨0, ?_⟩⟩
  have hI : I = 0 := Subsingleton.elim _ _
  subst hI
  conv_rhs => rw [MvPolynomial.eq_C_of_isEmpty G]
  simp [MvPowerSeries.algebraMap_apply]

lemma fiberCloseToConstant_at_full_level {ι : K →ₐ[k] P} {t : Fin n → K} (S : TangentModelData p ι t n) (s e' : ℕ) : HasFiberCloseToConstant k p S s e' :=
  ⟨0, one_pos, fun b hb _ hj => absurd hb (not_lt.2 hj)⟩
end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma exists_isLargeValuedField_isometric_card_lt_residueField (hB : FiberSystems.ExistsBigIsometricExtension k) {v : Valuation K ℝ≥0}
    (htr : ∀ c : k, c ≠ 0 → v (algebraMap k K c) = 1) :
    ∃ (P : Type u) (_ : NormedField P) (_ : IsUltrametricDist P) (_ : Algebra k P) (ι : K →ₐ[k] P),
      Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P ∧ (∀ g, ‖ι g‖ = v g) ∧
      (Cardinal.mk (Set.range ι) < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField P) ∧ Cardinal.aleph0 < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField P)) := by
  let φ : K →+* Henselization.SpectralValuation.WithValuationAbs v := (WithAbs.equiv (Henselization.SpectralValuation.absoluteValueOfValuation v)).symm.toRingHom
  let _ : Algebra k (Henselization.SpectralValuation.WithValuationAbs v) := (φ.comp (algebraMap k K)).toAlgebra
  have hn : ∀ c : k, c ≠ 0 → ‖algebraMap k (Henselization.SpectralValuation.WithValuationAbs v) c‖ = 1 := fun c hc => by
    have h1 := htr c hc
    change ((v (algebraMap k K c) : ℝ≥0) : ℝ) = 1
    rw [h1]; rfl
  obtain ⟨Q, i1, i2, i3, i, hQ, hI, hc⟩ := hB (Henselization.SpectralValuation.WithValuationAbs v) hn (max (Cardinal.mk K) Cardinal.aleph0)
  let ι : K →ₐ[k] Q :=
    { (i : Henselization.SpectralValuation.WithValuationAbs v →+* Q).comp φ with commutes' := fun c => i.commutes c }
  refine ⟨Q, i1, i2, i3, ι, hQ, fun g => ?_, ?_, ?_⟩
  · change ‖i (φ g)‖ = _
    rw [hI]
    rfl
  · exact (Cardinal.mk_range_le.trans (le_max_left _ _)).trans_lt hc
  · exact (le_max_right _ _).trans_lt hc
end

section
variable {p : ℕ}

theorem isPBasis_comp_equiv {R : Type u} [CommRing R] {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι']
    [DecidableEq ι'] (σ : ι' ≃ ι) {t : ι → R} (h : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p t) :
    Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (fun i => t (σ i)) := by
  let φ : (ι → Fin p) ≃ (ι' → Fin p) := σ.symm.arrowCongr (Equiv.refl _)
  have hφ : ∀ I i', φ I i' = I (σ i') := fun I i' => by simp [φ, Equiv.arrowCongr_apply]
  have hprod : ∀ I : ι → Fin p, (∏ i', t (σ i') ^ (φ I i' : ℕ)) = ∏ i, t i ^ (I i : ℕ) := by
    intro I
    simp only [hφ]
    exact Equiv.prod_comp σ (fun i => t i ^ (I i : ℕ))
  have hsum : ∀ c : (ι' → Fin p) → R, (∑ I', (∏ i', t (σ i') ^ (I' i' : ℕ)) * c I' ^ p) =
      ∑ I, (∏ i, t i ^ (I i : ℕ)) * c (φ I) ^ p := by
    intro c
    refine (Equiv.sum_comp φ (fun I' => (∏ i', t (σ i') ^ (I' i' : ℕ)) * c I' ^ p)).symm.trans ?_
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [hprod]
  intro f
  obtain ⟨a, ha, hu⟩ := h f
  refine ⟨fun I' => a (φ.symm I'), ?_, ?_⟩
  · show f = ∑ I', (∏ i', t (σ i') ^ (I' i' : ℕ)) * (a (φ.symm I')) ^ p
    rw [hsum]
    simp only [Equiv.symm_apply_apply]
    exact ha
  · intro b hb
    have hb' : f = ∑ I', (∏ i', t (σ i') ^ (I' i' : ℕ)) * b I' ^ p := hb
    rw [hsum] at hb'
    have h2 := hu (fun I => b (φ I)) hb'
    funext I'
    rw [← h2]
    simp

lemma finAppend_eq_sumElim_finSumFinEquiv_symm {R : Type u} {m m' : ℕ} (x : Fin m → R) (y : Fin m' → R) :
    Fin.append x y = fun i => Sum.elim x y (finSumFinEquiv.symm i) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

theorem isPBasis_finAppend_of_sumElim {R : Type u} [CommRing R] {m m' : ℕ} {x : Fin m → R} {y : Fin m' → R}
    (h : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Sum.elim x y)) : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Fin.append x y) := by
  rw [finAppend_eq_sumElim_finSumFinEquiv_symm]
  exact isPBasis_comp_equiv finSumFinEquiv.symm h

end

section
variable {K : Type u} [Field K]

lemma seqOfFin_finAppend_of_lt {m m' : ℕ} (x : Fin m → K) (y : Fin m' → K) (i : ℕ) (hi : i < m) :
    seqOfFin (Fin.append x y) i = x ⟨i, hi⟩ := by
  unfold seqOfFin
  rw [dif_pos (by omega)]
  exact Fin.append_left x y ⟨i, hi⟩

lemma seqOfFin_finAppend_add {m m' : ℕ} (x : Fin m → K) (y : Fin m' → K) (i : ℕ) :
    seqOfFin (Fin.append x y) (m + i) = seqOfFin y i := by
  unfold seqOfFin
  by_cases hi : i < m'
  · rw [dif_pos (by omega), dif_pos hi]
    exact Fin.append_right x y ⟨i, hi⟩
  · rw [dif_neg (by omega), dif_neg hi]
end

section
variable {k : Type u} [Field k] {p : ℕ}

theorem existsInitialState_of_existsVirtualCoordinatesPolydisc [Fact p.Prime] [CharP k p] (hD : ExistsVirtualCoordinatesPolydisc k p) (hB : FiberSystems.ExistsBigIsometricExtension k) : ExistsInitialState k p := by
  intro K _ _ v G htr hvff hth hN hcork
  obtain ⟨a, b, c, d, M, sI, W, x', s', t'', h1, h2, h3, h4, h5⟩ := hN
  have h3' := h5
  let G' : GroundField p K v :=
    { kap := G.kap, e := a + d, s := Fin.append sI s', pb := isPBasis_finAppend_of_sumElim h2, fg := G.fg, triv := G.triv }
  let tt : Fin (a + (b + (c + (d + M)))) → K :=
    Fin.append (fun i => (sI i : K)) (Fin.append W (Fin.append x' (Fin.append (fun i => (s' i : K)) t'')))
  have hsep : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p tt := by
    let σ : Fin (a + (b + (c + (d + M)))) ≃ Fin a ⊕ (Fin b ⊕ (Fin c ⊕ (Fin d ⊕ Fin M))) :=
      finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) (finSumFinEquiv.symm.trans
        (Equiv.sumCongr (Equiv.refl _) (finSumFinEquiv.symm.trans
          (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv.symm)))))
    have e : tt = fun i => (Sum.elim (fun i => (sI i : K)) (Sum.elim W (Sum.elim x'
        (Sum.elim (fun i => (s' i : K)) t'')))) (σ i) := by
      funext i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp [tt, σ]
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp [tt, σ]
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp [tt, σ]
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp [tt, σ]
      · simp [tt, σ]
    rw [e]
    exact isPBasis_comp_equiv σ h1
  have hW : ∀ i : Fin b, seqOfFin tt (a + (i : ℕ)) = W i := fun i => by
    simp only [tt, seqOfFin_finAppend_add, seqOfFin_finAppend_of_lt _ _ _ i.2]
  have hx : ∀ i : Fin c, seqOfFin tt (a + b + (i : ℕ)) = x' i := fun i => by
    simp only [tt, add_assoc, seqOfFin_finAppend_add, seqOfFin_finAppend_of_lt _ _ _ i.2]
  have hs : ∀ i : Fin (a + d), ((G'.s i : G.kap) : K) =
      if (i : ℕ) < a then seqOfFin tt i else seqOfFin tt (a + b + c + ((i : ℕ) - a)) := by
    intro i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [G', Fin.append_left, Fin.val_castAdd, i.2, if_true, tt, seqOfFin_finAppend_of_lt _ _ _ i.2]
    · have h0 : ¬ ((Fin.natAdd a i : ℕ) < a) := by simp
      rw [if_neg h0]
      have h1 : a + b + c + ((Fin.natAdd a i : ℕ) - a) = a + (b + (c + (i : ℕ))) := by simp; omega
      simp only [G', Fin.append_right, h1, tt, seqOfFin_finAppend_add, seqOfFin_finAppend_of_lt _ _ _ i.2]
  have hM : 0 < M := by
    haveI : CharP K p := Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.charP_of_charP (k := k)
    haveI : CharP G.kap p := (RingHom.charP_iff_charP (algebraMap G.kap K) p).2 inferInstance
    have hK : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.HasPDegree p K (a + d + b + c + M) := by
      have h : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.HasPDegree p K (a + (b + (c + (d + M)))) := ⟨tt, hsep⟩
      rwa [show a + (b + (c + (d + M))) = a + d + b + c + M by omega] at h
    exact pos_of_rationalRank_add_residueTrdeg_lt_trdeg G.kap G.fg G.triv ⟨Fin.append sI s', isPBasis_finAppend_of_sumElim h2⟩ hK h5
      (multiplicativelyIndependentValues_of_isValueGroupModPBasis h4) hcork
  have hsn : a + b + c ≤ a + (b + (c + (d + M))) := by omega
  have hgr : Desingularization.NonarchimedeanAnalysis.IsGradedPBasis v p tt (a + b + c) := by
    have key : ∀ j : Fin (a + b + c), tt (Fin.castLE hsn j) = Sum.elim (Sum.elim (fun i => (sI i : K)) W) x'
        ((finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _))) j) := by
      have hv : ∀ j : Fin (a + b + c), tt (Fin.castLE hsn j) = seqOfFin tt (j : ℕ) := fun j => by
        unfold seqOfFin
        rw [dif_pos (lt_of_lt_of_le j.2 hsn)]
        rfl
      intro j
      rw [hv]
      refine Fin.addCases (fun j' => ?_) (fun k => ?_) j
      · refine Fin.addCases (fun i => ?_) (fun w => ?_) j'
        · simp only [Fin.val_castAdd, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd,
            Equiv.sumCongr_apply, Sum.map_inl, Sum.elim_inl]
          exact seqOfFin_finAppend_of_lt _ _ _ i.2
        · simp only [Fin.val_castAdd, Fin.val_natAdd, Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd,
            finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inl, Sum.elim_inl, Sum.elim_inr]
          exact hW w
      · simp only [Fin.val_natAdd, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd,
          Equiv.sumCongr_apply, Sum.map_inr, Sum.elim_inr, Equiv.refl_apply]
        exact hx k
    let σ0 : Desingularization.NonarchimedeanAnalysis.FinBelow (a + (b + (c + (d + M)))) (a + b + c) ≃ Fin (a + b + c) :=
      { toFun := fun m => ⟨m.1, m.2⟩
        invFun := fun j => ⟨Fin.castLE hsn j, j.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hG := isValuationPBasis_comp_equiv (σ0.trans (finSumFinEquiv.symm.trans
      (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _)))) (isValuationPBasis_sumElim h3 h4)
    have hfun : (fun m : Desingularization.NonarchimedeanAnalysis.FinBelow (a + (b + (c + (d + M)))) (a + b + c) => tt m.1) = fun m =>
        Sum.elim (Sum.elim (fun i => (sI i : K)) W) x' ((σ0.trans (finSumFinEquiv.symm.trans
          (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _)))) m) := by
      funext m
      exact key (σ0 m)
    rw [← hfun] at hG
    exact hG
  have hF : ValuedPBasisFrame k p v G' tt (a + b + c) d := by
    refine ⟨hvff, hth, hsep, hgr, by omega, ⟨a, b, c, rfl, by omega, by omega, hs, ?_, ?_⟩⟩
    · intro cc hck hc
      simp only [hW, hx]
      exact valuation_sum_residue_value_monomials_eq_sup G.kap G.triv h3' (multiplicativelyIndependentValues_of_isValueGroupModPBasis h4) cc hck hc
    · intro bb hbb
      simp only [hx, map_prod, map_zpow₀] at hbb
      exact (multiplicativelyIndependentValues_of_isValueGroupModPBasis h4).2 bb hbb
  refine ⟨G', rfl, _, tt, a + b + c, d, hF, ?_⟩
  obtain ⟨P, i1, i2, i3, ι, hBig, hι, hsm⟩ := exists_isLargeValuedField_isometric_card_lt_residueField hB htr
  have hPF := Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.isPFiniteValued hF htr
  obtain ⟨⟨Φ, hΦ⟩, -⟩ := hD K v hPF (Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.hasBoundedDerivations hF) _ tt (Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.isSeparatingBasis hF) P hBig ι hι
  let S := wholeFieldTangentModel ι tt Φ hΦ
  exact ⟨P, i1, i2, i3, ι, hBig, hι, hsm, S, hasNormDetectingFibers_at_full_level S, fiberCloseToConstant_at_full_level S _ _⟩

theorem hasNormalFormEverywhere : HasNormalFormEverywhere k p := by
  intro K P _ _ _ _ _ v G η _ _ _ _ n t j hj S _
  exact ⟨_, _, IdentityCoordinates.isQuotientCoordinates_whole_X S hj⟩

end
end Desingularization.LogResolution.DeckTransformations.ValuationPBasis
