import Foliation.AllRanks.Local.TerminalCase.LatticeTransportToTwistedTower

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open Curves.Local.Derivations Foliation.AllRanks.Local.DenseDecomposition DenseDecomposition Local.Statement Statement Foliation.Statement

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

theorem exists_derivation_cast_of_eq {L L' : IntermediateField k Ω} (h : L = L') (τ : Derivation k L' L') :
    ∃ D : Derivation k L L, ∀ s : L, ((D s : L) : Ω) = derivationToFun τ (s : Ω) := by
  subst h
  exact ⟨τ, fun s => by rw [derivationToFun, dif_pos s.2]⟩

theorem exists_extension_mem_lam_of_dsharp_mem_lam (hstd : IsStandardFramedSetup K F) (S3 : Curves.Local.NormalModule.DenseBlockData F) (hDF : IsStandardDenseData S3) (hL1 : S3.IsInfiniteBreadthBlock) (C : ℝ)
    (zd : BlockData Ω S3.trdeg) (cc : TowerChart F S3.towerSnocDense) (hCB : S3.IsCoeffBound C) (hAdm : S3.IsAdmissibleChart C C zd cc)
    (hzd : S3.IsValidDenseData zd) (D0 : Derivation k Ω Ω) (hD : ∀ a : algClosureInCompletion K, ((S3.derivation a : algClosureInCompletion K) : Ω) = D0 a)
    (Dsh : Derivation k S3.towerTopField S3.towerTopField) (hDshv : ∀ a : S3.towerTopField, ((Dsh a : S3.towerTopField) : Ω) = S3.sharpDerivationFn zd C a)
    (hDshL : Dsh ∈ cc.restrict.logDerivations)
    (hDshu : ∀ (p : S3.tower.Index) (s : S3.towerTopField), (s : Ω) = cc.restrict.normalizedCoord p → ((Dsh s : S3.towerTopField) : Ω) ∈ normLtOneInSubalgebra (cc.restrict.stageRing S3.tower.numBlocks))
    (hDz : ∀ l, S3.derivationFn (S3.denseCoordinate zd l) ∈ normLtOneInSubalgebra (cc.stageRing S3.towerSnocDense.numBlocks))
    (hN : F.valuePow (S3.minDenseExponent zd - C - S3.thickExponentDefect cc) ∈ cc.stageRing 0) (hNpos : 0 < S3.minDenseExponent zd - C - S3.thickExponentDefect cc)
    (hNg : S3.minDenseExponent zd - C - S3.thickExponentDefect cc ∈ divisibleValueGroup K) :
    ∃ V : Derivation k S3.denseTopField S3.denseTopField,
      (∀ a : S3.denseTopField, ((V a : S3.denseTopField) : Ω) = D0 a) ∧ V ∈ cc.logDerivations ∧
      (∀ (p : S3.towerSnocDense.Index) (s : S3.denseTopField), (s : Ω) = cc.normalizedCoord p → ((V s : S3.denseTopField) : Ω) ∈ normLtOneInSubalgebra (cc.stageRing S3.towerSnocDense.numBlocks)) ∧
      ∃ W ∈ cc.logDerivations, ∀ a : S3.denseTopField,
        ((V a : S3.denseTopField) : Ω) - (S3.sharpDerivationDenseFn zd C a + ∑ i, D0 (S3.denseCoordinate zd i) * ((S3.partialDenseCoordinate cc i a : S3.denseTopField) : Ω)) =
          F.valuePow (S3.minDenseExponent zd - C - S3.thickExponentDefect cc) * ((W a : S3.denseTopField) : Ω) := by
  classical
  have hF : F.IsMonomialFrame := hstd.2
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hL7, -, -, -, -, -, hL10, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -⟩ := allStatements_of_std K F hstd
  set N := S3.minDenseExponent zd - C - S3.thickExponentDefect cc with hNdef
  have hTz : S3.towerSnocDense.IsBlockTower F := (S3.tower.isTower_snoc_iff S3.denseBlock F).2 ⟨hDF.maxThick.1, hL1.1⟩
  have hc : cc.IsTowerChart := hAdm.isChart
  have hLz : S3.denseTopField = algClosureInCompletion K := hL1.2.2
  have hLJLz : S3.towerTopField ≤ S3.denseTopField := Curves.Local.BoundedCase.topField_le_snoc_topField S3.tower S3.denseBlock
  have hKa : ∀ {a : Ω}, a ∈ S3.denseTopField → a ∈ algClosureInCompletion K := fun h => hLz ▸ h

  obtain ⟨V, hV⟩ := exists_derivation_cast_of_eq hLz S3.derivation
  have hVD : ∀ a : S3.denseTopField, ((V a : S3.denseTopField) : Ω) = S3.derivationFn a := fun a => hV a
  have hDf0 : ∀ {a : Ω}, a ∈ algClosureInCompletion K → S3.derivationFn a = D0 a := fun {a} ha => by
    unfold Curves.Local.NormalModule.DenseBlockData.derivationFn; rw [Curves.Local.BoundedCase.derivationToFun_apply_of_mem _ ha]; exact hD ⟨a, ha⟩

  have L3 := Foliation.AllRanks.Local.DenseDecomposition.framesOnAdmissibleChart K F S3 hDF hL1 C C zd cc hCB (Or.inr rfl) hAdm
  obtain ⟨-, L3b, L3c⟩ := L3
  have L4 := (Foliation.AllRanks.Local.DenseDecomposition.denseBlockDerivationDecomposition K F S3 hDF hL1 C zd hCB hzd).1
  obtain ⟨θ, hθL, hθv⟩ := (Foliation.AllRanks.Local.DenseDecomposition.sharpDerivationApproximation K F S3 hDF hL1 C zd hCB).2.2 C cc (Or.inr rfl) hAdm
  have hxN : F.valuePow N * F.valuePow (-N) = 1 := by rw [mul_comm]; exact Curves.Local.NormalModule.xpow_neg_mul_xpow hF hNg

  have hθN : ∀ a : S3.denseTopField, F.valuePow N * ((θ a : S3.denseTopField) : Ω) =
      ∑ e : S3.FlatCoordIndex, S3.coeff e * derivationToFun (S3.basisDerivationKillingDenseCoords zd e) a - S3.sharpDerivationDenseFn zd C a := by
    intro a; rw [hθv a, ← mul_assoc, hxN, one_mul]

  have hdz : ∀ (l : Fin S3.trdeg) (a : S3.denseTopField), ((S3.partialDenseCoordinate cc l a : S3.denseTopField) : Ω) = F.valuePow (zd.radius l) * S3.partialDenseFn l a :=
    fun l a => (L3c l).2.2 a
  have hDdec : ∀ a : S3.denseTopField, S3.derivationFn a = ∑ e : S3.FlatCoordIndex, S3.coeff e * derivationToFun (S3.basisDerivationKillingDenseCoords zd e) a +
      ∑ l, S3.derivationFn (S3.denseCoordinate zd l) * ((S3.partialDenseCoordinate cc l a : S3.denseTopField) : Ω) := by
    intro a
    rw [L4 ⟨a, hKa a.2⟩]
    simp only [hdz]

  have hT : S3.tower.IsBlockTower F := hDF.maxThick.1
  have hcr : cc.restrict.IsTowerChart := ((TowerChart.isChart_snoc_iff cc).1 hc).1
  have hζ : ∀ q, S3.denseCoordinate zd q = cc.normalizedCoord (S3.tower.lastIdx S3.denseBlock q) := fun q => by
    rw [cc.u_lastIdx q, hAdm.lastBlockData_eq]; rfl
  have hζL : ∀ q, S3.denseCoordinate zd q ∈ S3.denseTopField := fun q => by
    rw [hζ]; exact coord_mem_L_top hstd hTz hc (.inr (.inr _))
  have hDf0ζ : ∀ i, D0 (S3.denseCoordinate zd i) = S3.derivationFn (S3.denseCoordinate zd i) := fun i => (hDf0 (hKa (hζL i))).symm

  have hform : ∀ a : S3.denseTopField, ((V a : S3.denseTopField) : Ω) - (S3.sharpDerivationDenseFn zd C a +
      ∑ i, D0 (S3.denseCoordinate zd i) * ((S3.partialDenseCoordinate cc i a : S3.denseTopField) : Ω)) = F.valuePow N * ((θ a : S3.denseTopField) : Ω) := by
    intro a
    rw [hVD, hDdec, hθN]
    simp only [hDf0ζ]
    ring

  have hLJv : ∀ {s : Ω} (hs : s ∈ S3.towerTopField), S3.derivationFn s = S3.sharpDerivationFn zd C s + F.valuePow N * derivationToFun θ s := by
    intro s hs
    have hsz : s ∈ S3.denseTopField := hLJLz hs
    rw [Curves.Local.BoundedCase.derivationToFun_apply_of_mem θ hsz, hθN ⟨s, hsz⟩]
    have hZ : ∀ e, derivationToFun (S3.basisDerivationKillingDenseCoords zd e) s = derivationToFun (S3.basisDerivation e) s := fun e => by
      rw [(L3b e).1 ⟨s, hs⟩, Curves.Local.BoundedCase.derivationToFun_apply_of_mem _ hs]
    have hdz0 : ∀ l, ((S3.partialDenseCoordinate cc l ⟨s, hsz⟩ : S3.denseTopField) : Ω) = 0 := fun l => by
      rw [hdz l ⟨s, hsz⟩]; simp only [(L3c l).1 ⟨s, hs⟩, mul_zero]
    have e1 := hDdec ⟨s, hsz⟩
    simp only [hdz0, mul_zero, Finset.sum_const_zero, add_zero] at e1
    have e2 : S3.sharpDerivationDenseFn zd C s = S3.sharpDerivationFn zd C s := by
      unfold Curves.Local.NormalModule.DenseBlockData.sharpDerivationDenseFn Curves.Local.NormalModule.DenseBlockData.sharpDerivationFn; simp only [hZ]
    rw [e2]
    change S3.derivationFn s = _
    rw [e1]; ring

  have hDζz : ∀ l, S3.derivationFn (S3.denseCoordinate zd l) ∈ S3.denseTopField := fun l => hLz ▸ Curves.Local.BoundedCase.derivationToFun_mem S3.derivation _
  have hxNz : F.valuePow N ∈ S3.denseTopField := hLz ▸ hF.valuePow_mem N hNg
  set Y : Derivation k S3.denseTopField S3.denseTopField := Curves.Local.BoundedCase.derivationExtendKillingAdjoined cc Dsh +
    (∑ l, (⟨S3.derivationFn (S3.denseCoordinate zd l), hDζz l⟩ : S3.denseTopField) • S3.partialDenseCoordinate cc l) + (⟨F.valuePow N, hxNz⟩ : S3.denseTopField) • θ with hY
  have hYv : ∀ s : Ω, derivationToFun Y s = derivationToFun (Curves.Local.BoundedCase.derivationExtendKillingAdjoined cc Dsh) s +
      ∑ l, S3.derivationFn (S3.denseCoordinate zd l) * derivationToFun (S3.partialDenseCoordinate cc l) s + F.valuePow N * derivationToFun θ s := by
    intro s
    rw [hY, Curves.Local.BoundedCase.derivationToFun_add, Curves.Local.BoundedCase.derivationToFun_add, Curves.Local.BoundedCase.derivationToFun_sum, Curves.Local.BoundedCase.derivationToFun_smul]
    simp only [Curves.Local.BoundedCase.derivationToFun_smul]
  have hVY : V = Y := by
    refine Curves.Local.BoundedCase.derivation_eq_of_eq_on_coord hstd hL10 hTz hc fun e => ?_
    have hm : cc.coord e ∈ S3.denseTopField := coord_mem_L_top hstd hTz hc e
    rw [Curves.Local.BoundedCase.derivationToFun_apply_of_mem V hm, hVD ⟨_, hm⟩, hYv]
    change S3.derivationFn (cc.coord e) = _

    have hold : ∀ s : Ω, s ∈ S3.towerTopField → S3.derivationFn s = derivationToFun (Curves.Local.BoundedCase.derivationExtendKillingAdjoined cc Dsh) s +
        ∑ l, S3.derivationFn (S3.denseCoordinate zd l) * derivationToFun (S3.partialDenseCoordinate cc l) s + F.valuePow N * derivationToFun θ s := by
      intro s hs
      have hsz : s ∈ S3.denseTopField := hLJLz hs
      rw [Curves.Local.BoundedCase.derivationExtendKillingAdjoined_apply_baseField hstd hL10 hTz hc Dsh hs, Curves.Local.BoundedCase.derivationToFun_apply_of_mem Dsh hs, hDshv ⟨s, hs⟩, hLJv hs]
      have h0 : ∀ l, derivationToFun (S3.partialDenseCoordinate cc l) s = 0 := fun l => by
        rw [Curves.Local.BoundedCase.derivationToFun_apply_of_mem _ hsz, hdz l ⟨s, hsz⟩]; simp only [(L3c l).1 ⟨s, hs⟩, mul_zero]
      simp only [h0, mul_zero, Finset.sum_const_zero, add_zero]
    rcases e with i | j | p
    · exact hold _ (coord_mem_L_top hstd hT hcr (.inl i))
    · exact hold _ (coord_mem_L_top hstd hT hcr (.inr (.inl j)))
    · rcases S3.tower.snoc_idx_cases S3.denseBlock p with ⟨p', rfl⟩ | ⟨q, rfl⟩
      · have e' : cc.coord (.inr (.inr (S3.tower.castSuccIdx S3.denseBlock p'))) = cc.restrict.coord (.inr (.inr p')) :=
          cc.u_castSuccIdx p'
        rw [e']
        exact hold _ (coord_mem_L_top hstd hT hcr (.inr (.inr p')))
      · have hs : cc.coord (.inr (.inr (S3.tower.lastIdx S3.denseBlock q))) = S3.denseCoordinate zd q := (hζ q).symm
        rw [hs]
        have hz0 := Curves.Local.BoundedCase.derivationExtendKillingAdjoined_apply_adjoinedCoord hstd hL10 hTz hc Dsh q
        rw [← hζ q] at hz0
        have hθ0 : derivationToFun θ (S3.denseCoordinate zd q) = 0 := by
          rw [Curves.Local.BoundedCase.derivationToFun_apply_of_mem θ (hζL q)]
          have h1 := hθN ⟨_, hζL q⟩
          have hZ0 : ∀ e, derivationToFun (S3.basisDerivationKillingDenseCoords zd e) (S3.denseCoordinate zd q) = 0 := fun e => (L3b e).2.1 q
          have h2 : S3.sharpDerivationDenseFn zd C (S3.denseCoordinate zd q) = 0 := by
            unfold Curves.Local.NormalModule.DenseBlockData.sharpDerivationDenseFn; simp only [hZ0, mul_zero, Finset.sum_const_zero]
          simp only [hZ0, mul_zero, Finset.sum_const_zero, h2, sub_zero] at h1
          have hne := hF.valuePow_ne_zero N hNg
          exact (mul_eq_zero.1 h1).resolve_left hne
        have hbd : ∀ l, derivationToFun (S3.partialDenseCoordinate cc l) (S3.denseCoordinate zd q) = if l = q then 1 else 0 := by
          intro l
          rw [Curves.Local.BoundedCase.derivationToFun_apply_of_mem _ (hζL q)]
          have := isBasisDerivation_basisDerivation hL10 hTz hc (.inr (.inr (S3.tower.lastIdx S3.denseBlock l)))
            (.inr (.inr (S3.tower.lastIdx S3.denseBlock q))) ⟨_, hζL q⟩ (hζ q)
          rw [show S3.partialDenseCoordinate cc l = cc.basisDerivation (.inr (.inr (S3.tower.lastIdx S3.denseBlock l))) from rfl, this]
          by_cases hlq : l = q
          · subst hlq; simp
          · rw [if_neg, if_neg hlq]
            intro h; exact hlq (S3.tower.lastIdx_injective S3.denseBlock (by simpa using h))
        rw [hz0, hθ0]
        simp only [hbd, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, zero_add,
          add_zero]
  have hYL : Y ∈ cc.logDerivations := by
    refine add_mem_Lam (add_mem_Lam (Curves.Local.BoundedCase.derivationExtendKillingAdjoined_mem_Lam hstd hL10 hTz hc hL7 hDshL) ?_) ?_
    · refine sum_mem_Lam _ _ fun l _ => smul_mem_Lam_of_memChartRing ((hL10 _ hTz cc hc).2.1 _) ?_
      exact (hDz l).1
    · exact smul_mem_Lam_of_memChartRing hθL (Curves.Local.NormalModule.chart_R_mono cc (Nat.zero_le _) hN)

  have hRn : ∀ {x : Ω}, x ∈ cc.stageRing S3.towerSnocDense.numBlocks → ‖x‖ ≤ 1 := fun hx =>
    (((hL7 S3.towerSnocDense hTz cc hc).2 S3.towerSnocDense.numBlocks le_rfl).1 hx).2
  have hxN1 : ‖F.valuePow N‖ < 1 := by
    rw [Curves.Local.BoundedCase.norm_xpow_eq_exp hF hNg]; exact (Real.exp_lt_exp.2 (by linarith : -N < 0)).trans_eq Real.exp_zero
  have hxNR : F.valuePow N ∈ cc.stageRing S3.towerSnocDense.numBlocks := Curves.Local.NormalModule.chart_R_mono cc (Nat.zero_le _) hN
  refine ⟨V, fun a => by rw [hVD]; exact hDf0 (hKa a.2), by rw [hVY]; exact hYL, fun p s hs => ?_, θ, hθL, hform⟩
  rw [hVD]
  rcases S3.tower.snoc_idx_cases S3.denseBlock p with ⟨p', rfl⟩ | ⟨q, rfl⟩
  · have huR : cc.normalizedCoord (S3.tower.castSuccIdx S3.denseBlock p') ∈ cc.stageRing S3.towerSnocDense.numBlocks :=
      Curves.Local.NormalModule.chart_R_mono cc (S3.tower.castSuccIdx S3.denseBlock p').1.isLt (Curves.Local.NormalModule.chart_u_mem_R_succ cc _)
    have hs' : (s : Ω) = cc.restrict.normalizedCoord p' := hs.trans (cc.u_castSuccIdx p')
    have hsJ : (s : Ω) ∈ S3.towerTopField := by rw [hs']; exact coord_mem_L_top hstd hT hcr (.inr (.inr p'))
    rw [hLJv hsJ, ← hDshv ⟨s, hsJ⟩]
    have h1 := hDshu p' ⟨s, hsJ⟩ hs'
    have h1R : ((Dsh ⟨s, hsJ⟩ : S3.towerTopField) : Ω) ∈ cc.stageRing S3.towerSnocDense.numBlocks := Curves.Local.BoundedCase.restr_R_subset_snoc_R hstd hL10 hTz hc _ h1.1
    have hθs : derivationToFun θ s ∈ cc.stageRing S3.towerSnocDense.numBlocks := by
      rw [Curves.Local.BoundedCase.derivationToFun_apply_of_mem θ s.2]
      exact hθL.1 s (by rw [hs]; exact huR)
    exact ⟨add_mem h1R (mul_mem hxNR hθs),
      Curves.Local.BoundedCase.ultrametric_norm_add_lt_one h1.2 (Curves.Local.BoundedCase.norm_mul_lt_one_of_lt_of_le hxN1 (hRn hθs))⟩
  · have : (s : Ω) = S3.denseCoordinate zd q := hs.trans (hζ q).symm
    rw [show S3.derivationFn (s : Ω) = S3.derivationFn (S3.denseCoordinate zd q) by rw [this]]
    exact hDz q

end Foliation.AllRanks.Local.TerminalCase
