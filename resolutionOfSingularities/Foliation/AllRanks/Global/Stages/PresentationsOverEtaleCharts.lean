import Foliation.AllRanks.Global.Stages.TensorEvaluationPresentation

noncomputable section

universe u v w

namespace Foliation.AllRanks.Global.Stages

open Resolution Stages MvPolynomial

theorem etalePairsZigzagConnected_holds : EtalePairsZigzagConnected.{v} := by
  intro A B A₂ B₂ _ _ _ _ _ _ _ _ ρ n n₂ δ cT pi b δ₂ b₂ hP hP₂ hEtA hEtB hcomm hδ D0 D0₂ hD hD₂ y _
  have e1 : D0 = canonicalPresentationAction δ := isPresentationAction_unique hD (isPresentationAction_canonicalPresentationAction δ)
  have e2 : D0₂ = canonicalPresentationAction δ₂ := isPresentationAction_unique hD₂ (isPresentationAction_canonicalPresentationAction δ₂)
  subst e1 e2
  have hN : IsNoetherianRing A₂ := hP₂.isNoetherianRing_source
  have hrat := hP₂.natCast_isUnit
  have hbrk := hP₂.lie_eq_sum
  letI iAB₂ : Algebra A B₂ := ((algebraMap A₂ B₂).comp (algebraMap A A₂)).toAlgebra
  haveI : IsScalarTower A A₂ B₂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let fB : B →ₐ[A] B₂ := { algebraMap B B₂ with commutes' := fun a => hcomm a }
  let tA : TensorProduct A B A₂ →ₐ[A] B₂ :=
    Algebra.TensorProduct.productMap fB (IsScalarTower.toAlgHom A A₂ B₂)
  letI iCB : Algebra (TensorProduct A B A₂) B₂ := tA.toRingHom.toAlgebra
  have htA : ∀ c, algebraMap (TensorProduct A B A₂) B₂ c = tA c := fun _ => rfl
  have htA' : ∀ (x : B) (a : A₂), tA (x ⊗ₜ[A] a) = algebraMap B B₂ x * algebraMap A₂ B₂ a := fun _ _ => rfl
  haveI : IsScalarTower B (TensorProduct A B A₂) B₂ := IsScalarTower.of_algebraMap_eq (fun x => by
    rw [htA, Algebra.TensorProduct.algebraMap_apply, htA', map_one, mul_one]
    rfl)
  obtain ⟨f, hfy, hstd⟩ := exists_isStandardEtale_localization (R := B) (C := TensorProduct A B A₂) y
  let P : StandardEtalePresentation (TensorProduct A B A₂) (Localization.Away f) :=
    hstd.nonempty_standardEtalePresentation.some
  let evC : MvPolynomial (Fin n) A₂ →+* TensorProduct A B A₂ := evalTensor (A := A) (A₂ := A₂) b
  have hsurj : Function.Surjective evC := evalTensor_surjective b hP.adjoin_eq_top
  have hker : RingHom.ker evC = (presentationKer (A := A) b).map (MvPolynomial.map (algebraMap A A₂)) :=
    ker_evalTensor b hP.adjoin_eq_top
  have hCS : ∀ c, algebraMap (TensorProduct A B A₂) (Localization.Away f) c =
      algebraMap B₂ (Localization.Away f) (tA c) := fun c => by
    rw [IsScalarTower.algebraMap_apply (TensorProduct A B A₂) B₂ (Localization.Away f), htA]
  have hA : ∀ a, algebraMap A₂ (Localization.Away f) a = standardEtaleEvalBase (S := Localization.Away f) evC (C a) := by
    intro a
    show _ = algebraMap (TensorProduct A B A₂) (Localization.Away f) (evalTensor b (C a))
    rw [evalTensor_C, hCS, htA', map_one, one_mul, IsScalarTower.algebraMap_apply A₂ B₂ (Localization.Away f)]
  have hbS : ∀ j, standardEtaleEvalBase (S := Localization.Away f) evC (X j) =
      algebraMap B₂ (Localization.Away f) (algebraMap B B₂ (b j)) := by
    intro j
    show algebraMap (TensorProduct A B A₂) (Localization.Away f) (evalTensor b (X j)) = _
    rw [evalTensor_X, hCS, htA', map_one, mul_one]
  obtain ⟨h, hh⟩ := Polynomial.map_surjective evC hsurj P.f
  obtain ⟨gt, hg⟩ := Polynomial.map_surjective evC hsurj P.g
  have hfu : IsUnit (algebraMap B₂ (Localization.AtPrime y) f) :=
    IsLocalization.map_units (Localization.AtPrime y) (⟨f, hfy⟩ : y.primeCompl)
  let κ : Localization.Away f →+* Localization.AtPrime y := IsLocalization.Away.lift f hfu
  have hκ : κ.comp (algebraMap B₂ (Localization.Away f)) = algebraMap B₂ (Localization.AtPrime y) :=
    IsLocalization.Away.lift_comp _ _
  have hκ' : ∀ z, κ (algebraMap B₂ (Localization.Away f) z) = algebraMap B₂ (Localization.AtPrime y) z :=
    fun z => IsLocalization.Away.lift_eq _ _ _

  have Za : MoveZigzag (presentationPointedDatum cT (canonicalPresentationAction δ) b ((algebraMap B₂ (Localization.AtPrime y)).comp (algebraMap B B₂)))
      (mvPolynomialKerPointedDatum δ₂ (fun a a' c => algebraMap A A₂ (cT a a' c)) evC κ) := by
    have hπ : (κ.comp (standardEtaleEvalBase (S := Localization.Away f) evC)).comp (MvPolynomial.map (algebraMap A A₂)) =
        ((algebraMap B₂ (Localization.AtPrime y)).comp (algebraMap B B₂)).comp
          (MvPolynomial.aeval (R := A) b).toRingHom := by
      refine RingHom.ext (fun p => ?_)
      show κ (algebraMap (TensorProduct A B A₂) (Localization.Away f)
        (evalTensor b (MvPolynomial.map (algebraMap A A₂) p))) = _
      rw [evalTensor_map, hCS, hκ', htA', map_one, mul_one]
      rfl
    have hm := isBaseChangeMove_presentationBaseChange (D2 := canonicalPresentationAction δ₂) (cT := cT) (isPresentationAction_canonicalPresentationAction δ) (isPresentationAction_canonicalPresentationAction δ₂) hδ b
      ((algebraMap B₂ (Localization.AtPrime y)).comp (algebraMap B B₂))
      (κ.comp (standardEtaleEvalBase (S := Localization.Away f) evC)) hπ
    have heq : presentationBaseChange cT (canonicalPresentationAction δ₂) b (κ.comp (standardEtaleEvalBase (S := Localization.Away f) evC)) =
        mvPolynomialKerPointedDatum δ₂ (fun a a' c => algebraMap A A₂ (cT a a' c)) evC κ := by
      simp only [presentationBaseChange, mvPolynomialKerPointedDatum, mvPolynomialPresentationDatum, hker]
    rw [heq] at hm
    exact zigzag_of_isMove (presentationPointedDatum_ok hP (isPresentationAction_canonicalPresentationAction δ) _) (mvPolynomialKerPointedDatum_ok evC κ hN hrat hbrk) (Or.inl hm)

  have Zb := zigzag_mvPolynomialKer_standardEtaleAdjoined evC hsurj P κ hA hh hg hN hrat hbrk
  have hsurj0 := (ker_eval_eq_standardEtaleAdjoinedRelIdeal_and_surjective evC hsurj P hA hh hg (isUnit_aeval_standardEtaleAdjoinedPoint_standardEtaleDenominator evC P hA hh hg)).2
  obtain ⟨⟨xt, fk⟩, hx⟩ := IsLocalization.mk'_surjective (Submonoid.powers f) P.x
  obtain ⟨k, hk⟩ := fk.2
  let c₂ : Fin (n₂ + 2) → B₂ := Fin.snoc (Fin.snoc b₂ xt : Fin (n₂ + 1) → B₂) f
  let wE : Fin (n₂ + 2) → Localization.Away f := fun i => algebraMap B₂ (Localization.Away f) (c₂ i)
  have hcomp0 : Fin.append (standardEtaleAdjoinedPoint evC P) wE ∘ Fin.castAdd (n₂ + 2) = standardEtaleAdjoinedPoint evC P :=
    _root_.funext fun i => Fin.append_left _ _ i
  have huk : IsUnit (aeval (Fin.append (standardEtaleAdjoinedPoint evC P) wE) (rename (Fin.castAdd (n₂ + 2)) (standardEtaleDenominator h gt))) := by
    rw [aeval_rename, hcomp0]; exact isUnit_aeval_standardEtaleAdjoinedPoint_standardEtaleDenominator evC P hA hh hg
  have Zc := zigzag_localizedPresentationPointedDatum_append κ hN hrat hbrk (standardEtaleAdjoinedPoint evC P) (standardEtaleDenominator h gt) _ hsurj0 (n₂ + 2) wE huk

  let c : Fin (n + (n₂ + 2)) → B₂ := Fin.append (fun j => algebraMap B B₂ (b j)) c₂
  have hPc : IsLogDerivationPair δ₂ (fun a a' c => algebraMap A A₂ (cT a a' c)) (pi.map (algebraMap A A₂)) c :=
    { hP₂ with
      adjoin_eq_top := by
        rw [eq_top_iff, ← hP₂.adjoin_eq_top]
        apply Algebra.adjoin_mono
        rintro _ ⟨i, rfl⟩
        refine ⟨Fin.natAdd n (Fin.castSucc (Fin.castSucc i)), ?_⟩
        simp [c, c₂] }
  have Z1 := presentationsZigzagConnected_holds δ₂ (fun a a' c => algebraMap A A₂ (cT a a' c)) (pi.map (algebraMap A A₂)) b₂ c
    hP₂ hPc (canonicalPresentationAction δ₂) (canonicalPresentationAction δ₂) (isPresentationAction_canonicalPresentationAction δ₂) (isPresentationAction_canonicalPresentationAction δ₂) y
  have hdom := hP₂.isDomain_target
  have hf0 : f ≠ 0 := fun h0 => hfy (h0 ▸ y.zero_mem)
  have hι : Function.Injective (algebraMap B₂ (Localization.Away f)) :=
    IsLocalization.injective (Localization.Away f) (powers_le_nonZeroDivisors_of_noZeroDivisors hf0)
  have hιA : ∀ a, algebraMap B₂ (Localization.Away f) (algebraMap A₂ B₂ a) = algebraMap A₂ (Localization.Away f) a :=
    fun a => (IsScalarTower.algebraMap_apply A₂ B₂ (Localization.Away f) a).symm
  let sc : MvPolynomial (Fin (n + (n₂ + 2))) A₂ := X (Fin.natAdd n (Fin.last (n₂ + 1)))
  have hcf : c (Fin.natAdd n (Fin.last (n₂ + 1))) = f := by
    show Fin.append (fun j => algebraMap B B₂ (b j)) (Fin.snoc (Fin.snoc b₂ xt : Fin (n₂ + 1) → B₂) f)
      (Fin.natAdd n (Fin.last (n₂ + 1))) = f
    rw [Fin.append_right, Fin.snoc_last]
  have huc : IsUnit (aeval (fun j => algebraMap B₂ (Localization.Away f) (c j)) sc) := by
    rw [aeval_X, hcf]; exact IsLocalization.Away.algebraMap_isUnit f
  have Z2 := isBaseChangeMove_presentationPointedDatum_localizedPresentationPointedDatum δ₂ (fun a a' c => algebraMap A A₂ (cT a a' c)) κ c _ hι hιA _ hκ sc huc

  let ix : Fin (n + (n₂ + 2)) := Fin.natAdd n (Fin.castSucc (Fin.last n₂))
  have hcx : c ix = xt := by
    show Fin.append (fun j => algebraMap B B₂ (b j)) (Fin.snoc (Fin.snoc b₂ xt : Fin (n₂ + 1) → B₂) f)
      (Fin.natAdd n (Fin.castSucc (Fin.last n₂))) = xt
    rw [Fin.append_right, Fin.snoc_castSucc, Fin.snoc_last]
  let ψc := localizedPresentationEval (fun j => algebraMap B₂ (Localization.Away f) (c j)) sc huc
  let Gx : Localization.Away sc := IsLocalization.mk' (Localization.Away sc) (X ix : MvPolynomial (Fin (n + (n₂ + 2))) A₂)
    (⟨sc ^ k, k, rfl⟩ : Submonoid.powers sc)
  have hGx : ψc Gx = P.x := by
    have e1 : ψc Gx * ψc (algebraMap _ (Localization.Away sc) (sc ^ k)) =
        ψc (algebraMap _ (Localization.Away sc) (X ix : MvPolynomial (Fin (n + (n₂ + 2))) A₂)) := by
      rw [← map_mul]
      exact congrArg ψc (IsLocalization.mk'_spec (Localization.Away sc) (X ix : MvPolynomial (Fin (n + (n₂ + 2))) A₂)
        (⟨sc ^ k, k, rfl⟩ : Submonoid.powers sc))
    rw [localizedPresentationEval_algebraMap, localizedPresentationEval_algebraMap, map_pow, aeval_X, aeval_X, hcx, hcf] at e1
    have e2 := IsLocalization.mk'_spec (Localization.Away f) xt fk
    dsimp only at hx hk
    rw [hx, ← hk, map_pow] at e2
    have hu : IsUnit (algebraMap B₂ (Localization.Away f) f ^ k) :=
      (IsLocalization.Away.algebraMap_isUnit f).pow k
    exact (hu.mul_left_inj).mp (e1.trans e2.symm)
  have hu_P : IsUnit (aeval (Fin.snoc (fun j => algebraMap B₂ (Localization.Away f) (c j)) P.x :
      Fin (n + (n₂ + 2) + 1) → Localization.Away f) (rename Fin.castSucc sc)) := by
    have hsn : (Fin.snoc (fun j => algebraMap B₂ (Localization.Away f) (c j)) P.x :
        Fin (n + (n₂ + 2) + 1) → Localization.Away f) ∘ Fin.castSucc =
        fun j => algebraMap B₂ (Localization.Away f) (c j) := _root_.funext (fun j => by simp)
    rw [aeval_rename, hsn]
    exact huc
  have Z3 := zigzag_localizedPresentationPointedDatum_snoc κ hN hrat hbrk (fun j => algebraMap B₂ (Localization.Away f) (c j)) sc huc Gx P.x hGx hu_P

  let vE : Fin (n + 1 + (n₂ + 2)) → Localization.Away f := Fin.append (standardEtaleAdjoinedPoint evC P) wE
  let vP : Fin (n + (n₂ + 2) + 1) → Localization.Away f :=
    Fin.snoc (fun j => algebraMap B₂ (Localization.Away f) (c j)) P.x
  let e : Fin (n + (n₂ + 2) + 1) ≃ Fin (n + 1 + (n₂ + 2)) :=
    finSumFinEquiv.symm.trans ((Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl (Fin 1))).trans
      ((Equiv.sumAssoc (Fin n) (Fin (n₂ + 2)) (Fin 1)).trans
        ((Equiv.sumCongr (Equiv.refl (Fin n)) (Equiv.sumComm (Fin (n₂ + 2)) (Fin 1))).trans
          ((Equiv.sumAssoc (Fin n) (Fin 1) (Fin (n₂ + 2))).symm.trans
            ((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin (n₂ + 2)))).trans finSumFinEquiv)))))
  have hve : vE ∘ e = vP := by
    funext i
    induction i using Fin.lastCases with
    | last =>
      have he : e (Fin.last _) = Fin.castAdd (n₂ + 2) (Fin.last n) := by
        apply Fin.ext; simp [e]
      simp only [Function.comp_apply, he, vE, vP, Fin.append_left, Fin.snoc_last, standardEtaleAdjoinedPoint]
    | cast j =>
      induction j using Fin.addCases with
      | left j =>
        have he : e (Fin.castSucc (Fin.castAdd (n₂ + 2) j)) = Fin.castAdd (n₂ + 2) (Fin.castSucc j) := by
          apply Fin.ext; simp [e]
        simp only [Function.comp_apply, he, vE, vP, Fin.append_left, Fin.snoc_castSucc, standardEtaleAdjoinedPoint, c, hbS]
      | right j =>
        have he : e (Fin.castSucc (Fin.natAdd n j)) = Fin.natAdd (n + 1) j := by
          have h1 : finSumFinEquiv.symm (Fin.castSucc (Fin.natAdd n j) : Fin (n + (n₂ + 2) + 1)) =
              Sum.inl (Fin.natAdd n j) := finSumFinEquiv_symm_apply_castAdd _
          apply Fin.ext
          simp only [e, Equiv.trans_apply, h1]
          simp
        simp only [Function.comp_apply, he, vE, vP, Fin.append_right, Fin.snoc_castSucc, c, wE]
  let sE := rename (Fin.castAdd (n₂ + 2)) (standardEtaleDenominator h gt)
  let sP := rename (Fin.castSucc : Fin (n + (n₂ + 2)) → Fin (n + (n₂ + 2) + 1)) sc
  let sst := rename e.symm sE * sP
  have hee : (vE ∘ e) ∘ e.symm = vE := _root_.funext fun i => by simp
  have hu1 : IsUnit (aeval (vE ∘ e) sst) := by
    rw [map_mul, aeval_rename, hee]
    refine IsUnit.mul huk ?_
    rw [hve]; exact hu_P
  have hsst : algebraMap _ (Localization.Away sst) sst =
      algebraMap _ (Localization.Away sst) (rename e.symm sE) * algebraMap _ (Localization.Away sst) sP :=
    map_mul _ _ _
  have hs1 : IsUnit (algebraMap _ (Localization.Away sst) (rename e.symm sE)) := by
    have := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away sst) sst
    rw [hsst] at this
    exact isUnit_of_mul_isUnit_left this
  have M1 := isBaseChangeMove_localizedPresentationPointedDatum_reindex δ₂ (fun a a' c => algebraMap A A₂ (cT a a' c)) κ e vE sE huk sst hu1 hs1
  have hrefl : vP ∘ (Equiv.refl (Fin (n + (n₂ + 2) + 1))) = vP := rfl
  have hu2 : IsUnit (aeval (vP ∘ (Equiv.refl (Fin (n + (n₂ + 2) + 1)))) sst) := by
    rw [hrefl, ← hve]; exact hu1
  have hs2 : IsUnit (algebraMap _ (Localization.Away sst) (rename (Equiv.refl (Fin (n + (n₂ + 2) + 1))).symm sP)) := by
    have e3 : rename (Equiv.refl (Fin (n + (n₂ + 2) + 1))).symm sP = sP := by
      rw [Equiv.refl_symm, Equiv.coe_refl, rename_id_apply]
    rw [e3]
    have := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away sst) sst
    rw [hsst] at this
    exact isUnit_of_mul_isUnit_right this
  have M2 := isBaseChangeMove_localizedPresentationPointedDatum_reindex δ₂ (fun a a' c => algebraMap A A₂ (cT a a' c)) κ (Equiv.refl _) vP sP hu_P sst hu2 hs2
  have heqF : localizedPresentationPointedDatum δ₂ (fun a a' c => algebraMap A A₂ (cT a a' c)) κ _ (vE ∘ e) sst hu1 =
      localizedPresentationPointedDatum δ₂ (fun a a' c => algebraMap A A₂ (cT a a' c)) κ _ (vP ∘ (Equiv.refl _)) sst hu2 :=
    localizedPresentationPointedDatum_congr _ _ _ (by rw [hrefl, hve]) rfl hu1 hu2
  have ZE := zigzag_trans Za (zigzag_trans Zb (zigzag_trans Zc (zigzag_of_isMove (localizedPresentationPointedDatum_ok κ hN hrat hbrk _ _ _)
    (localizedPresentationPointedDatum_ok κ hN hrat hbrk _ _ _) (Or.inl M1))))
  have ZP := zigzag_trans Z1 (MoveZigzag.head (presentationPointedDatum_ok hPc (isPresentationAction_canonicalPresentationAction δ₂) _) (Or.inl Z2)
    (zigzag_trans Z3 (zigzag_of_isMove (localizedPresentationPointedDatum_ok κ hN hrat hbrk _ _ _) (localizedPresentationPointedDatum_ok κ hN hrat hbrk _ _ _) (Or.inl M2))))
  rw [heqF] at ZE
  exact zigzag_trans ZE (zigzag_symm ZP)

end Foliation.AllRanks.Global.Stages

end
