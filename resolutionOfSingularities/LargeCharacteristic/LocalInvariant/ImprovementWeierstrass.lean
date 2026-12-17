import LargeCharacteristic.LocalInvariant.ImprovementSteps

noncomputable section

namespace LargeCharacteristic

open IsLocalRing

namespace LocalInvariant

variable {D : Type*} [CommRing D] [IsLocalRing D]

theorem improvementWeierstrass_exists (hD : IsClassDD D) {n : ℕ}
    {φ : MvPowerSeries (Fin n) (ResidueField D) →+* D} (hφ : IsProjection D φ) {x : D}
    (hx : x ∈ maximalIdeal D) {P : Polynomial (MvPowerSeries (Fin n) (ResidueField D))}
    (hPm : P.Monic) (hPd : P.natDegree = projectionRank D φ)
    (hPχ : P.map (algebraMap _ (FractionRing (MvPowerSeries (Fin n) (ResidueField D)))) =
      projectionCharpoly D φ x)
    (hPx : P.eval₂ φ x = 0)
    (c : Fin (n + 1) → ResidueField D) {d : ℕ}
    (_hlow : ∀ m < d, MvPowerSeries.coeff (Finsupp.single (Fin.last n) m)
      (MvPowerSeries.subst (fun i => if i = Fin.last n then
          (MvPowerSeries.X i : MvPowerSeries (Fin (n + 1)) (ResidueField D))
        else MvPowerSeries.X i + MvPowerSeries.C (c i) * MvPowerSeries.X (Fin.last n))
        ((improvementLastEquiv (ResidueField D) n).symm
          (P : PowerSeries (MvPowerSeries (Fin n) (ResidueField D))))) = 0)
    (hd : MvPowerSeries.coeff (Finsupp.single (Fin.last n) d)
      (MvPowerSeries.subst (fun i => if i = Fin.last n then
          (MvPowerSeries.X i : MvPowerSeries (Fin (n + 1)) (ResidueField D))
        else MvPowerSeries.X i + MvPowerSeries.C (c i) * MvPowerSeries.X (Fin.last n))
        ((improvementLastEquiv (ResidueField D) n).symm
          (P : PowerSeries (MvPowerSeries (Fin n) (ResidueField D))))) ≠ 0) :
    ∃ f : Polynomial (MvPowerSeries (Fin n) (ResidueField D)), f.Monic ∧ f.natDegree ≤ d ∧
      ∃ Ξ : AdjoinRoot P ≃+* AdjoinRoot f,
        (AdjoinRoot.lift φ x hPx).comp (Ξ.symm.toRingHom.comp (AdjoinRoot.of f)) =
          improvementSubst hD (φ.comp MvPowerSeries.C)
            (fun j => φ (MvPowerSeries.X j) - φ (MvPowerSeries.C (c (Fin.castSucc j))) * x)
            (improvement_newVar_mem hφ hx (c ∘ Fin.castSucc)) := by
  classical
  have : IsAdicComplete (maximalIdeal D) D := hD.isAdicComplete
  have : IsLocalHom φ := hφ.isLocalHom
  have hVc : IsAdicComplete (maximalIdeal (MvPowerSeries (Fin n) (ResidueField D)))
      (MvPowerSeries (Fin n) (ResidueField D)) := by
    rw [mvPowerSeries_maximalIdeal_eq]
    infer_instance
  have hRc : IsAdicComplete (maximalIdeal (MvPowerSeries (Fin (n + 1)) (ResidueField D)))
      (MvPowerSeries (Fin (n + 1)) (ResidueField D)) := by
    rw [mvPowerSeries_maximalIdeal_eq]
    infer_instance
  let E := improvementLastEquiv (ResidueField D) n
  let ι : ResidueField D →+* D := φ.comp MvPowerSeries.C
  have hXm : ∀ j : Fin n, φ (MvPowerSeries.X j) ∈ maximalIdeal D := fun j => by
    have hX : (MvPowerSeries.X j : MvPowerSeries (Fin n) (ResidueField D)) ∈
        maximalIdeal (MvPowerSeries (Fin n) (ResidueField D)) :=
      seriesMaximalIdeal_eq (σ := Fin n) (k := ResidueField D) ▸ X_mem_seriesMaximalIdeal j
    exact map_nonunit φ _ hX
  have hXR : ∀ i : Fin (n + 1), (MvPowerSeries.X i : MvPowerSeries (Fin (n + 1)) (ResidueField D)) ∈
      maximalIdeal (MvPowerSeries (Fin (n + 1)) (ResidueField D)) := fun i =>
    seriesMaximalIdeal_eq (σ := Fin (n + 1)) (k := ResidueField D) ▸ X_mem_seriesMaximalIdeal i
  let yΦ : Fin (n + 1) → D := Fin.lastCases x fun j => φ (MvPowerSeries.X j)
  have hyΦ : ∀ i, yΦ i ∈ maximalIdeal D := fun i => by
    induction i using Fin.lastCases with
    | last => simpa [yΦ] using hx
    | cast j => simpa [yΦ] using hXm j
  let Φ := improvementSubst hD ι yΦ hyΦ
  have hΦC : ∀ a, Φ (MvPowerSeries.C a) = ι a := fun a =>
    RingHom.congr_fun (improvementSubst_comp_C hD ι yΦ hyΦ) a
  have hΦX : ∀ i, Φ (MvPowerSeries.X i) = yΦ i := improvementSubst_X hD ι yΦ hyΦ

  let s : Fin (n + 1) → MvPowerSeries (Fin (n + 1)) (ResidueField D) := fun i =>
    if i = Fin.last n then MvPowerSeries.X i
    else MvPowerSeries.X i + MvPowerSeries.C (c i) * MvPowerSeries.X (Fin.last n)
  let s' : Fin (n + 1) → MvPowerSeries (Fin (n + 1)) (ResidueField D) := fun i =>
    if i = Fin.last n then MvPowerSeries.X i
    else MvPowerSeries.X i - MvPowerSeries.C (c i) * MvPowerSeries.X (Fin.last n)
  have hs : MvPowerSeries.HasSubst s := MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => by
    by_cases hi : i = Fin.last n <;> simp [s, hi]
  have hs' : MvPowerSeries.HasSubst s' := MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => by
    by_cases hi : i = Fin.last n <;> simp [s', hi]
  let S := MvPowerSeries.substAlgHom (R := ResidueField D) hs
  let S' := MvPowerSeries.substAlgHom (R := ResidueField D) hs'
  have hSC : ∀ a, S (MvPowerSeries.C a) = MvPowerSeries.C a := fun a => S.commutes a
  have hS'C : ∀ a, S' (MvPowerSeries.C a) = MvPowerSeries.C a := fun a => S'.commutes a
  have hSX : ∀ i, S (MvPowerSeries.X i) = s i := fun i => MvPowerSeries.substAlgHom_X hs i
  have hS'X : ∀ i, S' (MvPowerSeries.X i) = s' i := fun i => MvPowerSeries.substAlgHom_X hs' i
  have hS'S : (S' : MvPowerSeries (Fin (n + 1)) (ResidueField D) →+*
      MvPowerSeries (Fin (n + 1)) (ResidueField D)).comp (S : _ →+* _) = RingHom.id _ := by
    refine improvement_hom_ext (maximalIdeal (MvPowerSeries (Fin (n + 1)) (ResidueField D))) _ _
      ?_ (fun i => ?_) (fun i => ?_)
    · ext a
      simp only [RingHom.comp_apply, AlgHom.coe_toRingHom, hSC, hS'C, RingHom.id_apply]
    · simp only [RingHom.comp_apply, AlgHom.coe_toRingHom, RingHom.id_apply, hSX]
      by_cases hi : i = Fin.last n
      · simp only [s, if_pos hi]
        rw [hS'X]
        simp [s', hi]
      · simp only [s, if_neg hi, map_add, map_mul, hS'C, hS'X, s', if_pos rfl]
        ring
    · simp only [RingHom.comp_apply, AlgHom.coe_toRingHom, hSX]
      by_cases hi : i = Fin.last n
      · simp only [s, if_pos hi, hS'X, s']
        simpa [hi] using hXR i
      · simp only [s, if_neg hi, map_add, map_mul, hS'C, hS'X, s', if_pos rfl]
        have : MvPowerSeries.X i - MvPowerSeries.C (c i) * MvPowerSeries.X (Fin.last n) +
            MvPowerSeries.C (c i) * MvPowerSeries.X (Fin.last n) =
              (MvPowerSeries.X i : MvPowerSeries (Fin (n + 1)) (ResidueField D)) := by ring
        rw [this]
        exact hXR i
  have hSS' : (S : MvPowerSeries (Fin (n + 1)) (ResidueField D) →+*
      MvPowerSeries (Fin (n + 1)) (ResidueField D)).comp (S' : _ →+* _) = RingHom.id _ := by
    refine improvement_hom_ext (maximalIdeal (MvPowerSeries (Fin (n + 1)) (ResidueField D))) _ _
      ?_ (fun i => ?_) (fun i => ?_)
    · ext a
      simp only [RingHom.comp_apply, AlgHom.coe_toRingHom, hSC, hS'C, RingHom.id_apply]
    · simp only [RingHom.comp_apply, AlgHom.coe_toRingHom, RingHom.id_apply, hS'X]
      by_cases hi : i = Fin.last n
      · simp only [s', if_pos hi]
        rw [hSX]
        simp [s, hi]
      · simp only [s', if_neg hi, map_sub, map_mul, hSC, hSX, s, if_pos rfl]
        ring
    · simp only [RingHom.comp_apply, AlgHom.coe_toRingHom, hS'X]
      by_cases hi : i = Fin.last n
      · simp only [s', if_pos hi, hSX, s]
        simpa [hi] using hXR i
      · simp only [s', if_neg hi, map_sub, map_mul, hSC, hSX, s, if_pos rfl]
        have : MvPowerSeries.X i + MvPowerSeries.C (c i) * MvPowerSeries.X (Fin.last n) -
            MvPowerSeries.C (c i) * MvPowerSeries.X (Fin.last n) =
              (MvPowerSeries.X i : MvPowerSeries (Fin (n + 1)) (ResidueField D)) := by ring
        rw [this]
        exact hXR i
  let σA : MvPowerSeries (Fin (n + 1)) (ResidueField D) ≃ₐ[ResidueField D]
      MvPowerSeries (Fin (n + 1)) (ResidueField D) :=
    AlgEquiv.ofAlgHom S S' (AlgHom.ext fun z => RingHom.congr_fun hSS' z)
      (AlgHom.ext fun z => RingHom.congr_fun hS'S z)
  let σS : MvPowerSeries (Fin (n + 1)) (ResidueField D) ≃+*
      MvPowerSeries (Fin (n + 1)) (ResidueField D) := σA.toRingEquiv

  have hdist : P.IsDistinguishedAt (maximalIdeal (MvPowerSeries (Fin n) (ResidueField D))) :=
    ⟨⟨fun {i} hi => by
      have h1 := improvement_coeff_mem_of_mem_maximalIdeal hφ hx hPχ i (hPd ▸ hi)
      rwa [seriesMaximalIdeal_eq] at h1⟩, hPm⟩

  let χt := E.symm (P : PowerSeries (MvPowerSeries (Fin n) (ResidueField D)))
  let g := E (S χt)
  have hSsubst : S χt = MvPowerSeries.subst s χt := by
    rw [show (S : _ → _) = MvPowerSeries.subst s from MvPowerSeries.coe_substAlgHom hs]
  have hgd : PowerSeries.coeff d (g.map (IsLocalRing.residue _)) ≠ 0 := by
    intro h0
    rw [PowerSeries.coeff_map, IsLocalRing.residue_eq_zero_iff, ← seriesMaximalIdeal_eq,
      mem_seriesMaximalIdeal, improvementLastEquiv_constantCoeff_coeff, hSsubst] at h0
    exact hd h0
  have hg : g.map (IsLocalRing.residue _) ≠ 0 := fun h0 => hgd (by rw [h0, map_zero])
  obtain ⟨f, h, hW⟩ := PowerSeries.exists_isWeierstrassFactorization hg
  have hfdeg : f.natDegree ≤ d := by
    rw [hW.natDegree_eq_toNat_order_map_of_ne_top (IsLocalRing.maximalIdeal.isMaximal _).ne_top]
    have h1 := PowerSeries.order_le d hgd
    exact ENat.toNat_le_of_le_natCast h1

  let α1 : AdjoinRoot P ≃+* (PowerSeries (MvPowerSeries (Fin n) (ResidueField D)) ⧸
      Ideal.span {(P : PowerSeries (MvPowerSeries (Fin n) (ResidueField D)))}) :=
    hdist.algEquivQuotient.toRingEquiv
  let α2 := Ideal.quotientEquiv (Ideal.span {(P : PowerSeries (MvPowerSeries (Fin n) (ResidueField D)))})
    (Ideal.span {χt}) E.symm.toRingEquiv (by rw [Ideal.map_span, Set.image_singleton]; rfl)
  have hσS : ∀ z, σS z = S z := fun z => rfl
  have hσS' : ∀ z, σS.symm z = S' z := fun z => rfl
  let α3 := Ideal.quotientEquiv (Ideal.span {χt}) (Ideal.span {S χt}) σS
    (by rw [Ideal.map_span, Set.image_singleton]; exact congrArg (fun z => Ideal.span {z}) (hσS χt).symm)
  let α4 := Ideal.quotientEquiv (Ideal.span {S χt}) (Ideal.span {g}) E.toRingEquiv
    (by rw [Ideal.map_span, Set.image_singleton]; rfl)
  let α5 : (PowerSeries (MvPowerSeries (Fin n) (ResidueField D)) ⧸ Ideal.span {g}) ≃+*
      AdjoinRoot f := hW.algEquivQuotient.symm.toRingEquiv
  refine ⟨f, hW.isDistinguishedAt.monic, hfdeg, (((α1.trans α2).trans α3).trans α4).trans α5, ?_⟩

  have hEsymmC : ∀ j : Fin n, E.symm (PowerSeries.C (MvPowerSeries.X j)) =
      MvPowerSeries.X (Fin.castSucc j) := fun j =>
    E.symm_apply_eq.mpr (improvementLastEquiv_X_castSucc _ _ j).symm
  have hEsymmX : E.symm PowerSeries.X = MvPowerSeries.X (Fin.last n) :=
    E.symm_apply_eq.mpr (improvementLastEquiv_X_last _ _).symm
  have hEsymmCC : ∀ a, E.symm (PowerSeries.C (MvPowerSeries.C a)) = MvPowerSeries.C a := fun a => by
    have h1 := E.symm.commutes a
    simp only [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] at h1
    exact h1
  have hV : (Φ.comp (E.symm : PowerSeries (MvPowerSeries (Fin n) (ResidueField D)) →+*
      MvPowerSeries (Fin (n + 1)) (ResidueField D))).comp PowerSeries.C = φ := by
    refine improvement_hom_ext (maximalIdeal D) _ _ ?_ (fun j => ?_) (fun j => ?_)
    · ext a
      simp only [RingHom.comp_apply, RingHom.coe_coe, hEsymmCC, hΦC, ι]
    · simp only [RingHom.comp_apply, RingHom.coe_coe, hEsymmC, hΦX, yΦ, Fin.lastCases_castSucc]
    · simp only [RingHom.comp_apply, RingHom.coe_coe, hEsymmC, hΦX, yΦ, Fin.lastCases_castSucc]
      exact hXm j
  have hΦP : Φ (E.symm (P : PowerSeries (MvPowerSeries (Fin n) (ResidueField D)))) = 0 := by
    have hpoly : (Φ.comp (E.symm : PowerSeries (MvPowerSeries (Fin n) (ResidueField D)) →+*
        MvPowerSeries (Fin (n + 1)) (ResidueField D))).comp
          (Polynomial.coeToPowerSeries.ringHom) = Polynomial.eval₂RingHom φ x := by
      refine Polynomial.ringHom_ext (fun a => ?_) ?_
      · simp only [RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C,
          Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
        exact RingHom.congr_fun hV a
      · simp only [RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X,
          Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X, RingHom.coe_coe, hEsymmX, hΦX, yΦ,
          Fin.lastCases_last]
    have h1 := RingHom.congr_fun hpoly P
    simp only [RingHom.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coe_eval₂RingHom, RingHom.coe_coe] at h1
    rw [h1, hPx]
  let ev : (PowerSeries (MvPowerSeries (Fin n) (ResidueField D)) ⧸
      Ideal.span {(P : PowerSeries (MvPowerSeries (Fin n) (ResidueField D)))}) →+* D :=
    Ideal.Quotient.lift _ (Φ.comp (E.symm : PowerSeries (MvPowerSeries (Fin n) (ResidueField D)) →+*
      MvPowerSeries (Fin (n + 1)) (ResidueField D))) (fun q hq => by
        obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hq
        simp only [RingHom.comp_apply, RingHom.coe_coe, map_mul, hΦP, mul_zero])
  have hα1 : ∀ q : Polynomial (MvPowerSeries (Fin n) (ResidueField D)),
      α1 (AdjoinRoot.mk P q) = Ideal.Quotient.mk _ (q : PowerSeries (MvPowerSeries (Fin n) (ResidueField D))) := by
    intro q
    show hdist.algEquivQuotient (Ideal.Quotient.mk _ q) = _
    simp [Polynomial.IsDistinguishedAt.algEquivQuotient_apply]
  have hev : ∀ q, ev (Ideal.Quotient.mk _ q) = Φ (E.symm q) := fun q => by
    simp only [ev, Ideal.Quotient.lift_mk, RingHom.comp_apply, RingHom.coe_coe]
  have hlift : ∀ w, AdjoinRoot.lift φ x hPx w = ev (α1 w) := by
    have h := AdjoinRoot.ringHom_ext (f := AdjoinRoot.lift φ x hPx) (g := ev.comp (α1 : AdjoinRoot P →+* _))
      (by
        ext v
        simp only [RingHom.comp_apply, AdjoinRoot.lift_of, RingEquiv.coe_toRingHom]
        rw [AdjoinRoot.of, RingHom.comp_apply, hα1, hev, Polynomial.coe_C]
        exact (RingHom.congr_fun hV v).symm)
      (by
        simp only [RingHom.comp_apply, AdjoinRoot.lift_root, RingEquiv.coe_toRingHom]
        rw [AdjoinRoot.root, hα1, hev, Polynomial.coe_X, hEsymmX, hΦX]
        simp [yΦ])
    exact fun w => RingHom.congr_fun h w
  have hval : ∀ v : MvPowerSeries (Fin n) (ResidueField D),
      AdjoinRoot.lift φ x hPx (((((α1.trans α2).trans α3).trans α4).trans α5).symm
        (AdjoinRoot.of f v)) = Φ (S' (E.symm (PowerSeries.C v))) := by
    intro v
    rw [hlift]
    simp only [RingEquiv.symm_trans_apply, RingEquiv.apply_symm_apply]
    have h5 : α5.symm (AdjoinRoot.of f v) = Ideal.Quotient.mk _ (PowerSeries.C v) := by
      show hW.algEquivQuotient (Ideal.Quotient.mk _ (Polynomial.C v)) = _
      simp [PowerSeries.IsWeierstrassFactorizationAt.algEquivQuotient_apply]
    rw [h5]
    simp only [α4, α3, α2, Ideal.quotientEquiv_symm_mk]
    rw [hev, hσS']
    simp
  refine RingHom.ext fun v => ?_
  simp only [RingHom.comp_apply]
  show AdjoinRoot.lift φ x hPx (((((α1.trans α2).trans α3).trans α4).trans α5).symm
    (AdjoinRoot.of f v)) = _
  rw [hval]
  have hfin := improvement_hom_ext (maximalIdeal D)
    ((Φ.comp (S' : MvPowerSeries (Fin (n + 1)) (ResidueField D) →+* _)).comp
      ((E.symm : PowerSeries (MvPowerSeries (Fin n) (ResidueField D)) →+*
        MvPowerSeries (Fin (n + 1)) (ResidueField D)).comp PowerSeries.C))
    (improvementSubst hD (φ.comp MvPowerSeries.C)
      (fun j => φ (MvPowerSeries.X j) - φ (MvPowerSeries.C (c (Fin.castSucc j))) * x)
      (improvement_newVar_mem hφ hx (c ∘ Fin.castSucc)))
    (by
      ext a
      simp only [RingHom.comp_apply, RingHom.coe_coe, hEsymmCC, hS'C, hΦC]
      exact (RingHom.congr_fun (improvementSubst_comp_C hD _ _ _) a).symm)
    (fun j => by
      simp only [RingHom.comp_apply, RingHom.coe_coe, hEsymmC, hS'X]
      rw [improvementSubst_X]
      have hne : Fin.castSucc j ≠ Fin.last n := (Fin.castSucc_lt_last j).ne
      simp only [s', if_neg hne, map_sub, map_mul, hΦX, hΦC, yΦ, Fin.lastCases_castSucc,
        Fin.lastCases_last, ι, RingHom.comp_apply])
    (fun j => by
      simp only [RingHom.comp_apply, RingHom.coe_coe, hEsymmC, hS'X]
      have hne : Fin.castSucc j ≠ Fin.last n := (Fin.castSucc_lt_last j).ne
      simp only [s', if_neg hne, map_sub, map_mul, hΦX, hΦC, yΦ, Fin.lastCases_castSucc,
        Fin.lastCases_last, ι, RingHom.comp_apply]
      exact improvement_newVar_mem hφ hx (c ∘ Fin.castSucc) j)
  exact RingHom.congr_fun hfin v

end LocalInvariant

end LargeCharacteristic

end
