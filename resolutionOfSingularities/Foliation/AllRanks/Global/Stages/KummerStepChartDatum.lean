import Desingularization.MathlibCompat.RingHom
import Foliation.AllRanks.Global.Stages.KummerStepUnramified

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

namespace Foliation.AllRanks.Global.Stages.KummerStep

open Polynomial Resolution Presentation

variable {M : Type v} [CommRing M] {Δ : DerivationDatum M} {ci : BlowupChartData M Δ.rank} {v : List ℚ}

theorem chartDatum_isLieDatum (Dt : Fin Δ.rank → IntDerivation ci.AdjoinRadicalAway) (hH : ci.ChartHypotheses Δ rfl v) (hE : ci.IsActionExtension Δ rfl Dt)
    (D1 : DerivationDatum ci.chartRing) (hC : ci.IsChartDatum Δ rfl Dt D1) : D1.IsLieDatum := by
  obtain ⟨r1, DD, cc, RR⟩ := D1
  obtain ⟨h, hD, hc, -⟩ := hC
  simp only at h
  subst h
  simp only [Fin.cast_eq_self] at hD hc
  refine ⟨?_, ?_, ?_⟩
  · have : IsNoetherianRing M := hH.1.1
    exact isNoetherianRing_of_fg fg_chartRing_of_blowupChartData
  · intro n hn
    have := (hyp_isUnit_natCast hH n hn).map (algebraMap M ci.chartRing)
    simpa using this
  · apply act_brk_of_commutators
    intro i j f
    apply Subtype.ext
    simp only [Subalgebra.coe_sub]
    change ((DD i (DD j f) : ci.chartRing) : ci.AdjoinRadicalAway) - ((DD j (DD i f) : ci.chartRing) : ci.AdjoinRadicalAway) =
      ((∑ k, cc i j k * DD k f : ci.chartRing) : ci.AdjoinRadicalAway)
    rw [hD, hD, hD, hD, ← actionLocal_bracketLocal_eq_commutator_of_isActionExtension Dt hH hE, hc, actionLocal_sum_field, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [actionLocal_smul_field, Subalgebra.coe_mul, hD]

theorem chartDatum_D_algebraMap (Dt : Fin Δ.rank → IntDerivation ci.AdjoinRadicalAway) (hE : ci.IsActionExtension Δ rfl Dt)
    (D1 : DerivationDatum ci.chartRing) (h : D1.rank = ci.numContacts + ci.complementRank)
    (hD : ∀ i f, ((D1.derivation i f : ci.chartRing) : ci.AdjoinRadicalAway) = ci.actionLocal Dt (ci.chartBasis (Fin.cast h i)) (f : ci.AdjoinRadicalAway))
    (i : Fin D1.rank) (y : M) :
    D1.derivation i (algebraMap M ci.chartRing y) = ∑ k, (ci.radicalInChart ^ (blowupBasisExponent ci (Fin.cast h i)) *
      algebraMap M ci.chartRing (blowupBasisField ci (Fin.cast h i) k)) * algebraMap M ci.chartRing (Δ.derivation k y) := by
  apply Subtype.ext
  rw [hD, AddSubmonoidClass.coe_finsetSum]
  unfold BlowupChartData.actionLocal
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [chartBasis_eq_kummerRootPowSmulField ci]
  have := hE k y
  simp only [Fin.cast_eq_self] at this
  simp only [kummerRootPowSmulField, Subalgebra.coe_mul, SubmonoidClass.coe_pow]
  show ci.radical ^ _ * ci.toAdjoinRadicalAway _ * Dt k (ci.toAdjoinRadicalAway y) = ci.radical ^ _ * ci.toAdjoinRadicalAway _ * ci.toAdjoinRadicalAway _
  rw [this]

lemma isUnit_det_of_diagonal_mul {L : Type*} [CommRing L] {N : ℕ} (B : Matrix (Fin N) (Fin N) L) (d : Fin N → L)
    (hd : ∀ j, IsUnit (d j)) (C0 : Matrix (Fin N) (Fin N) L)
    (hC : ∀ k0 k, ∑ j, C0 k0 j * B j k = if k0 = k then 1 else 0) :
    IsUnit (Matrix.of (fun j k => d j * B j k)).det := by
  apply Matrix.isUnit_det_of_left_inverse (B := Matrix.of (fun k0 j => C0 k0 j * ↑(hd j).unit⁻¹))
  ext k0 k
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
  rw [← hC k0 k]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have : (↑(hd j).unit⁻¹ : L) * d j = 1 := (hd j).val_inv_mul
  calc C0 k0 j * ↑(hd j).unit⁻¹ * (d j * B j k) = C0 k0 j * (↑(hd j).unit⁻¹ * d j) * B j k := by ring
    _ = C0 k0 j * B j k := by rw [this, mul_one]

theorem chartDatum_basis_change_unit {M0 : Type v} [CommRing M0] {N0 : ℕ} (hr0 : Δ.rank = N0) (σ0 : M0 →+* M)
    (D0 : Fin N0 → IntDerivation M0) (sp : M) (g : Matrix (Fin N0) (Fin N0) (Localization.Away sp))
    (hg : IsUnit g.det)
    (hgeq : ∀ i f, algebraMap M (Localization.Away sp) (Δ.derivation (Fin.cast hr0.symm i) (σ0 f)) =
      ∑ j, g i j * algebraMap M (Localization.Away sp) (σ0 (D0 j f)))
    (Dt : Fin Δ.rank → IntDerivation ci.AdjoinRadicalAway) (hH : ci.ChartHypotheses Δ rfl v) (hE : ci.IsActionExtension Δ rfl Dt)
    (D1 : DerivationDatum ci.chartRing) (hC : ci.IsChartDatum Δ rfl Dt D1) :
    ∃ hr1 : D1.rank = N0, ∃ g1 : Matrix (Fin N0) (Fin N0)
        (Localization.Away (algebraMap M ci.chartRing sp * ci.radicalInChart)), IsUnit g1.det ∧
      ∀ i f, algebraMap ci.chartRing (Localization.Away (algebraMap M ci.chartRing sp * ci.radicalInChart))
          (D1.derivation (Fin.cast hr1.symm i) (((algebraMap M ci.chartRing).comp σ0) f)) =
        ∑ j, g1 i j * algebraMap ci.chartRing (Localization.Away (algebraMap M ci.chartRing sp * ci.radicalInChart))
          (((algebraMap M ci.chartRing).comp σ0) (D0 j f)) := by
  obtain ⟨h, hD, -, -⟩ := hC
  have hpk : ci.numContacts + ci.complementRank = Δ.rank := hH.2.2.2.2.1
  have hr1 : D1.rank = N0 := h.trans (hpk.trans hr0)
  set Lp := Localization.Away (algebraMap M ci.chartRing sp * ci.radicalInChart)
  set αL := algebraMap ci.chartRing Lp
  have hprod : IsUnit (αL (algebraMap M ci.chartRing sp * ci.radicalInChart)) :=
    IsLocalization.Away.algebraMap_isUnit (S := Lp) _
  rw [_root_.map_mul, IsUnit.mul_iff] at hprod
  obtain ⟨hspU, hsU⟩ := hprod
  let κ : Localization.Away sp →+* Lp := IsLocalization.Away.lift sp (g := αL.comp (algebraMap M ci.chartRing)) hspU
  have hκ : ∀ m, κ (algebraMap M (Localization.Away sp) m) = αL (algebraMap M ci.chartRing m) :=
    fun m => IsLocalization.Away.lift_eq sp hspU m
  let jx : Fin N0 → Fin (ci.numContacts + ci.complementRank) := fun i => Fin.cast h (Fin.cast hr1.symm i)
  let kx : Fin N0 → Fin Δ.rank := fun k => Fin.cast hr0.symm k
  let d : Fin N0 → Lp := fun i => αL ci.radicalInChart ^ blowupBasisExponent ci (jx i)
  let Bm : Matrix (Fin N0) (Fin N0) Lp := fun i k => αL (algebraMap M ci.chartRing (blowupBasisField ci (jx i) (kx k)))
  have hsumk : ∀ F : Fin Δ.rank → ci.chartRing, ∑ k, F k = ∑ k : Fin N0, F (kx k) := fun F =>
    ((finCongr hr0.symm).sum_comp F).symm
  have hsumj : ∀ F : Fin (ci.numContacts + ci.complementRank) → M, ∑ j, F j = ∑ j : Fin N0, F (jx j) := fun F =>
    (((finCongr hr1.symm).trans (finCongr h)).sum_comp F).symm
  refine ⟨hr1, Matrix.of (fun i k => d i * Bm i k) * g.map κ, ?_, ?_⟩
  · rw [Matrix.det_mul]
    refine IsUnit.mul ?_ ?_
    · choose cd hcd using fun k0 : Fin N0 => (hH.2.2.2.2.2.2.2.1 (Pi.single (kx k0) (1 : M))).exists
      refine isUnit_det_of_diagonal_mul Bm d (fun j => hsU.pow _)
        (fun k0 j => αL (algebraMap M ci.chartRing (Fin.addCases (cd k0).1 (cd k0).2 (jx j)))) ?_
      intro k0 k
      have e1 := congrFun (hcd k0) (kx k)
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e1
      have e2 : (∑ l, (cd k0).1 l * ci.transversalField l (kx k) + ∑ t, (cd k0).2 t * ci.β t (kx k)) =
          ∑ j : Fin (ci.numContacts + ci.complementRank), Fin.addCases (cd k0).1 (cd k0).2 j * blowupBasisField ci j (kx k) := by
        rw [Fin.sum_univ_add]; simp [blowupBasisField]
      rw [e2, hsumj] at e1
      have e3 : (Pi.single (kx k0) (1 : M) : Fin Δ.rank → M) (kx k) = if k0 = k then 1 else 0 := by
        by_cases hk : k0 = k
        · subst hk; simp
        · rw [if_neg hk, Pi.single_apply, if_neg]
          intro h'; exact hk (Fin.cast_injective _ h'.symm)
      rw [e3] at e1
      have e4 := congrArg (fun m => αL (algebraMap M ci.chartRing m)) e1
      simp only [RingHom.map_finsetSum, _root_.map_mul] at e4
      rw [← e4]
      split_ifs <;> simp
    · rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; exact hg.map _
  · intro i f
    have hexp := chartDatum_D_algebraMap Dt hE D1 h hD (Fin.cast hr1.symm i) (σ0 f)
    show αL (D1.derivation (Fin.cast hr1.symm i) (algebraMap M ci.chartRing (σ0 f))) = _
    rw [hexp, hsumk, RingHom.map_finsetSum]
    have hk : ∀ k : Fin N0, αL (algebraMap M ci.chartRing (Δ.derivation (kx k) (σ0 f))) =
        ∑ j, κ (g k j) * αL (algebraMap M ci.chartRing (σ0 (D0 j f))) := by
      intro k
      rw [← hκ, hgeq k f, RingHom.map_finsetSum]
      simp only [_root_.map_mul, hκ]
    simp only [_root_.map_mul, _root_.map_pow, hk, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.map_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    simp only [d, Bm]
    show αL ci.radicalInChart ^ blowupBasisExponent ci (jx i) * αL (algebraMap M ci.chartRing (blowupBasisField ci (jx i) (kx k))) *
        (κ (g k j) * αL (algebraMap M ci.chartRing (σ0 (D0 j f)))) = _
    rw [RingHom.comp_apply]
    ring

theorem map_R_le_R1 (hw : 1 ≤ ci.denominator) (hRJ : ∀ f ∈ Δ.ideal, f ∈ ci.reesIdeal 1) :
    Δ.ideal.map (algebraMap M ci.chartRing) ≤ ci.chartIdeal Δ := by
  rw [Ideal.map_le_iff_le_comap]
  intro f hf
  rw [Ideal.mem_comap]
  have hm : ci.toAdjoinRadicalAway f * ci.radicalZpow (-((ci.denominator : ℕ) : ℤ)) ∈ ci.chartRing := by
    apply BlowupChartTransforms.ι_mul_radicalZpow_neg_mem_of_mem_Jr ci hw
    have hw' : (ci.denominator : ℚ) ≠ 0 := by exact_mod_cast (by omega : ci.denominator ≠ 0)
    rw [show (((ci.denominator : ℕ) : ℤ) : ℚ) / ci.denominator = 1 by push_cast; field_simp]
    exact hRJ f hf
  have h1 : (⟨_, hm⟩ : ci.chartRing) ∈ ci.chartIdeal Δ := Ideal.subset_span ⟨f, hf, rfl⟩
  have h2 : algebraMap M ci.chartRing f = (⟨_, hm⟩ : ci.chartRing) * ci.radicalInChart ^ ci.denominator := by
    apply Subtype.ext
    show ci.toAdjoinRadicalAway f = ci.toAdjoinRadicalAway f * ci.radicalZpow (-((ci.denominator : ℕ) : ℤ)) * ci.radical ^ ci.denominator
    rw [BlowupChartTransforms.radicalZpow_neg_natCast, mul_assoc, ← mul_pow, BlowupChartTransforms.radicalInv_mul_radical, one_pow, mul_one]
  rw [h2]; exact Ideal.mul_mem_right _ _ h1

end Foliation.AllRanks.Global.Stages.KummerStep
