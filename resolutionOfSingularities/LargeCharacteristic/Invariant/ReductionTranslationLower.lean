import Desingularization.MathlibCompat.PolynomialCoefficients
import LargeCharacteristic.Invariant.ReductionStepsDefs
import LargeCharacteristic.Invariant.ReductionConst
import LargeCharacteristic.Invariant.ReductionPlusFacts
import LargeCharacteristic.Invariant.ReductionLifts
import LargeCharacteristic.Invariant.ReductionRootsClose
import LargeCharacteristic.LimitLemma.InseparableStep
import LargeCharacteristic.LimitLemma.TauLemma
import LargeCharacteristic.LimitLemma.TauGauss
import LargeCharacteristic.LimitLemma.TauFormula
import LargeCharacteristic.LimitLemma.RootLiftSteps
import LargeCharacteristic.LimitLemma.FineHasse
import LargeCharacteristic.LimitLemma.Projection

noncomputable section

namespace LargeCharacteristic

namespace MonicSystem

open LimitLemma Polynomial
open scoped ENNReal NNReal

section Generic

theorem reductionTBL_le_of_forall {x y : WithTop ℝ}
    (h : ∀ a : ℝ, (a : WithTop ℝ) ≤ x → (a : WithTop ℝ) ≤ y) : x ≤ y := by
  induction x using WithTop.recTopCoe with
  | top =>
    induction y using WithTop.recTopCoe with
    | top => exact le_rfl
    | coe y =>
      exfalso
      have := WithTop.coe_le_coe.1 (h (y + 1) le_top)
      linarith
  | coe x => exact h x le_rfl

theorem reductionTBL_eq_of_forall {x y : WithTop ℝ}
    (h : ∀ a : ℝ, (a : WithTop ℝ) ≤ x ↔ (a : WithTop ℝ) ≤ y) : x = y :=
  le_antisymm (reductionTBL_le_of_forall fun a => (h a).1)
    (reductionTBL_le_of_forall fun a => (h a).2)

theorem reductionTBL_gauss_mul {S : Type*} [CommRing S] (v : RealValuation S) (c : S) (R : ℝ)
    (g h : S[X]) :
    rootGaussValue v c R g + rootGaussValue v c R h ≤ rootGaussValue v c R (g * h) := by
  classical
  refine reductionTBL_le_of_forall fun r hr => ?_
  obtain ⟨a, b, hab, ha, hb⟩ : ∃ a b : ℝ, a + b = r ∧ (a : WithTop ℝ) ≤ rootGaussValue v c R g ∧
      (b : WithTop ℝ) ≤ rootGaussValue v c R h := by
    induction hg : rootGaussValue v c R g using WithTop.recTopCoe with
    | top =>
      induction hh : rootGaussValue v c R h using WithTop.recTopCoe with
      | top => exact ⟨r, 0, by ring, le_top, le_top⟩
      | coe y => exact ⟨r - y, y, by ring, le_top, le_rfl⟩
    | coe x =>
      induction hh : rootGaussValue v c R h using WithTop.recTopCoe with
      | top => exact ⟨x, r - x, by ring, le_rfl, le_top⟩
      | coe y =>
        rw [hg, hh, ← WithTop.coe_add, WithTop.coe_le_coe] at hr
        exact ⟨x, r - x, by ring, le_rfl, WithTop.coe_le_coe.2 (by linarith)⟩
  rw [← hab, le_rootGaussValue_iff]
  rw [le_rootGaussValue_iff] at ha hb
  intro i
  rw [mul_comp, coeff_mul]
  refine AddValuation.map_le_sum v fun q hq => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
  rw [AddValuation.map_mul]
  refine le_trans (le_of_eq ?_) (add_le_add (ha q.1) (hb q.2))
  rw [← WithTop.coe_add]
  congr 1
  rw [← hq]
  push_cast
  ring

theorem reductionTBL_exists_ringHom {Λ B : Type*} [CommRing Λ] [CommRing B] (io : Λ →+* B)
    (hio : Function.Injective io) (T : B →+* PowerSeries B) (F : Λ → PowerSeries Λ)
    (hF : ∀ g, T (io g) = PowerSeries.map io (F g)) :
    ∃ Tr : Λ →+* PowerSeries Λ, ∀ g, Tr g = F g := by
  have hinj : Function.Injective (PowerSeries.map io) := fun x y h => by
    ext n
    apply hio
    have := congrArg (PowerSeries.coeff n) h
    simpa using this
  refine ⟨{ toFun := F, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ },
    fun _ => rfl⟩
  · apply hinj
    rw [← hF, map_one, map_one, map_one]
  · intro x y
    apply hinj
    rw [← hF, map_mul, map_mul, map_mul, hF, hF]
  · apply hinj
    rw [← hF, map_zero, map_zero, map_zero]
  · intro x y
    apply hinj
    rw [← hF, map_add, map_add, map_add, hF, hF]

end Generic

section Translation

variable {p : ℕ} [Fact p.Prime]

universe u

theorem reductionTBL_ordCentre_eq {n : ℕ} {k : Type*} [Field k] (V : Centre (Fin n) k)
    (g : MvPowerSeries (Fin n) k) :
    centreValuation (reductionRoots_ordCentre V) g = centreValuation (rootOrdCentre k n) g := by
  obtain ⟨φ, hφ⟩ := (isParameters_iff_isStraightenable V.Y).1 V.isParameters
  have h1 : (reductionRoots_ordCentre V).value g = (rootOrdCentre k n).value (φ g) := by
    have hφ1 : ∀ s, φ ((reductionRoots_ordCentre V).Y s) = MvPowerSeries.X s := hφ
    have hφ2 : ∀ s, (AlgEquiv.refl : MvPowerSeries (Fin n) k ≃ₐ[k] MvPowerSeries (Fin n) k)
        ((rootOrdCentre k n).Y s) = MvPowerSeries.X s := fun s => rfl
    rw [Centre.value_eq_iInf _ hφ1, Centre.value_eq_iInf _ hφ2]
    rfl
  rw [centreValuation_apply, h1, ← centreValuation_apply, tauFormula_ord_algEquiv]

theorem reductionTBL_exists_translation {m : ℕ} (S : Setting.{u} p (m + 1))
    (hw : ∀ s, 0 < S.centre.w s) (V : Centre (Fin (m + 1)) S.k)
    (hVw : ∀ s, 0 < V.w s ∧ V.w s ≤ 1) (hΔ : 0 ≤ S.defect V.Y)
    (hbe : ∀ s, (S.ubar (V.Y s)).toReal ≤ V.w s ∧
      V.w s ≤ (S.ubar (V.Y s)).toReal + 2 * S.defect V.Y) (Z : ℝ) (hZ : 0 ≤ Z)
    (φ : S.Ser ≃ₐ[S.k] S.Ser) (hφ : ∀ s, φ (V.Y s) = MvPowerSeries.X s)
    (Dt : TauDerivation S.k (Fin (m + 1)) (fun s => V.w s + Z)) (o : ℕ)
    (hDt : Dt.IsShiftOrTaylor p o) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (T : S.BB →+* PowerSeries S.BB) (TrO : S.Lam →+* PowerSeries S.Lam) (tK o' L : ℝ),
      (∀ g, PowerSeries.constantCoeff (T g) = g) ∧
      (∀ g, T (S.io g) = PowerSeries.map S.io (TrO g)) ∧
      (∀ g (s : ℕ), S.red (PowerSeries.coeff s (TrO g)) =
        PowerSeries.coeff s (Dt.conj φ (S.red g))) ∧
      (∀ g (s : ℕ), S.centre.value g ≤
        S.centre.value (PowerSeries.coeff s (T g)) + ENNReal.ofReal (s * L)) ∧
      0 < tK ∧ 0 < o' ∧ 0 ≤ L ∧ L ≤ tK ∧ δ ≤ tK - L ∧
      tK + Z * o' = Dt.shift + (2 * S.defect V.Y + 2 * δ) ∧
      ∀ (g : S.Ser) (l : ℕ) (s : ℝ),
        (s : WithTop ℝ) ≤ centreValuation (reductionRoots_ordCentre V) g →
        ((s - l * o' : ℝ) : WithTop ℝ) ≤
          centreValuation (reductionRoots_ordCentre V) (PowerSeries.coeff l (Dt.conj φ g)) := by
  classical
  have hom : ∀ s, 0 < V.w s + Z := fun s => add_pos_of_pos_of_nonneg (hVw s).1 hZ
  have hne : ∀ l, V.Y l ≠ 0 := by
    intro l hl
    have h1 := V.isParameters.linearIndependent.ne_zero l
    apply h1
    rw [hl]
    exact (linearPartMap (Fin (m + 1)) S.k).map_zero
  choose Xc hXc1 hXc2 using fun l => S.exists_lift_nuK_eq_ubar hw (hne l)
  have hXc : S.IsCoordinates Xc := by
    have : (fun i => S.red (Xc i)) = V.Y := funext hXc1
    rw [Setting.IsCoordinates, this]
    exact V.isParameters
  set be : Fin (m + 1) → ℝ := fun l => (S.ubar (V.Y l)).toReal with hbedef
  have hbe0 : ∀ l, 0 ≤ be l := fun l => ENNReal.toReal_nonneg
  have hXbe : ∀ l, ENNReal.ofReal (be l) ≤ S.nuK (Xc l) := fun l => by
    rw [hXc2 l, hbedef]
    exact ENNReal.ofReal_toReal_le
  have hsumΔ : (∑ l, S.centre.w l - ∑ l, be l) = S.defect V.Y := rfl
  obtain ⟨φΛ, hφΛ⟩ := S.exists_algEquiv_of_isCoordinates hXc
  have hφ' : ∀ l, φ (S.red (Xc l)) = MvPowerSeries.X l := fun l => by rw [hXc1, hφ]
  have hordeq := reductionTBL_ordCentre_eq V
  rcases hDt with ⟨-, i, hsh, hC, hXo, hXi⟩ | ⟨-, ι, b, i₀, hb, hsh, hC, hX⟩
  · obtain ⟨T, hT0, hTio, hTest⟩ := S.exists_hasseTranslation hXc φΛ hφΛ i
    obtain ⟨TrO, hTrO⟩ := reductionTBL_exists_ringHom S.io S.io_injective T _ hTio
    have hbi : be i ≤ V.w i := (hbe i).1
    have hbi0 := hbe0 i
    have hVi := (hVw i).1
    refine ⟨T, TrO, V.w i + (2 * S.defect V.Y + 2 * δ), 1, be i + 2 * S.defect V.Y, hT0,
      fun g => by rw [hTrO]; exact hTio g, fun g s => ?_, fun g s => ?_,
      by linarith, one_pos, by linarith, by linarith, by linarith, ?_, fun g l s hs => ?_⟩
    · rw [hTrO, PowerSeries.coeff_mk]
      exact tauFormula_red_shift S hom Dt i hsh hC hXo hXi φΛ hφΛ φ hφ' g s
    · have := hTest be hbe0 hXbe g s
      rwa [hsumΔ] at this
    · rw [hsh]
      ring
    · have hco : PowerSeries.coeff l (Dt.conj φ g) =
          φ.symm (hasseDerivRing (Finsupp.single i l) (φ g)) := by
        rw [TauFormula.coeff_conj, tauFormula_shift hom Dt i hsh hC hXo hXi]
      rw [hordeq] at hs ⊢
      rw [hco, tauFormula_ord_algEquiv, mul_one]
      exact tauFormula_ord_hasse i l (φ g) s (by rwa [tauFormula_ord_algEquiv])
  · obtain ⟨T, hT0, -, hTio, -, hTest⟩ := S.exists_pBasisTranslation hb i₀ hXc φΛ hφΛ
    obtain ⟨TrO, hTrO⟩ := reductionTBL_exists_ringHom S.io S.io_injective T _ hTio
    have hZ1 : 0 < Z + 1 := by linarith
    have hfrac : Z * (δ / (Z + 1)) ≤ δ := by
      rw [mul_div_assoc', div_le_iff₀ hZ1]
      nlinarith
    have hfrac0 : 0 ≤ Z * (δ / (Z + 1)) := mul_nonneg hZ (div_pos hδ hZ1).le
    refine ⟨T, TrO, 2 * S.defect V.Y + 2 * δ - Z * (δ / (Z + 1)), δ / (Z + 1),
      2 * S.defect V.Y, hT0, fun g => by rw [hTrO]; exact hTio g, fun g s => ?_,
      fun g s => ?_, by linarith, div_pos hδ hZ1, by linarith, by linarith, by linarith, ?_,
      fun g l s hs => ?_⟩
    · rw [hTrO, PowerSeries.coeff_mk]
      exact tauFormula_red_taylor S hom b i₀ Dt hsh hC hX φΛ hφΛ φ hφ' g s
    · have := hTest be hbe0 hXbe g s
      rwa [hsumΔ] at this
    · rw [hsh]
      ring
    · let d : S.k →+ S.k :=
        { toFun := fun c => MvPowerSeries.coeff (Finsupp.single ⟨i₀, Set.mem_singleton i₀⟩ l)
            (taylorMap b {i₀} c)
          map_zero' := by simp
          map_add' := fun x y => by simp }
      let u : S.Ser := fun e => d (MvPowerSeries.coeff e (φ g))
      have hco : PowerSeries.coeff l (Dt.conj φ g) = φ.symm u := by
        rw [TauFormula.coeff_conj]
        refine congrArg φ.symm (MvPowerSeries.ext fun e => ?_)
        exact tauFormula_taylor hom b i₀ Dt hsh hC hX (φ g) l e
      rw [hordeq] at hs ⊢
      rw [hco, tauFormula_ord_algEquiv]
      have h1 : (s : WithTop ℝ) ≤ centreValuation (rootOrdCentre S.k (m + 1)) u :=
        le_trans hs (le_trans (le_of_eq (tauFormula_ord_algEquiv φ g).symm)
          (tauFormula_ord_coeffMap d (φ g)))
      refine le_trans (WithTop.coe_le_coe.2 ?_) h1
      have : 0 ≤ (l : ℝ) * (δ / (Z + 1)) := mul_nonneg (Nat.cast_nonneg _) (div_pos hδ hZ1).le
      linarith

end Translation

section Gamma

variable {p : ℕ} [Fact p.Prime]

universe u

theorem reductionTBL_exists_gamma {m : ℕ} (S : Setting.{u} p (m + 1)) (hw : ∀ s, 0 < S.centre.w s)
    (ct : S.BB) (hint : IsIntegral (PowerSeries S.k) (MvPowerSeries.constantCoeff ct))
    (hnu : ∀ y : S.K', IsIntegral (PowerSeries S.k) y → MvPowerSeries.constantCoeff ct * y ≠ 1)
    (a : S.Ser) (ha0 : MvPowerSeries.constantCoeff a = 0) (v : ℝ) (hv1 : v ≤ 1)
    (hlift : ENNReal.ofReal v ≤
      (plusSetting S ct hint hnu).ubar (MvPowerSeries.X 0 - tailEmb S.k (m + 1) a)) :
    ∃ γ : S.Lam, S.red γ = a ∧ (v : WithTop ℝ) ≤ centreValuation S.centre (ct - S.io γ) := by
  classical
  set P := plusSetting S ct hint hnu with hP
  have hwP : ∀ s, 0 < P.centre.w s := by
    intro s
    refine Fin.cases ?_ (fun j => ?_) s
    · show (0 : ℝ) < (Fin.cons (1 : ℝ) S.centre.w : Fin (m + 2) → ℝ) 0
      simp
    · show (0 : ℝ) < (Fin.cons (1 : ℝ) S.centre.w : Fin (m + 2) → ℝ) j.succ
      simpa using hw j
  set h₀ : P.Ser := MvPowerSeries.X 0 - tailEmb S.k (m + 1) a with hh₀
  have hne : h₀ ≠ 0 := by
    have h2 : MvPowerSeries.coeff (Finsupp.single (0 : Fin (m + 2)) 1)
        (tailEmb S.k (m + 1) a) = 0 := by
      refine MvPowerSeries.coeff_rename_eq_zero _ _ ?_
      rintro ⟨d, hd⟩
      have h3 : (Finsupp.mapDomain Fin.succ d : Fin (m + 2) →₀ ℕ) 0 =
          (Finsupp.single (0 : Fin (m + 2)) 1 : Fin (m + 2) →₀ ℕ) 0 := by rw [hd]
      rw [Finsupp.mapDomain_of_notMem_range, Finsupp.single_eq_same] at h3
      · exact zero_ne_one h3
      · rintro ⟨j, hj⟩
        exact Fin.succ_ne_zero j hj
    have key : MvPowerSeries.coeff (Finsupp.single (0 : Fin (m + 2)) 1)
        (MvPowerSeries.X 0 - tailEmb S.k (m + 1) a : MvPowerSeries (Fin (m + 2)) S.k) = 1 := by
      rw [map_sub, MvPowerSeries.coeff_X, if_pos rfl, h2, sub_zero]
    intro h
    apply one_ne_zero (α := S.k)
    rw [← key]
    have := congrArg (MvPowerSeries.coeff (Finsupp.single (0 : Fin (m + 2)) 1)) h
    rw [map_zero] at this
    exact this
  obtain ⟨h', hred, hval⟩ := P.exists_lift_nuK_eq_ubar hwP hne
  have hWX : IsWeierstrassPoly (Polynomial.X : Polynomial (MvPowerSeries (Fin (m + 1)) S.k)) := by
    refine ⟨Polynomial.monic_X, fun i hi => ?_⟩
    rw [Polynomial.natDegree_X] at hi
    obtain rfl : i = 0 := by omega
    rw [Polynomial.coeff_X_zero]
    exact Ideal.zero_mem _
  have hred' : P.red h' = Polynomial.eval₂ P.embA.toRingHom
      (MvPowerSeries.X 0 - P.embA a) Polynomial.X := by
    rw [Polynomial.eval₂_X, hred]
    rfl
  obtain ⟨U, Wt, hU, hWm, hWdeg, hWred, hht⟩ := rootLift_exists_weierstrass P a ha0 _ hWX h' hred'
  have hWdeg' : Wt.natDegree = 1 := by rw [hWdeg]; exact Polynomial.natDegree_X
  have hWt := hWm.eq_X_add_C hWdeg'
  set w₀ : S.Lam := Wt.coeff 0 with hw₀
  have hw₀red : S.red w₀ = 0 := by
    have h1 := congrArg (fun q => Polynomial.coeff q 0) hWred
    simp only [Polynomial.coeff_map] at h1
    exact h1.trans Polynomial.coeff_X_zero
  set at' : S.Lam := MvPowerSeries.map (algebraMap S.k (PowerSeries S.k)) a with hat'
  have hatred : S.red at' = a := by
    ext d
    simp [Setting.red, hat']
  refine ⟨at' - w₀, by rw [map_sub, hatred, hw₀red, sub_zero], ?_⟩

  set xγ : P.Lam := MvPowerSeries.X 0 - tailEmb (PowerSeries S.k) (m + 1) (at' - w₀) with hxγ
  have hfac : h' = U * xγ := by
    rw [hht, hWt]
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_X]
    congr 1
    erw [Polynomial.eval₂_C]
    rw [hxγ, map_sub]
    exact sub_add (_ : P.Lam) _ _
  have hvalγ : ENNReal.ofReal v ≤ P.nuK xγ := by
    have h1 : P.nuK h' = P.nuK U + P.nuK xγ := by
      rw [hfac]
      unfold Setting.nuK
      rw [map_mul, Centre.value_mul]
    rw [P.nuK_eq_zero_of_isUnit hU, zero_add] at h1
    rw [← h1, hval]
    exact hlift
  have hmem : P.io xγ ∈ P.centre.ideal v := SeriesDescent.mem_ideal_of_le_value _ hvalγ
  set c₀ := MvPowerSeries.constantCoeff ct with hc₀
  set dγ : P.BB := tailEmb S.K' (m + 1) (ct - S.io (at' - w₀)) with hdγ
  have hX : (P.io (MvPowerSeries.X 0) : MvPowerSeries (Fin (m + 1 + 1)) S.K') =
      MvPowerSeries.C c₀ + MvPowerSeries.X 0 := by
    have := P.io_isExpansion.apply_X 0
    simp only [P, MonicSystem.plusSetting, Fin.cons_zero] at this
    exact this
  have hT : P.io (tailEmb (PowerSeries S.k) (m + 1) (at' - w₀)) =
      tailEmb S.K' (m + 1) (S.io (at' - w₀)) := reductionLifts_io_tailEmb S ct hint hnu _
  have hioS : (P.io xγ : MvPowerSeries (Fin (m + 1 + 1)) S.K') =
      MvPowerSeries.C c₀ + MvPowerSeries.X 0 - tailEmb S.K' (m + 1) (S.io (at' - w₀)) := by
    rw [hxγ]
    erw [map_sub P.io, hX, hT]
    rfl
  have hC : tailEmb S.K' (m + 1) (MvPowerSeries.C c₀) = MvPowerSeries.C c₀ :=
    (tailEmb S.K' (m + 1)).commutes c₀
  have key : P.io xγ - P.centre.Y 0 = dγ := by
    show (P.io xγ : MvPowerSeries (Fin (m + 1 + 1)) S.K') -
      (MvPowerSeries.X 0 - tailEmb S.K' (m + 1) (ct - MvPowerSeries.C c₀)) =
        tailEmb S.K' (m + 1) (ct - S.io (at' - w₀))
    rw [hioS, map_sub (tailEmb S.K' (m + 1)), map_sub (tailEmb S.K' (m + 1)), hC]
    show (MvPowerSeries.C c₀ + MvPowerSeries.X 0 - tailEmb S.K' (m + 1) (S.io (at' - w₀)) -
        (MvPowerSeries.X 0 - (tailEmb S.K' (m + 1) ct - MvPowerSeries.C c₀)) :
        MvPowerSeries (Fin (m + 1 + 1)) S.K') =
      tailEmb S.K' (m + 1) ct - tailEmb S.K' (m + 1) (S.io (at' - w₀))
    abel
  have hY0mem : P.centre.Y 0 ∈ P.centre.ideal v := by
    have h1 := P.centre.Y_mem_ideal 0
    have hw0 : P.centre.w 0 = 1 := rfl
    rw [hw0] at h1
    exact P.centre.ideal_antitone hv1 h1
  have htB : dγ ∈ P.centre.ideal v := by
    rw [← key]
    exact Ideal.sub_mem _ hmem hY0mem
  have hS : ct - S.io (at' - w₀) ∈ S.centre.ideal v :=
    mem_ideal_of_tailEmb_mem S.centre P.centre (c := ct - MvPowerSeries.C c₀) (by simp [hc₀]) rfl
      (fun _ => rfl) v htB
  by_cases hv0 : v ≤ 0
  · exact le_trans (WithTop.coe_le_coe.2 hv0) (reductionRoots_centreValuation_nonneg _ _)
  push Not at hv0
  rw [centreValuation_apply, reductionRoots_le_toWithTop_iff hv0.le]
  have := S.centre.le_value (a := ⟨v, hv0.le⟩) hS
  rwa [ENNReal.ofReal, Real.toNNReal_of_nonneg hv0.le]

end Gamma

section Bounds

variable {p : ℕ} [Fact p.Prime]

universe u

theorem reductionTBL_sub_le_toWithTop {c r : ℝ} (hc : 0 ≤ c) {x y : ℝ≥0∞}
    (hxy : x ≤ y + ENNReal.ofReal c) (hr : (r : WithTop ℝ) ≤ centreValuation_toWithTop x) :
    ((r - c : ℝ) : WithTop ℝ) ≤ centreValuation_toWithTop y := by
  by_cases hr0 : r - c ≤ 0
  · exact le_trans (WithTop.coe_le_coe.2 hr0) (reductionRoots_toWithTop_nonneg y)
  push Not at hr0
  rw [reductionRoots_le_toWithTop_iff hr0.le]
  have hr' : ENNReal.ofReal r ≤ x := (reductionRoots_le_toWithTop_iff (by linarith) x).1 hr
  have h1 : ENNReal.ofReal r ≤ y + ENNReal.ofReal c := hr'.trans hxy
  have h2 : ENNReal.ofReal r = ENNReal.ofReal (r - c) + ENNReal.ofReal c := by
    rw [← ENNReal.ofReal_add hr0.le hc, sub_add_cancel]
  rw [h2] at h1
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 h1

theorem reductionTBL_map_prod {R : Type*} [CommRing R] (v : AddValuation R (WithTop ℝ))
    {ι : Type*} (s : Finset ι) (f : ι → R) : v (∏ j ∈ s, f j) = ∑ j ∈ s, v (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, v.map_mul, ih, Finset.sum_insert ha]

theorem reductionTBL_gauss_adm {m : ℕ} {ι : Type*} (S : Setting.{u} p (m + 1))
    (F : MonicSystem S.Lam ι) (c : ι → S.BB) (hadm : (F.map S.io).Admissible c S.centre) (i : ι) :
    (((F.deg : ℝ) : ℝ) : WithTop ℝ) ≤
      rootGaussValue (centreValuation S.centre) (c i) 1 ((F.f i).map S.io) := by
  rw [le_rootGaussValue_iff]
  intro j
  by_cases hj : j < F.deg
  · have h1 := hadm.2 i (F.deg - j) (by omega) (by rw [MonicSystem.map_deg]; omega)
    simp only [MonicSystem.map_deg, MonicSystem.map_f] at h1
    rw [Nat.sub_sub_self hj.le] at h1
    have h2 : ENNReal.ofReal ((F.deg - j : ℕ) : ℝ) ≤ S.centre.value
        ((((F.f i).map S.io).comp (Polynomial.X + Polynomial.C (c i))).coeff j) := by
      rw [← Polynomial.taylor_apply, ENNReal.ofReal_natCast]
      have := S.centre.le_value (a := ((F.deg - j : ℕ) : ℝ≥0)) (by exact_mod_cast h1)
      exact_mod_cast this
    rw [centreValuation_apply]
    refine le_trans (le_of_eq ?_) ((reductionRoots_le_toWithTop_iff (Nat.cast_nonneg _) _).2 h2)
    rw [Nat.cast_sub hj.le]
    congr 1
    ring
  · refine le_trans ?_ (reductionRoots_centreValuation_nonneg _ _)
    have : (F.deg : ℝ) - (j : ℝ) * 1 ≤ 0 := by
      have : (F.deg : ℝ) ≤ j := by exact_mod_cast not_lt.1 hj
      linarith
    exact_mod_cast this

theorem reductionTBL_ord_ge {m : ℕ} {ι : Type*} (S : Setting.{u} p (m + 1))
    (F : MonicSystem S.Lam ι) (c : ι → S.BB) (hadm : (F.map S.io).Admissible c S.centre) (i : ι)
    (hint : IsIntegral (PowerSeries S.k) (MvPowerSeries.constantCoeff (c i)))
    (hnu : ∀ y : S.K', IsIntegral (PowerSeries S.k) y → MvPowerSeries.constantCoeff (c i) * y ≠ 1)
    (V : Centre (Fin (m + 1)) S.k) :
    (((F.deg : ℝ) : ℝ) : WithTop ℝ) ≤
      rootGaussValue (centreValuation (reductionRoots_ordCentre V)) 0 1 ((F.f i).map S.red) := by
  have pf := reductionPlus_facts S F c hadm i hint hnu
  have hord := reductionRoots_order_ge S (c i) hint hnu (F.f i) (F.monic i) F.deg
    (F.natDegree_eq i) pf.1 pf.2.1
  rw [le_rootGaussValue_iff]
  intro j
  have hc : ((F.f i).map S.red).comp (Polynomial.X + Polynomial.C 0) = (F.f i).map S.red := by
    rw [map_zero, add_zero, Polynomial.comp_X]
  rw [hc]
  have h1 := reductionRoots_order_coeff_ge _ F.deg hord j
  have h2 := reductionRoots_le_ordValue (reductionRoots_ordCentre V) (fun _ => rfl) h1
  refine le_trans ?_ h2
  have : (F.deg : ℝ) - (j : ℝ) * 1 ≤ ((F.deg - j : ℕ) : ℝ) := by
    rcases le_or_gt j F.deg with hj | hj
    · rw [Nat.cast_sub hj]; linarith
    · have : (F.deg : ℝ) < j := by exact_mod_cast hj
      have : (0 : ℝ) ≤ ((F.deg - j : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
  exact_mod_cast this

end Bounds

end MonicSystem

open MonicSystem LimitLemma

set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000

variable {p m : ℕ} [Fact p.Prime] {ι : Type*}

theorem reductionTBL_lower (S : Setting p (m + 1)) (hw : ∀ s, 0 < S.centre.w s)
    (F : MonicSystem S.Lam ι) (hW : (F.map S.red).IsWeierstrass) (c : ι → S.BB)
    (hadm : (F.map S.io).Admissible c S.centre) (i : ι) (V : Centre (Fin (m + 1)) S.k)
    (hV : S.Dominates V) (hVw : ∀ s, 0 < V.w s ∧ V.w s ≤ 1) (hΔ : 0 ≤ S.defect V.Y)
    (hbe : ∀ s, (S.ubar (V.Y s)).toReal ≤ V.w s ∧
      V.w s ≤ (S.ubar (V.Y s)).toReal + 2 * S.defect V.Y) (Z : ℝ) (hZ : 0 ≤ Z)
    (ν : RealValuation (RootClosure S.Ser))
    (hν : ∀ a : S.Ser, ν (algebraMap S.Ser (RootClosure S.Ser) a) =
      centreValuation (reductionShift V Z hZ) a)
    (θ : RootClosure S.Ser)
    (hθ : θ ∈ (((F.f i).map S.red).map (algebraMap S.Ser (RootClosure S.Ser))).roots) (a : S.Ser)
    (ha0 : MvPowerSeries.constantCoeff a = 0) (ts : ℝ) (hts0 : 0 < ts) (hts : ts < 1 + Z)
    (hθa : ν (θ - algebraMap S.Ser (RootClosure S.Ser) a) = ts)
    (hmax : ∀ a' : S.Ser, MvPowerSeries.constantCoeff a' = 0 →
      ν (θ - algebraMap S.Ser (RootClosure S.Ser) a') ≤ ts)
    (e : ℕ) (he : F.deg ≤ p ^ e)
    (hlift : ENNReal.ofReal (1 - S.defect V.Y - (F.deg : ℝ) / ((p ^ e : ℕ) : ℝ)) ≤
      (plusSetting S (c i) (reductionConst_isIntegral S F c hadm i)
        (reductionConst_nonunit S F hW c hadm i)).ubar (MvPowerSeries.X 0 - tailEmb S.k (m + 1) a))
    (φ : S.Ser ≃ₐ[S.k] S.Ser) (hφ : ∀ s, φ (V.Y s) = MvPowerSeries.X s)
    (e' : ℕ) (he' : 1 ≤ e') (hq : p ^ e' ∣ F.deg) (A₁ : MvPolynomial (Fin (m + 1)) S.k)
    (hA₁w : ∀ d ∈ A₁.support, exponentWeight (fun s => V.w s + Z) d = ((p ^ e' : ℕ) : ℝ) * ts)
    (hA₁p : ∀ h : FractionRing (MvPolynomial (Fin (m + 1)) S.k),
      h ^ p ≠ algebraMap (MvPolynomial (Fin (m + 1)) S.k) _ A₁)
    (hwp : tauDerivation_weightPart (fun s => V.w s + Z) ts ((F.deg : ℝ) * ts)
        ((Polynomial.taylor a ((F.f i).map S.red)).map φ.toRingHom) =
      (Polynomial.X ^ (p ^ e') - Polynomial.C (A₁ : MvPowerSeries (Fin (m + 1)) S.k)) ^ (F.deg / p ^ e'))
    (hA₁ν : ((((p ^ e' : ℕ) : ℝ) * ts : ℝ) : WithTop ℝ) <
      ν ((θ - algebraMap S.Ser (RootClosure S.Ser) a) ^ (p ^ e') -
        algebraMap S.Ser (RootClosure S.Ser) (φ.symm (A₁ : MvPowerSeries (Fin (m + 1)) S.k))))
    (Dt : TauDerivation S.k (Fin (m + 1)) (fun s => V.w s + Z)) (o : ℕ)
    (hDt : Dt.IsShiftOrTaylor p o)
    (hdA : PowerSeries.coeff 1 (Dt.tr (A₁ : MvPowerSeries (Fin (m + 1)) S.k)) ≠ 0)
    (th : Fin F.deg → RootClosure S.Ser)
    (hth : (Polynomial.taylor a ((F.f i).map S.red)).map (algebraMap S.Ser (RootClosure S.Ser)) =
      ∏ b, (Polynomial.X - Polynomial.C (th b)))
    (b₀ : Fin F.deg) (hb₀ : th b₀ = θ - algebraMap S.Ser (RootClosure S.Ser) a)
    (A' : Subalgebra S.Ser (RootClosure S.Ser)) (hA' : A' = Algebra.adjoin S.Ser (Set.range th))
    (E : IntermediateField (FractionRing S.Ser) (RootClosure S.Ser))
    (hE : E = IntermediateField.adjoin (FractionRing S.Ser) (Set.range th))
    (Vt : RealValuation (RootClosure (PowerSeries A')))
    (hVt : ∀ (G : PowerSeries A') (r : ℝ),
      (r : WithTop ℝ) ≤ Vt (algebraMap (PowerSeries A') _ G) ↔
        ∀ l : ℕ, ((r - l * (Dt.shift + (4 * S.defect V.Y + 2 * (F.deg : ℝ) / ((p ^ e : ℕ) : ℝ))) : ℝ) :
          WithTop ℝ) ≤ ν ((PowerSeries.coeff l G : A') : RootClosure S.Ser))
    (ψ : E →+* RootClosure (PowerSeries A'))
    (hψ1 : ∀ g : S.Ser, ψ (algebraMap S.Ser E g) =
      algebraMap (PowerSeries A') _ (PowerSeries.map (algebraMap S.Ser A') (Dt.conj φ g)))
    (hψ2 : ∀ u : E, Vt (ψ u) = ν u)
    (hψ3 : ∀ b, ∃ u : E, (u : RootClosure S.Ser) = th b ∧
      ((Polynomial.taylor a ((F.f i).map S.red)).map
        ((algebraMap (PowerSeries A') (RootClosure (PowerSeries A'))).comp
          ((PowerSeries.map (algebraMap S.Ser A')).comp (Dt.conj φ)))).eval (ψ u) = 0) :
    (((F.deg : ℝ) * (1 + Z) : ℝ) : WithTop ℝ) ≤ Vt (Polynomial.eval
        (algebraMap (PowerSeries A') (RootClosure (PowerSeries A'))
          (PowerSeries.C (⟨th b₀, hA' ▸ Algebra.subset_adjoin (Set.mem_range_self b₀)⟩ : A')))
        ((Polynomial.taylor a ((F.f i).map S.red)).map
          ((algebraMap (PowerSeries A') (RootClosure (PowerSeries A'))).comp
            ((PowerSeries.map (algebraMap S.Ser A')).comp (Dt.conj φ))))) := by
  classical
  set Q := p ^ e with hQ
  have hpr : p.Prime := Fact.out
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast pow_pos hpr.pos e
  have hF.degpos : (0 : ℝ) < F.deg := by exact_mod_cast F.deg_pos
  set Δ := S.defect V.Y with hΔdef
  set δ := Δ + (F.deg : ℝ) / Q with hδdef
  have hδ : 0 < δ := by positivity
  set hint := reductionConst_isIntegral S F c hadm i
  set hnu := reductionConst_nonunit S F hW c hadm i
  obtain ⟨T, TrO, tK, o', L, hT0, hTio, hTred, hTest, htK, ho', hL0, hLt, hδL, hsum, hord⟩ :=
    reductionTBL_exists_translation S hw V hVw hΔ hbe Z hZ φ hφ Dt o hDt δ hδ
  have hlift' : ENNReal.ofReal (1 - δ) ≤ (plusSetting S (c i) hint hnu).ubar
      (MvPowerSeries.X 0 - tailEmb S.k (m + 1) a) := by
    refine le_trans (le_of_eq ?_) hlift
    congr 1
    rw [hδdef]
    ring
  obtain ⟨γ, hγred, hγv⟩ := reductionTBL_exists_gamma S hw (c i) hint hnu a ha0 (1 - δ)
    (by linarith) hlift'

  set ĉ := c i - S.io γ with hĉ
  obtain ⟨RS, hRS⟩ : ∃ RS, RS = reductionRoots_rootSetting S V hV Z hZ ĉ := ⟨_, rfl⟩
  have hRSR : RS.R = 1 := by rw [hRS]; rfl
  have hRSZ : RS.Z = Z := by rw [hRS]; rfl
  have hRSlow : RS.nuLow = centreValuation S.centre := by rw [hRS]; rfl
  have hRSord : RS.ord = centreValuation (reductionRoots_ordCentre V) := by rw [hRS]; rfl
  have hRSnu : RS.nu = centreValuation (reductionShift V Z hZ) := by rw [hRS]; rfl
  have hRScen : RS.centre = ĉ := by rw [hRS]; rfl
  have hRSred : RS.red = S.red := by rw [hRS]; rfl
  have hRSincl : RS.incl = S.io := by rw [hRS]; rfl
  have hLow : ∀ x, 0 ≤ RS.nuLow x := by
    rw [hRSlow]
    exact reductionRoots_centreValuation_nonneg S.centre
  obtain ⟨RSt, hRred, hRincl, hRR, hRZ, hRcen, hVL, hVb, hVo, hVn⟩ :=
    tauGauss_rootSetting RS hLow tK o' htK ho'
  rw [hRSlow] at hVL
  rw [hRSord] at hVo
  rw [hRSnu, hRSZ] at hVn

  set f := (F.f i).map S.red with hf
  set g := Polynomial.taylor a f with hg
  set gl := Polynomial.taylor γ (F.f i) with hgl
  have hglm : gl.Monic := by
    rw [Polynomial.Monic, hgl, Polynomial.leadingCoeff_taylor]
    exact F.monic i
  have hgldeg : gl.natDegree = F.deg := by rw [hgl, Polynomial.natDegree_taylor, F.natDegree_eq i]
  have hglred : gl.map S.red = g := by rw [hgl, Polynomial.map_taylor, hγred]
  set Wl : Polynomial (PowerSeries S.Lam) := gl.map PowerSeries.C * gl.map TrO with hWl
  have hWlm : Wl.Monic := (hglm.map _).mul (hglm.map _)
  have hWldeg : Wl.natDegree = F.deg + F.deg := by
    rw [hWl, (hglm.map _).natDegree_mul (hglm.map _), hglm.natDegree_map, hglm.natDegree_map,
      hgldeg]
  have hTredPS : (PowerSeries.map S.red).comp TrO = (Dt.conj φ).comp S.red := by
    ext1 x
    refine PowerSeries.ext fun s => ?_
    simp only [RingHom.comp_apply, PowerSeries.coeff_map]
    exact hTred x s
  have hCred : (PowerSeries.map S.red).comp (PowerSeries.C (R := S.Lam)) =
      (PowerSeries.C (R := S.Ser)).comp S.red :=
    RingHom.ext fun x => by rw [RingHom.comp_apply, RingHom.comp_apply, PowerSeries.map_C]
  have hWred : RSt.redPoly Wl = g.map PowerSeries.C * g.map (Dt.conj φ) := by
    show Wl.map RSt.red = _
    rw [hRred, hRSred, hWl, Polynomial.map_mul, Polynomial.map_map, Polynomial.map_map, hTredPS,
      hCred, ← Polynomial.map_map, ← Polynomial.map_map, hglred]

  have hνT : ∀ x : S.BB, centreValuation S.centre x ≤ RSt.nuLow (T x) := by
    intro x
    refine reductionTBL_le_of_forall fun r hr => (hVL _ r).2 fun l => ?_
    have h1 := reductionTBL_sub_le_toWithTop (c := l * L) (by positivity) (hTest x l) hr
    refine le_trans (WithTop.coe_le_coe.2 ?_) h1
    have : (l : ℝ) * L ≤ l * tK := mul_le_mul_of_nonneg_left hLt (Nat.cast_nonneg l)
    linarith
  have hνC : ∀ x : S.BB, centreValuation S.centre x ≤ RSt.nuLow (PowerSeries.C x) := by
    intro x
    refine reductionTBL_le_of_forall fun r hr => (hVL _ r).2 fun l => ?_
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · simpa using hr
    · rw [PowerSeries.coeff_C, if_neg hl.ne', AddValuation.map_zero]
      exact le_top
  have hGgl : ((F.deg : ℝ) : WithTop ℝ) ≤
      rootGaussValue (centreValuation S.centre) ĉ 1 (gl.map S.io) := by
    have hgl_io : gl.map S.io = ((F.f i).map S.io).comp (Polynomial.X + Polynomial.C (S.io γ)) := by
      rw [hgl, Polynomial.map_taylor, Polynomial.taylor_apply]
    rw [hgl_io, tauGauss_rootGaussValue_comp, hĉ, sub_add_cancel]
    exact reductionTBL_gauss_adm S F c hadm i
  have hG1 : ((F.deg : ℝ) : WithTop ℝ) ≤
      rootGaussValue RSt.nuLow RSt.centre RSt.R ((gl.map PowerSeries.C).map RSt.incl) := by
    have h1 : (PowerSeries.map S.io).comp (PowerSeries.C (R := S.Lam)) =
        (PowerSeries.C (R := S.BB)).comp S.io := RingHom.ext fun x => by rw [RingHom.comp_apply, RingHom.comp_apply, PowerSeries.map_C]
    rw [hRincl, hRSincl, hRcen, hRScen, hRR, hRSR, Polynomial.map_map, h1, ← Polynomial.map_map]
    have h3 : rootGaussValue (centreValuation S.centre) ĉ 1 (gl.map S.io) ≤
        rootGaussValue RSt.nuLow (PowerSeries.C ĉ) 1 ((gl.map S.io).map (PowerSeries.C (R := S.BB))) :=
      tauGauss_rootGaussValue_le_map (PowerSeries.C (R := S.BB)) (centreValuation S.centre)
        RSt.nuLow hνC ĉ 1 (gl.map S.io)
    exact hGgl.trans h3
  have hG2 : ((F.deg : ℝ) : WithTop ℝ) ≤
      rootGaussValue RSt.nuLow RSt.centre RSt.R ((gl.map TrO).map RSt.incl) := by
    have h1 : (PowerSeries.map S.io).comp TrO = T.comp S.io := RingHom.ext fun x => (hTio x).symm
    rw [hRincl, hRSincl, hRcen, hRScen, hRR, hRSR, Polynomial.map_map, h1, ← Polynomial.map_map]
    have h3 : rootGaussValue (centreValuation S.centre) ĉ 1 (gl.map S.io) ≤
        rootGaussValue RSt.nuLow (T ĉ) 1 ((gl.map S.io).map T) :=
      tauGauss_rootGaussValue_le_map T (centreValuation S.centre) RSt.nuLow hνT ĉ 1 (gl.map S.io)
    have h2 := hGgl.trans h3
    have hcc : ((1 : ℝ) : WithTop ℝ) ≤ RSt.nuLow (PowerSeries.C ĉ - T ĉ) := by
      refine (hVL _ 1).2 fun l => ?_
      rcases Nat.eq_zero_or_pos l with rfl | hl
      · rw [map_sub, PowerSeries.coeff_zero_eq_constantCoeff_apply,
          PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_C, hT0,
          sub_self, AddValuation.map_zero]
        exact le_top
      · rw [map_sub, PowerSeries.coeff_C, if_neg hl.ne', zero_sub, AddValuation.map_neg]
        have h3 := reductionTBL_sub_le_toWithTop (c := l * L) (by positivity) (hTest ĉ l) hγv
        refine le_trans (WithTop.coe_le_coe.2 ?_) h3
        have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
        have : δ ≤ (l : ℝ) * (tK - L) := by nlinarith
        nlinarith
    rw [tauGauss_rootGaussValue_centre RSt.nuLow (T ĉ) (PowerSeries.C ĉ) 1 zero_le_one hcc]
    exact h2
  have haW : ((((F.deg + F.deg : ℕ) : ℝ) * RSt.R : ℝ) : WithTop ℝ) ≤ RSt.nuKO Wl := by
    show _ ≤ rootGaussValue RSt.nuLow RSt.centre RSt.R (Wl.map RSt.incl)
    rw [hWl, Polynomial.map_mul]
    refine le_trans ?_ (reductionTBL_gauss_mul _ _ _ _ _)
    refine le_trans (le_of_eq ?_) (add_le_add hG1 hG2)
    rw [hRR, hRSR, ← WithTop.coe_add]
    congr 1
    push_cast
    ring

  have hordC : ∀ x : S.Ser, centreValuation (reductionRoots_ordCentre V) x ≤
      RSt.ord (PowerSeries.C x) := by
    intro x
    refine reductionTBL_le_of_forall fun r hr => (hVo _ r).2 fun l => ?_
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · simpa using hr
    · rw [PowerSeries.coeff_C, if_neg hl.ne', AddValuation.map_zero]
      exact le_top
  have hordT : ∀ x : S.Ser, centreValuation (reductionRoots_ordCentre V) x ≤
      RSt.ord (Dt.conj φ x) := by
    intro x
    exact reductionTBL_le_of_forall fun r hr => (hVo _ r).2 fun l => hord x l r hr
  have hOg : ((F.deg : ℝ) : WithTop ℝ) ≤
      rootGaussValue (centreValuation (reductionRoots_ordCentre V)) 0 1 g := by
    have ha1 : ((1 : ℝ) : WithTop ℝ) ≤ centreValuation (reductionRoots_ordCentre V) (a - 0) := by
      rw [sub_zero]
      have h1 : ((1 : ℕ) : ℕ∞) ≤ seriesOrder a := by
        refine MvPowerSeries.le_order fun d hd => ?_
        have : d.degree = 0 := by exact_mod_cast Nat.lt_one_iff.1 (by exact_mod_cast hd)
        rw [(Finsupp.degree_eq_zero_iff d).1 this, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, ha0]
      have := reductionRoots_le_ordValue (reductionRoots_ordCentre V) (fun _ => rfl) h1
      exact_mod_cast this
    rw [hg, Polynomial.taylor_apply, tauGauss_rootGaussValue_comp, zero_add,
      tauGauss_rootGaussValue_centre _ 0 a 1 zero_le_one ha1]
    exact reductionTBL_ord_ge S F c hadm i hint hnu V
  have hoW : ((((F.deg + F.deg : ℕ) : ℝ) : ℝ) : WithTop ℝ) ≤ RSt.Ord (RSt.redPoly Wl) := by
    show _ ≤ rootGaussValue RSt.ord 0 1 (RSt.redPoly Wl)
    rw [hWred]
    refine le_trans ?_ (reductionTBL_gauss_mul _ _ _ _ _)
    have h1 := tauGauss_rootGaussValue_le_map PowerSeries.C _ RSt.ord hordC 0 1 g
    have h2 := tauGauss_rootGaussValue_le_map (Dt.conj φ) _ RSt.ord hordT 0 1 g
    rw [map_zero] at h1 h2
    refine le_trans (le_of_eq ?_) (add_le_add (hOg.trans h1) (hOg.trans h2))
    rw [← WithTop.coe_add]
    congr 1
    push_cast
    ring

  set Ω := RootClosure (PowerSeries A') with hΩ
  set algA := algebraMap S.Ser A' with halgA
  set aΩ := algebraMap (PowerSeries A') Ω with haΩ
  letI instA : Algebra (PowerSeries S.Ser) Ω := (aΩ.comp (PowerSeries.map algA)).toAlgebra
  have halgΩ : ∀ G, algebraMap (PowerSeries S.Ser) Ω G = aΩ (PowerSeries.map algA G) := fun _ => rfl
  set thA : Fin F.deg → A' := fun b => ⟨th b, hA' ▸ Algebra.subset_adjoin (Set.mem_range_self b)⟩
    with hthA
  set thE : Fin F.deg → E := fun b =>
    ⟨th b, hE ▸ IntermediateField.subset_adjoin _ _ (Set.mem_range_self b)⟩ with hthE
  set th2 : Fin (F.deg + F.deg) → Ω := Fin.append (fun b => aΩ (PowerSeries.C (thA b))) (fun b => ψ (thE b))
    with hth2
  have hgA : g.map algA = ∏ b, (Polynomial.X - Polynomial.C (thA b)) := by
    apply Polynomial.map_injective A'.val.toRingHom Subtype.val_injective
    rw [Polynomial.map_map, Polynomial.map_prod]
    have h1 : A'.val.toRingHom.comp algA = algebraMap S.Ser (RootClosure S.Ser) := rfl
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    rw [h1]
    exact hth
  have hgE : g.map (algebraMap S.Ser E) = ∏ b, (Polynomial.X - Polynomial.C (thE b)) := by
    apply Polynomial.map_injective E.val.toRingHom Subtype.val_injective
    rw [Polynomial.map_map, Polynomial.map_prod]
    have h1 : E.val.toRingHom.comp (algebraMap S.Ser E) = algebraMap S.Ser (RootClosure S.Ser) := by
      ext1 x
      rfl
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    rw [h1]
    exact hth
  set τm : S.Ser →+* Ω := aΩ.comp ((PowerSeries.map algA).comp (Dt.conj φ)) with hτm
  have hτmψ : τm = ψ.comp (algebraMap S.Ser E) := by
    ext1 x
    simp only [RingHom.comp_apply]
    rw [hψ1]
    rfl
  have hgτ : g.map τm = ∏ b, (Polynomial.X - Polynomial.C (ψ (thE b))) := by
    rw [hτmψ, ← Polynomial.map_map, hgE, Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  have hgC : g.map ((algebraMap (PowerSeries S.Ser) Ω).comp PowerSeries.C) =
      ∏ b, (Polynomial.X - Polynomial.C (aΩ (PowerSeries.C (thA b)))) := by
    have h1 : (algebraMap (PowerSeries S.Ser) Ω).comp PowerSeries.C =
        (aΩ.comp (PowerSeries.C (R := A'))).comp algA := by
      ext1 x
      rw [RingHom.comp_apply, halgΩ, PowerSeries.map_C]
      rfl
    rw [h1, ← Polynomial.map_map, hgA, Polynomial.map_prod]
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
    rfl
  have hprod : (RSt.redPoly Wl).map (algebraMap (PowerSeries S.Ser) Ω) =
      ∏ j, (Polynomial.X - Polynomial.C (th2 j)) := by
    rw [hWred, Polynomial.map_mul, Polynomial.map_map, Polynomial.map_map, hgC]
    have h2 : (algebraMap (PowerSeries S.Ser) Ω).comp (Dt.conj φ) = τm := by
      ext1 x
      rfl
    rw [h2, hgτ, Fin.prod_univ_add]
    simp only [hth2, Fin.append_left, Fin.append_right]

  have hext : RSt.IsNuExtension Vt := by
    intro G
    apply reductionTBL_eq_of_forall
    intro r
    rw [halgΩ, hVt, hVn]
    have hs : tK + Z * o' = Dt.shift + (4 * Δ + 2 * (F.deg : ℝ) / Q) := by
      rw [hsum, hδdef]
      ring
    rw [hs]
    refine forall_congr' fun l => ?_
    rw [PowerSeries.coeff_map]
    rw [show ((algA (PowerSeries.coeff l G) : A') : RootClosure S.Ser) =
      algebraMap S.Ser (RootClosure S.Ser) (PowerSeries.coeff l G) from rfl, hν]

  have hclose2 : ∀ j1 j2 : Fin (F.deg + F.deg), j1 ≠ j2 →
      ((1 + Z : ℝ) : WithTop ℝ) ≤ Vt (th2 j1 - th2 j2) := by
    intro j1 j2 hj
    have := RSt.le_nuHat_sub_roots Wl hWlm hWldeg th2 hprod Vt hext haW hoW j1 j2 hj
    rwa [hRR, hRZ, hRSR, hRSZ] at this

  have heval : Polynomial.eval (aΩ (PowerSeries.C (thA b₀))) (g.map τm) =
      ∏ b, (aΩ (PowerSeries.C (thA b₀)) - ψ (thE b)) := by
    rw [hgτ, Polynomial.eval_prod]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  show (((F.deg : ℝ) * (1 + Z) : ℝ) : WithTop ℝ) ≤
    Vt (Polynomial.eval (aΩ (PowerSeries.C (thA b₀))) (g.map τm))
  rw [heval, reductionTBL_map_prod]
  have hterm : ∀ b : Fin F.deg, ((1 + Z : ℝ) : WithTop ℝ) ≤ Vt (aΩ (PowerSeries.C (thA b₀)) - ψ (thE b)) := by
    intro b
    have h1 := hclose2 (Fin.castAdd F.deg b₀) (Fin.natAdd F.deg b) (by
      intro h
      have := congrArg Fin.val h
      simp only [Fin.coe_castAdd, Fin.coe_natAdd] at this
      have := b₀.isLt
      omega)
    rw [hth2, Fin.append_left, Fin.append_right] at h1
    exact h1
  calc (((F.deg : ℝ) * (1 + Z) : ℝ) : WithTop ℝ) = ∑ _b : Fin F.deg, ((1 + Z : ℝ) : WithTop ℝ) := by
        rw [← WithTop.coe_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ ∑ b, Vt (aΩ (PowerSeries.C (thA b₀)) - ψ (thE b)) := Finset.sum_le_sum fun b _ => hterm b

end LargeCharacteristic

end
