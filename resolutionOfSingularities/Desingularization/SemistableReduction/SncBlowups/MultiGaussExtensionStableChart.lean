import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SncBlowups.MonomialCoordinates
import Desingularization.SemistableReduction.SncBlowups.RatFuncLift
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.CubeTranslations Desingularization.SemistableReduction.SingularLocusIdeals.ChartAtGaussExtOfPushedChart Desingularization.SemistableReduction.SingularLocusIdeals.ExistsStableChartAtMultiGaussExtension
universe u

theorem existsStableChartAtMultiGaussExtension {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (n : ℕ) (hPE : ExistsPreparedChartSeeing k n) (hUE : ExistsGaussExtensionLiftOfRadiusPow k)
    (hUC : ExistsRegularAtMultiGaussExtension k n) (hLU : ExistsLiftToGaussExtension k) (hDG : ExistsRegularDescendingFromPushed k) (hR : RegularChartLogCoordCorrespondence k) (hGE : GaussExtensionProperties k) (hSncLogCoordProperties : SncLogCoordProperties k)
    (hB : SubalgebraSpectrumProperties k) (hK : CoeffPreservationProperties k) (hG : BallFamilies.GaussNormProperties k) (hS : CoeffSpanProperties k) : ExistsStableChartAtMultiGaussExtension k n := by
  classical
  intro K _ _ j K₀ χ η A R₀ P hSet htr p hp0 hp1
  obtain ⟨A', R₀', Am, C, N0, x, B, h, hP, hsees⟩ := hPE K₀ χ η A R₀ P hSet htr {p} (by simpa using hp0.symm)
  have hCp : C.IsAdaptedMonomial p := hsees p (Finset.mem_singleton_self p)
  obtain ⟨N', H, η₁, η', η₁', R', ψ, hN', hU⟩ :=
    hUE K₀ χ η A P {p} A' R₀' Am C N0 x B h hP (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨s0, c0, hc0, hUC'⟩ := hUC K₀ χ η A P {p} A' R₀' Am C N0 x B h H _ RatFunc.X _ η₁ η' η₁' R' ψ hP hU htr
  set m : ℝ := (1 / 2 : ℝ) ^ N' with hm
  set i1 := IsScalarTower.toAlgHom k K (RatFunc K) with hi1
  set c : Fin (s0 + 1) → ℝ := Fin.cons m c0 with hc
  have hcc : ∀ a, 0 < c a ∧ c a < 1 := fun a => Fin.cases (motive := fun a => 0 < c a ∧ c a < 1)
    (by simp only [hc, Fin.cons_zero]; exact ⟨hU.m_pos, hU.m_lt⟩)
    (fun b => by simp only [hc, Fin.cons_succ]; exact hc0 b) a
  have hvp0 : 0 ≤ η.v p := η.nonneg p
  obtain ⟨N, hN0, hN⟩ : ∃ N : ℕ, 0 < N ∧ ∀ a, η.v p ^ N < c a := by
    have hpos : 0 < Finset.univ.inf' Finset.univ_nonempty c :=
      (Finset.lt_inf'_iff _).2 fun a _ => (hcc a).1
    obtain ⟨N1, hN1⟩ := exists_pow_lt_of_lt_one hpos hp1
    refine ⟨N1 + 1, Nat.succ_pos _, fun a => ?_⟩
    calc η.v p ^ (N1 + 1) ≤ η.v p ^ N1 := pow_le_pow_of_le_one hvp0 hp1.le (Nat.le_succ _)
      _ < _ := hN1
      _ ≤ c a := Finset.inf'_le _ (Finset.mem_univ a)
  refine ⟨s0 + 1, N, c, hN0, fun a => ⟨hN a, (hcc a).2⟩, ?_⟩
  intro K' _ _ i v ηK hv hgext
  obtain ⟨θ, g, -, -, -, -, -, hh0, -, -⟩ := hP.std
  obtain ⟨Nn, hHN⟩ := hU.H_pow
  subst hHN
  have htopη : η.R = ⊤ := hSet.val
  have htop' : η'.R = ⊤ := hU.top.2.1
  have htop1 : η₁'.R = ⊤ := hU.top.2.2
  have hsp := hB.spec_iff.1 hU.loc
  have hAmR' : ∀ f ∈ Am, i1 f ∈ R' := fun f hf => hsp.2.1 (Algebra.subset_adjoin (Or.inl ⟨f, hf, rfl⟩))
  have hu'R : RatFunc.X / i1 (h ^ Nn) ∈ R' := hU.u_mem.1
  have hhAm : h ∈ Am := hP.h_mem
  have hHAm : h ^ Nn ∈ Am := Am.pow_mem hhAm _
  have hu0 : (RatFunc.X : RatFunc K) ≠ 0 := by simpa using hU.vars.1.ne_zero 0
  have hih0 : i1 h ≠ 0 := (map_ne_zero i1).2 hh0
  have hiH0 : i1 (h ^ Nn) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ hih0
  have hzR : i1 h * (RatFunc.X / i1 (h ^ Nn)) ∈ R' := R'.mul_mem (hAmR' h hhAm) hu'R
  have huR : (RatFunc.X : RatFunc K) ∈ R' := by
    have e : (RatFunc.X : RatFunc K) = RatFunc.X / i1 (h ^ Nn) * i1 (h ^ Nn) := (div_mul_cancel₀ _ hiH0).symm
    rw [e]; exact R'.mul_mem hu'R (hAmR' _ hHAm)
  have hptR := hB.pt hU.pt
  have hkeepsR : PreservesCoeffs ψ.τ R' := hK.kloc ψ.τ ψ.id0 hU.fam.car.2.1 hsp.2
  have hgR : ∀ f ∈ R', η₁'.v f = Desingularization.SemistableReduction.BallPresentations.gaussNorm η' (ψ.τ f) := hU.gauss R' hU.cen hptR.2.2.2.1 hkeepsR
  have hvz : η₁'.v (i1 h * (RatFunc.X / i1 (h ^ Nn))) < 1 := by
    rw [hgR _ hzR]
    show Desingularization.SemistableReduction.BallFamilies.gaussNorm η'.v (ψ.τ _) < 1
    rw [hG.scales (hG.isNonarchimedeanMulSeminorm_toFun_of_hasCenter hU.cen) hzR hU.scales]
    have hm' : ∀ y : RatFunc K, y ∈ η'.R := fun y => by rw [htop']; exact Algebra.mem_top
    rw [η'.mul _ (hm' _) _ (hm' _)]
    have h1 := (hU.cen.2 _ (hAmR' h hhAm)).1
    have h2 := ((hU.cen.2 _ hu'R).2).2 hU.u_mem.2
    exact lt_of_le_of_lt (mul_le_of_le_one_left (η'.nonneg _) h1) h2
  set i' := ratFuncLift i v hv with hi'
  have hi'f : ∀ f, i' (i1 f) = i f := fun f => by rw [← AlgHom.comp_apply, hi', ratFuncLift_comp_toAlgHom]
  have hi'X : i' RatFunc.X = v 0 := ratFuncLift_X i v hv
  have hvt : IsPureTranscendentalExtension i' (Fin.tail v) := isPureTranscendentalExtension_tail i v hv
  let e : Fin 1 ⊕ Fin s0 ≃ Fin (s0 + 1) :=
    { toFun := Sum.elim (fun _ => 0) Fin.succ
      invFun := fun a => Fin.cases (Sum.inl 0) Sum.inr a
      left_inv := by
        rintro (a | a)
        · rw [Subsingleton.elim a 0]; rfl
        · simp
      right_inv := fun a => Fin.cases (motive := fun a => Sum.elim (fun _ => 0) Fin.succ
          (Fin.cases (motive := fun _ => Fin 1 ⊕ Fin s0) (Sum.inl 0) Sum.inr a) = a) rfl (fun b => rfl) a }
  have htr2 := hGE.trans (i := i1) (i' := i') (v := ![RatFunc.X]) (v' := Fin.tail v) (v'' := v) (c'' := c) e
    (η := η) (η' := η') (η'' := ηK) hU.vars hvt
    (fun a => by rw [Subsingleton.elim a 0]; exact hi'X.symm) (fun a => rfl) (fun a => (hcc a).1)
  have hg1 : IsGaussExtension i1 ![RatFunc.X] (fun a => c (e (Sum.inl a))) η η' := by
    convert hU.gext using 2 with a
    rw [Subsingleton.elim a 0]; rfl
  have hgK : IsGaussExtension i' (Fin.tail v) c0 η' ηK := by
    have h3 := (htr2.2 hg1).2 (by rw [hi', ratFuncLift_comp_toAlgHom]; exact hgext)
    convert h3 using 2 with b
    show c0 b = (Fin.cons m c0 : Fin (s0 + 1) → ℝ) b.succ
    rw [Fin.cons_succ]
  obtain ⟨η₁'', hg1'', -⟩ := hGE.ex i' (Fin.tail v) c0 η₁' hvt
    (fun y => ⟨y, by rw [htop1]; trivial, 1, by rw [htop1]; trivial, one_ne_zero, (div_one y).symm⟩)
    (fun a => (hc0 a).1)
  have htopK : ηK.R = ⊤ := ((hGE.top hv hgext fun a => (hcc a).1).1).2 htopη
  have htop1'' : η₁''.R = ⊤ := ((hGE.top hvt hg1'' fun a => (hc0 a).1).1).2 htop1
  obtain ⟨R'', τ'', hpt'', hcen'', hcen1'', hsp'', hdom'', hmv'', hext'', hkeeps'', hgauss''⟩ :=
    hLU η' η₁' R' ψ.τ i' (Fin.tail v) c0 ηK η₁'' htop' htop1 hU.pt hU.cen hU.cen₁ ψ.id0 hkeepsR hgR hvt hc0 hgK hg1''
  have hvpη : η₁'.v (i1 p) = η.v p := by
    obtain ⟨a, ha⟩ := hCp.1
    have hx0 : ∏ l, C.x l ^ a l ≠ 0 := prod_monomialCoord_zpow_ne_zero C a
    have ep : p = (p / ∏ l, C.x l ^ a l) * ∏ l, C.x l ^ a l := (div_mul_cancel₀ _ hx0).symm
    have hu1 : η₁'.v (i1 (p / ∏ l, C.x l ^ a l)) = 1 := toFun_eq_one_of_isUnitIn hU.cen₁ (isUnitIn_map i1 hU.dom.1 ha)
    have hu2 : η.v (p / ∏ l, C.x l ^ a l) = 1 := toFun_eq_one_of_isUnitIn C.cen ha
    have e1 : toMonoidWithZeroHom η₁' htop1 (i1 p) = toMonoidWithZeroHom η₁' htop1 (i1 (p / ∏ l, C.x l ^ a l)) * ∏ l, toMonoidWithZeroHom η₁' htop1 (i1 (C.x l)) ^ a l := by
      conv_lhs => rw [ep]
      rw [map_mul, map_mul, map_prod, map_prod]; simp only [map_zpow₀]
    have e2 : toMonoidWithZeroHom η htopη p = toMonoidWithZeroHom η htopη (p / ∏ l, C.x l ^ a l) * ∏ l, toMonoidWithZeroHom η htopη (C.x l) ^ a l := by
      conv_lhs => rw [ep]
      rw [map_mul, map_prod]; simp only [map_zpow₀]
    simp only [toMonoidWithZeroHom_apply] at e1 e2
    rw [e1, e2, hu1, hu2]; simp only [hU.xval]
  set z : RatFunc K := i1 h * (RatFunc.X / i1 (h ^ Nn)) with hz
  set T : K' := ∏ b, Fin.tail v b with hT
  set ps : K' := i' z * T with hps
  have hps' : ps = i h * (v 0 / i (h ^ Nn)) * T := by rw [hps, hz, map_mul, map_div₀, hi'f, hi'f, hi'X]
  have hV1 : ∀ y, η₁''.v (i' y) = η₁'.v y := fun y => (hg1''.1.2 y).symm
  have hVt : ∀ b, η₁''.v (Fin.tail v b) = c0 b := hg1''.2.2.1
  have hVv0 : η₁''.v (v 0) = m := by rw [← hi'X, hV1]; simpa using hU.gext₁.2.2.1 0
  have hva : ∀ a, η₁''.v (v a) = c a := fun a => Fin.cases (motive := fun a => η₁''.v (v a) = c a)
    (by rw [hVv0, hc, Fin.cons_zero]) (fun b => by rw [hc, Fin.cons_succ]; exact hVt b) a
  have hvps : η₁''.v ps < 1 := by
    rw [← toMonoidWithZeroHom_apply η₁'' htop1'', hps, map_mul, toMonoidWithZeroHom_apply, hV1, hT, map_prod]
    simp only [toMonoidWithZeroHom_apply, hVt]
    exact mul_lt_one_of_nonneg_of_lt_one_left (η₁'.nonneg _) hvz
      (Finset.prod_le_one₀ (fun b _ => (hc0 b).1.le) (fun b _ => (hc0 b).2.le))
  have hvΦ : ∀ a, η₁''.v (i p ^ N / v a) < 1 := by
    intro a
    rw [← toMonoidWithZeroHom_apply η₁'' htop1'', map_div₀, map_pow, toMonoidWithZeroHom_apply, toMonoidWithZeroHom_apply, ← hi'f, hV1, hvpη, hva]
    exact (div_lt_one (hcc a).1).2 (hN a)
  set Φ : Finset K' := insert ps (Finset.univ.image fun a => i p ^ N / v a) with hΦ
  have hΦm : ∀ g ∈ Φ, ∃ f, C.IsMonomial f ∧ ∃ (a : ℤ) (e : Fin s0 → ℤ),
      g = i' (i1 f) * i' RatFunc.X ^ a * ∏ b, Fin.tail v b ^ e b := by
    intro g hg
    rw [hΦ, Finset.mem_insert] at hg
    rcases hg with rfl | hg
    · refine ⟨h / h ^ Nn, isMonomial_div hR C hP.h_mon (isMonomial_pow hR C hP.h_mon _), 1, fun _ => 1, ?_⟩
      rw [hps', hT, hi'f, hi'X, map_div₀]; simp only [zpow_one]; ring
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hg
      refine Fin.cases ?_ (fun b => ?_) a
      · refine ⟨p ^ N, isMonomial_pow hR C hCp.1 N, -1, fun _ => 0, ?_⟩
        rw [hi'f, hi'X]; simp only [zpow_zero, Finset.prod_const_one, mul_one, zpow_neg_one, map_pow]
        rw [div_eq_mul_inv]
      · refine ⟨p ^ N, isMonomial_pow hR C hCp.1 N, 0, Pi.single b (-1), ?_⟩
        rw [hi'f, Finset.prod_eq_single b (fun b' _ hb' => by rw [Pi.single_eq_of_ne hb', zpow_zero]) (by simp)]
        simp only [zpow_zero, mul_one, Pi.single_eq_same, zpow_neg_one, map_pow]
        rw [div_eq_mul_inv]; rfl
  obtain ⟨C₁, hden1, hsees1, hkept1, hKA1⟩ := hUC' K' i' (Fin.tail v) η₁'' hvt hg1'' Φ hΦm
  have hKA : IsKeptByExtensionsAndVariableTori P i v C₁ := by
    have e1 : i'.comp i1 = i := ratFuncLift_comp_toAlgHom i v hv
    have e2 : (Fin.cons (i' RatFunc.X) (Fin.tail v) : Fin (s0 + 1) → K') = v := by
      rw [hi'X]; exact Fin.cons_self_tail v
    rw [e1, e2] at hKA1; exact hKA1
  have hfixT : τ'' (i' ψ.T) = MvPowerSeries.C (i' ψ.T) := by
    ext d; rw [hext''.1 ψ.T d, ψ.expand_radius, coeff_C, coeff_C]; split_ifs <;> simp
  let ψ'' : LocalPresentation k K' := { N := ψ.N, τ := τ'', id0 := hmv'', T := i' ψ.T, ε := ψ.ε, expand_radius := hfixT }
  have hmap : ∀ y, τ'' (i' y) = MvPowerSeries.map i'.toRingHom (ψ.τ y) := fun y => by
    ext d; rw [coeff_map, hext''.1 y d]; rfl
  have hsp2 := hB.spec_iff.1 hsp''
  have htR'' : ∀ b, Fin.tail v b ∈ R'' := fun b => hsp2.2.1 (Algebra.subset_adjoin (Or.inr ⟨b, rfl⟩))
  have hR'R'' : ∀ y ∈ R', i' y ∈ R'' := fun y hy => hdom''.1 ⟨y, hy, rfl⟩
  have hscal : MapsToUnitMultiple (R'' : Set K') τ'' ps := by
    obtain ⟨w, hw, hw1, hwe⟩ := hU.scales
    refine ⟨MvPowerSeries.map i'.toRingHom w, fun d => ?_, ?_, ?_⟩
    · rw [coeff_map]; exact hR'R'' _ (hw d)
    · rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hw1, map_one]
    · rw [hps, map_mul, hmap, hwe, map_mul, map_C, hT, map_prod]
      simp only [hext''.2]
      rw [← map_prod (MvPowerSeries.C (σ := Fin ψ.N) (R := K')), map_mul (MvPowerSeries.C (σ := Fin ψ.N) (R := K'))]
      simp only [RingHom.coe_coe, AlgHom.toRingHom_eq_coe]; ring
  have hR''C1 : R'' ≤ C₁.R := by
    intro y hy
    obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hsp2.2.2 y hy
    rw [div_eq_mul_inv]
    exact C₁.R.mul_mem (hden1.1 ha) (isUnitIn_of_hasCenter hcen1'' C₁.cen (hden1.1 hb) hbu).2.2
  have hden1'' : C₁.HasMonomialDenominators R'' := ⟨hR''C1, fun f hf => by
    obtain ⟨b, hb, hbm, hfb⟩ := hden1.2 f hf
    exact ⟨b, hsp2.2.1 hb, hbm, hsp2.2.1 hfb⟩⟩
  have hseesps := hsees1 ps (by rw [hΦ]; exact Finset.mem_insert_self _ _)
  have hz0 : z ≠ 0 := mul_ne_zero hih0 (div_ne_zero hu0 hiH0)
  have hT0 : T ≠ 0 := Finset.prod_ne_zero_iff.2 fun b _ => hvt.1.ne_zero b
  have hps0 : ps ≠ 0 := mul_ne_zero ((map_ne_zero i').2 hz0) hT0
  have hpsR : ps ∈ R'' := R''.mul_mem (hR'R'' z hzR) (Subalgebra.prod_mem _ fun b _ => htR'' b)
  obtain ⟨C', hden', hsat', hmono', hkd'⟩ := hDG ηK η₁'' R'' ψ'' C₁ ps htopK htop1'' hpt'' hcen'' hpsR hps0
    hkeeps'' hscal hgauss'' hden1'' hseesps.1 (hseesps.2.2 hvps) (hkept1 τ'' hext'')
  have hR''C : R'' ≤ C'.R := hden'.1
  have hCC : ∀ f ∈ C.R, i f ∈ C'.R := fun f hf => hR''C (by rw [← hi'f]; exact hR'R'' _ (hU.dom.1 ⟨f, hf, rfl⟩))
  have hAmC : ∀ f ∈ Am, i f ∈ C'.R := fun f hf => hR''C (by rw [← hi'f]; exact hR'R'' _ (hAmR' f hf))
  have hv0C : v 0 ∈ C'.R := hR''C (by rw [← hi'X]; exact hR'R'' _ huR)
  have htC : ∀ b, Fin.tail v b ∈ C'.R := fun b => hR''C (htR'' b)
  have hvC : ∀ a, v a ∈ C'.R := fun a => Fin.cases (motive := fun a => v a ∈ C'.R) hv0C (fun b => htC b) a
  have hTC : T ∈ C'.R := Subalgebra.prod_mem _ fun b _ => htC b
  have hu'C : v 0 / i (h ^ Nn) ∈ C'.R := by
    have := hR''C (hR'R'' _ hu'R); rwa [map_div₀, hi'f, hi'X] at this
  have hpC : p ∈ C.R := hCp.2.1 hp1.le
  have hipC : i p ∈ C'.R := hCC p hpC
  have hih0' : i h ≠ 0 := (map_ne_zero i).2 hh0
  have hiHK : i (h ^ Nn) ≠ 0 := (map_ne_zero i).2 (pow_ne_zero _ hh0)
  have hdvd : ∀ mm cc : K', mm ∈ C'.R → mm ≠ 0 → cc ∈ C'.R → ps = mm * cc → C'.IsMonomial mm :=
    fun mm cc hm hm0 hc1 e => (hmono' mm hm).1 (mem_monomials_of_eq_mul hm hm0 hc1 e)
  have hmonx : ∀ l, C'.IsMonomial (i (C.x l)) := fun l => by
    have hx := hP.div l
    have hx0 : i (C.x l) ≠ 0 := (map_ne_zero i).2 (C.x_ne l)
    refine hdvd _ (i (h / C.x l) * (v 0 / i (h ^ Nn)) * T) (hAmC _ hx.1) hx0
      (C'.R.mul_mem (C'.R.mul_mem (hAmC _ hx.2) hu'C) hTC) ?_
    rw [hps', map_div₀]; field_simp
  have hunit : ∀ e, Desingularization.LogRegularModels.IsUnitIn C.R e → Desingularization.LogRegularModels.IsUnitIn C'.R (i e) := fun e he => by
    rw [← hi'f]; exact isUnitIn_of_le hR''C (isUnitIn_map i' hdom''.1 (isUnitIn_map i1 hU.dom.1 he))
  have hmonT : ∀ f, C.IsMonomial f → C'.IsMonomial (i f) := fun f hf => isMonomial_map hR C C' i hmonx hunit hf
  set Bv := Algebra.adjoin k (i '' (A : Set K) ∪ Set.range v) with hBv
  have hSA : ∀ f ∈ A, i f ∈ monomialLocalization hR C' Bv := fun f hf =>
    ⟨1, Bv.one_mem, isMonomial_of_isUnitIn C' (isUnitIn_one _), by rw [mul_one]; exact Algebra.subset_adjoin (Or.inl ⟨f, hf, rfl⟩)⟩
  have hSv : ∀ a, v a ∈ monomialLocalization hR C' Bv := fun a =>
    ⟨1, Bv.one_mem, isMonomial_of_isUnitIn C' (isUnitIn_one _), by rw [mul_one]; exact Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩)⟩
  have hstep : ∀ (X Y : Set K), (∀ f ∈ X, i f ∈ monomialLocalization hR C' Bv) → (∀ f ∈ Y, ∃ b ∈ X, C.IsMonomial b ∧ f * b ∈ X) →
      ∀ f ∈ Y, i f ∈ monomialLocalization hR C' Bv := fun X Y hX hY f hf => by
    obtain ⟨b, hb, hbm, hfb⟩ := hY f hf
    have e : i f = i (f * b) * (i b)⁻¹ := by
      rw [map_mul, mul_inv_cancel_right₀ ((map_ne_zero i).2 (ne_zero_of_isMonomial C hbm))]
    rw [e]; exact Subalgebra.mul_mem _ (hX _ hfb) (inv_mem_monomialLocalization_of_isMonomial hR C' Bv (hX b hb) (hmonT b hbm))
  have hSA' := hstep A A' hSA hP.den0
  have hSAm := hstep A' Am hSA' hP.den1
  have hR'S : ∀ y ∈ R', i' y ∈ monomialLocalization hR C' Bv := by
    intro y hy
    obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hsp.2.2 y hy
    have hD : Algebra.adjoin k (i1 '' (Am : Set K) ∪ {RatFunc.X / i1 (h ^ Nn)}) ≤ (monomialLocalization hR C' Bv).comap i' := by
      refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
      · rintro _ ⟨f, hf, rfl⟩; rw [SetLike.mem_coe, Subalgebra.mem_comap, hi'f]; exact hSAm f hf
      · rintro _ rfl; rw [SetLike.mem_coe, Subalgebra.mem_comap]
        rw [map_div₀, hi'f, hi'X, div_eq_mul_inv]
        exact Subalgebra.mul_mem _ (hSv 0) (inv_mem_monomialLocalization_of_isMonomial hR C' Bv (hSAm _ hHAm) (hmonT _ (isMonomial_pow hR C hP.h_mon _)))
    rw [map_div₀, div_eq_mul_inv]
    exact Subalgebra.mul_mem _ (hD ha) (inv_mem_monomialLocalization hR C' Bv (hD hb) (isUnitIn_of_le hR''C (isUnitIn_map i' hdom''.1 hbu)))
  have hR''S : R'' ≤ monomialLocalization hR C' Bv :=
    le_of_mem_spec_of_inv_mem hB hsp'' hR''C (Algebra.adjoin_le (Set.union_subset (by rintro _ ⟨y, hy, rfl⟩; exact hR'S y hy)
      (by rintro _ ⟨b, rfl⟩; exact hSv b.succ))) (fun f hf hfu => inv_mem_monomialLocalization hR C' Bv hf hfu)
  have hBvC : Bv ≤ C'.R := Algebra.adjoin_le (Set.union_subset
    (by rintro _ ⟨f, hf, rfl⟩; exact hAmC f (hP.le' (hP.le hf))) (by rintro _ ⟨a, rfl⟩; exact hvC a))
  have hdenB := hasMonomialDenominators_of_le hR C' hR''S hden' hBvC
  have hiH : i (h ^ Nn) = i h ^ Nn := map_pow i h Nn
  have hvne : ∀ a, v a ≠ 0 := fun a => hv.1.ne_zero a
  have hG2 : ∀ a, i p ^ N / v a ∈ C'.R := by
    intro a
    have hf1 : i p ^ N / v a ∈ C₁.R := (hsees1 _ (by
      rw [hΦ]; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ a)))).2.1 (hvΦ a).le
    refine hsat' _ hf1 (Nn + 1) ?_
    refine Fin.cases (motive := fun a => ps ^ (Nn + 1) * (i p ^ N / v a) ∈ C'.R) ?_ (fun b => ?_) a
    · have h0 := hvne 0
      have hw0 : v 0 / i (h ^ Nn) ≠ 0 := div_ne_zero h0 hiHK
      have ev0 : v 0 / i (h ^ Nn) * i h ^ Nn = v 0 := by rw [← hiH]; exact div_mul_cancel₀ _ hiHK
      have key : ∀ (w a t q : K'), w ≠ 0 → a ≠ 0 →
          (a * w * t) ^ (Nn + 1) * (q / (w * a ^ Nn)) = a * w ^ Nn * t ^ (Nn + 1) * q := by
        intro w a t q hw ha; field_simp; ring
      have e : ps ^ (Nn + 1) * (i p ^ N / v 0) = i h * (v 0 / i (h ^ Nn)) ^ Nn * T ^ (Nn + 1) * i p ^ N := by
        have := key (v 0 / i (h ^ Nn)) (i h) T (i p ^ N) hw0 hih0'
        rw [ev0] at this; rw [hps']; exact this
      rw [e]
      exact C'.R.mul_mem (C'.R.mul_mem (C'.R.mul_mem (hAmC h hhAm) (C'.R.pow_mem hu'C _)) (C'.R.pow_mem hTC _))
        (C'.R.pow_mem hipC _)
    · have h0 := hvne b.succ
      have eT : T = v b.succ * ∏ b' ∈ Finset.univ.erase b, Fin.tail v b' :=
        (Finset.mul_prod_erase _ (Fin.tail v) (Finset.mem_univ b)).symm
      have e2 : ps / v b.succ = i h * (v 0 / i (h ^ Nn)) * ∏ b' ∈ Finset.univ.erase b, Fin.tail v b' := by
        rw [hps', eT]; field_simp
      have e : ps ^ (Nn + 1) * (i p ^ N / v b.succ) = ps ^ Nn * (ps / v b.succ) * i p ^ N := by ring
      rw [e, e2]
      exact C'.R.mul_mem (C'.R.mul_mem (C'.R.pow_mem (hR''C hpsR) _) (C'.R.mul_mem (C'.R.mul_mem (hAmC h hhAm) hu'C)
        (Subalgebra.prod_mem _ fun b' _ => htC b'))) (C'.R.pow_mem hipC _)
  have hhC : h ∈ C.R := (hB.spec_iff.1 hP.mem).2.1 hhAm
  obtain ⟨M0, hM0⟩ := exists_pow_div_mem_of_isMonomial hR C hhC hP.h_mon (hCp.2.2 hp1)
  have hdvdP : ∃ d ∈ C'.R, i p ^ (M0 + N + N * s0) = ps * d := by
    refine ⟨i (p ^ M0 / h) * (i (h ^ Nn) * (i p ^ N / v 0)) * ∏ b : Fin s0, (i p ^ N / v b.succ), ?_, ?_⟩
    · exact C'.R.mul_mem (C'.R.mul_mem (hCC _ hM0) (C'.R.mul_mem (hAmC _ hHAm) (hG2 0)))
        (Subalgebra.prod_mem _ fun b _ => hG2 b.succ)
    · have hT' : T = ∏ b : Fin s0, v b.succ := rfl
      have hT0' : (∏ b : Fin s0, v b.succ) ≠ 0 := hT0
      have h0 := hvne 0
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hps', hT']
      simp only [map_div₀, map_pow]
      field_simp; ring
  obtain ⟨d, hd, hde⟩ := hdvdP
  have hG4 : i p / ∏ l, C'.x l ∈ C'.R := by
    refine div_prod_monomialCoord_mem_of_forall_div_mem hR C' (fun l l' hl => monomialCoord_div_monomialCoord_not_mem hR C' hSncLogCoordProperties l l' hl) hipC (fun l => ?_) Finset.univ
    obtain ⟨n1, c1, hc1, e1⟩ := exists_pow_eq_mul_of_mem_monomials ((hmono' _ (ExistsStableChartAtMultiGaussExtension.monomialCoord_mem hR C' l)).2 (isMonomial_monomialCoord C' l))
    refine ExistsStableChartAtMultiGaussExtension.div_monomialCoord_mem_of_pow_div_mem hR C' l hipC ((M0 + N + N * s0) * n1) ?_
    have e2 : i p ^ ((M0 + N + N * s0) * n1) / C'.x l = c1 * d ^ n1 := by
      rw [pow_mul, hde, mul_pow, e1]; field_simp [C'.x_ne l]
    rw [e2]; exact C'.R.mul_mem hc1 (C'.R.pow_mem hd n1)
  set Z := away C'.R ps with hZ
  have hCZ : C'.R ≤ Z := le_away _ _
  have hxZ : ∀ l, Desingularization.LogRegularModels.IsUnitIn Z (C'.x l) := fun l => isUnitIn_away_of_mem_monomials hps0 ((hmono' _ (ExistsStableChartAtMultiGaussExtension.monomialCoord_mem hR C' l)).2 (isMonomial_monomialCoord C' l))
  have hmonZ : ∀ b, C'.IsMonomial b → Desingularization.LogRegularModels.IsUnitIn Z b := fun b hb => isUnitIn_of_isMonomial C' hCZ hxZ hb
  have hR0C : R₀' ≤ C.R :=
    le_of_hasCenter_of_mem_spec hB hP.setup.mem hP.setup.cen C.cen (le_trans hP.le' (hB.spec_iff.1 hP.mem).2.1)
  have hkeptT : ∀ {σ : Type} (τ : SeriesAlgHom k K' σ), IsDeformation τ → (∀ f ∈ Am, i f ∈ seriesCoeffSubalgebra Z τ) → (∀ a, v a ∈ seriesCoeffSubalgebra Z τ) →
      ∀ f ∈ R'', HasCoeffsIn (Z : Set K') (τ f) := by
    intro σ τ hτ hA hva f hf
    have hinv : ∀ f ∈ seriesCoeffSubalgebra Z τ, Desingularization.LogRegularModels.IsUnitIn Z f → f⁻¹ ∈ seriesCoeffSubalgebra Z τ := fun f hf hfu => inv_mem_seriesCoeffSubalgebra hS hτ hf hfu
    have hR'T : ∀ y ∈ R', i' y ∈ seriesCoeffSubalgebra Z τ := by
      intro y hy
      obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hsp.2.2 y hy
      have hD : Algebra.adjoin k (i1 '' (Am : Set K) ∪ {RatFunc.X / i1 (h ^ Nn)}) ≤ (seriesCoeffSubalgebra Z τ).comap i' := by
        refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
        · rintro _ ⟨f, hf, rfl⟩; rw [SetLike.mem_coe, Subalgebra.mem_comap, hi'f]; exact hA f hf
        · rintro _ rfl; rw [SetLike.mem_coe, Subalgebra.mem_comap]
          rw [map_div₀, hi'f, hi'X, div_eq_mul_inv]
          exact Subalgebra.mul_mem _ (hva 0) (hinv _ (hA _ hHAm) (hmonZ _ (hmonT _ (isMonomial_pow hR C hP.h_mon _))))
      rw [map_div₀, div_eq_mul_inv]
      exact Subalgebra.mul_mem _ (hD ha) (hinv _ (hD hb) (isUnitIn_of_le hCZ (isUnitIn_of_le hR''C (isUnitIn_map i' hdom''.1 hbu))))
    have hle : R'' ≤ seriesCoeffSubalgebra Z τ := le_of_mem_spec_of_inv_mem hB hsp'' (le_trans hR''C hCZ)
      (Algebra.adjoin_le (Set.union_subset (by rintro _ ⟨y, hy, rfl⟩; exact hR'T y hy)
        (by rintro _ ⟨b, rfl⟩; exact hva b.succ))) hinv
    exact hle hf
  refine ⟨C', hdenB, hG2, hmonT p hCp.1, hG4, fun q hq τ' hext => ?_, fun b τ' htor => ?_⟩
  · have hmv : IsDeformation τ' := isDeformation_of_isPureTranscendentalExtension hv τ'
      (fun f => by rw [← coeff_zero_eq_constantCoeff_apply, hext.1 f 0, coeff_zero_eq_constantCoeff_apply, q.id0])
      (fun a => by rw [hext.2 a, constantCoeff_C])
    refine hkd' τ' hmv (hKA.1 q hq τ' hext) (hkeptT τ' hmv ?_ (fun a => mem_seriesCoeffSubalgebra.2 (by rw [hext.2 a]; exact hasCoeffsIn_C (hCZ (hvC a)))))
    obtain ⟨S, hfam, hdenS⟩ := hP.denS q hq
    have hSs : ∀ s ∈ (S : Set K), i s ∈ seriesCoeffSubalgebra Z τ' := fun s hs => mem_seriesCoeffSubalgebra.2 fun d => by
      rw [hext.1 s d]; exact hCZ (hCC _ (hR0C (hfam.car.1 (hfam.car.2.1 s hs d))))
    have hinv := fun f hf hfu => inv_mem_seriesCoeffSubalgebra hS hmv (Z := Z) (f := f) hf hfu
    have hA' := map_mem_of_mul_isMonomial_mem i C (S : Set K) (A' : Set K) hSs hdenS (fun b hb => hmonZ _ (hmonT b hb)) hinv
    exact map_mem_of_mul_isMonomial_mem i C (A' : Set K) (Am : Set K) hA' hP.den1 (fun b hb => hmonZ _ (hmonT b hb)) hinv
  · have hmv : IsDeformation τ' := isDeformation_of_isPureTranscendentalExtension hv τ' (fun f => by rw [htor.1 f, constantCoeff_C])
      (fun a => by rw [htor.2 a]; split_ifs <;> simp)
    refine hkd' τ' hmv (hKA.2 b τ' htor) (hkeptT τ' hmv
      (fun f hf => mem_seriesCoeffSubalgebra.2 (by rw [htor.1 f]; exact hasCoeffsIn_C (hCZ (hAmC f hf)))) (fun a => mem_seriesCoeffSubalgebra.2 ?_))
    rw [htor.2 a]; split_ifs
    · exact hasCoeffsIn_mul (hasCoeffsIn_C (hCZ (hvC a))) hasCoeffsIn_one_add_X
    · exact hasCoeffsIn_C (hCZ (hvC a))
end Desingularization.SemistableReduction.SingularLocusIdeals
