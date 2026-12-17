import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.AdmissibleOfNullAdmissible
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.LinearSubstitution
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.TranslationBallExistence
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.AdmissibleBlowupTube
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.GaussPointExistence
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.TorusCoordinateAdmissibility
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.LinearCoefficients Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.PolydiscBoundedness
universe u
variable (k : Type u) [Field k]

theorem exists_isInvariantUnderPolydisc_of_constantCoeffSection (hGaussBoundRules : GaussBoundRules k) (hPowerSeriesHomExtensionLaws : PowerSeriesHomExtensionLaws k) {K : Type u} [Field K] [Algebra k K] {σ : Type} [Fintype σ] [DecidableEq σ]
    (η : SeminormPoint k K) (q : PowerSeriesHom k K σ) (x : σ → K) (ε : σ → Bool) (hR : η.R = ⊤) (hb : IsTranslationBall k q x ε) {n : ℕ}
    (q0 : PowerSeriesHom k K (Fin n)) (hq0 : IsConstantCoeffSection q0) (r0 : ℝ) (hr0 : 0 < r0) (hfix : IsInvariantUnderPolydisc η (fun _ => r0) q0) (e : σ ≃ Fin n)
    (hdet : (Matrix.of fun j l => (if ε j then (x j)⁻¹ else 1) * coeff (Finsupp.single (e l) 1) (q0 (x j))).det ≠ 0) :
    ∃ r, 0 < r ∧ IsInvariantUnderPolydisc η (fun _ => r) q := by
  classical
  set s0 := min r0 1 with hs0
  have hs0p : 0 < s0 := lt_min hr0 one_pos
  have hs01 : s0 ≤ 1 := min_le_right _ _
  have hmem : ∀ f : K, f ∈ η.R := fun f => by rw [hR]; trivial
  have hfix' : IsInvariantUnderPolydisc η (fun _ => s0) q0 := fun f hf =>
    hGaussBoundRules.mono (hfix f hf) (fun _ => ⟨hs0p.le, min_le_left _ _⟩) le_rfl
  have hx0 : ∀ j, ε j = true → x j ≠ 0 := hb.2.2.2.2
  let w : σ → K := fun j => if ε j then (x j)⁻¹ else 1
  have hw : ∀ j, w j ≠ 0 := fun j => by
    by_cases h : ε j = true
    · simp only [w, if_pos h]; exact inv_ne_zero (hx0 j h)
    · simp only [w, if_neg h]; exact one_ne_zero
  let h : σ → MvPowerSeries (Fin n) K := fun j =>
    if ε j then MvPowerSeries.C (x j)⁻¹ * q0 (x j) - 1 else q0 (x j) - MvPowerSeries.C (x j)
  have hh0 : ∀ j, constantCoeff (h j) = 0 := by
    intro j
    by_cases hε : ε j = true
    · simp only [h, if_pos hε, map_sub, map_mul, constantCoeff_C, hq0 (x j), map_one,
        inv_mul_cancel₀ (hx0 j hε), sub_self]
    · simp only [h, if_neg hε, map_sub, constantCoeff_C, hq0 (x j), sub_self]
  have hcoef : ∀ j d, d ≠ 0 → coeff d (h j) = w j * coeff d (q0 (x j)) := by
    intro j d hd
    by_cases hε : ε j = true
    · simp [h, w, hε, coeff_C_mul, coeff_one, hd]
    · simp [h, w, hε, coeff_C, hd]
  have hsep : GeneratesOverPthPowers k (Sum.elim x (Empty.elim : Empty → K)) := by
    have : Set.range (Sum.elim x (Empty.elim : Empty → K)) = Set.range x := by
      rw [Set.Sum.elim_range, Set.range_eq_empty (Empty.elim : Empty → K), Set.union_empty]
    show IsPGenerating (⊤ : Subalgebra k K) _
    rw [this]; exact hb.2.1
  have hfac : ∀ f, q0 f = subst h (q f) := by
    refine hPowerSeriesHomExtensionLaws.fac q q0 x ε (Empty.elim : Empty → K) 1 h hb.1 hq0 hsep hb.2.2.2.1 (fun b => b.elim) hh0 (fun j => ?_)
    by_cases hε : ε j = true
    · rw [if_pos hε]; simp only [h, if_pos hε, map_one, one_mul]
      rw [add_sub_cancel, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (hx0 j hε), map_one, one_mul]
    · rw [if_neg hε]; simp only [h, if_neg hε, map_one, one_mul]
      rw [add_sub_cancel]
  let L : Matrix σ σ K := Matrix.of fun j l => coeff (Finsupp.single (e l) 1) (h j)
  have hL : L = Matrix.of fun j l => w j * coeff (Finsupp.single (e l) 1) (q0 (x j)) := by
    ext j l; exact hcoef j _ (Finsupp.single_ne_zero.2 one_ne_zero)
  have hdet : L.det ≠ 0 := by
    rw [hL]; exact hdet
  have hu : IsUnit L.det := isUnit_iff_ne_zero.2 hdet
  set N : Matrix σ σ K := L⁻¹ with hNdef
  have hLN : L * N = 1 := Matrix.mul_nonsing_inv L hu
  have hNL : N * L = 1 := Matrix.nonsing_inv_mul L hu
  set M : ℝ := 1 + ∑ j, η.v (x j) with hMdef
  have hM1 : 1 ≤ M := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => η.nonneg _)
  have hxM : ∀ j, η.v (x j) ≤ M := fun j =>
    (Finset.single_le_sum (fun j _ => η.nonneg (x j)) (Finset.mem_univ j)).trans (le_add_of_nonneg_left zero_le_one)
  have hhb : ∀ j d, d ≠ 0 → η.v (coeff d (h j)) * s0 ^ d.degree ≤ M := by
    intro j d hd
    have hq := (hfix' (x j) (hmem _)).2 d
    rw [hGaussBoundRules.rp_const] at hq
    rw [hcoef j d hd, toFun_mul η hR]
    by_cases hε : ε j = true
    · simp only [w, if_pos hε]
      rw [toFun_inv η hR _ (hx0 j hε)]
      have hxp := toFun_pos η hR _ (hx0 j hε)
      calc (η.v (x j))⁻¹ * η.v (coeff d (q0 (x j))) * s0 ^ d.degree
            = (η.v (x j))⁻¹ * (η.v (coeff d (q0 (x j))) * s0 ^ d.degree) := by ring
        _ ≤ (η.v (x j))⁻¹ * η.v (x j) := mul_le_mul_of_nonneg_left hq (inv_nonneg.2 hxp.le)
        _ = 1 := inv_mul_cancel₀ hxp.ne'
        _ ≤ M := hM1
    · simp only [w, if_neg hε]
      rw [η.one, one_mul]; exact hq.trans (hxM j)
  set Nm : ℝ := 1 + ∑ i, ∑ l, η.v (N i l) with hNmdef
  have hNm : ∀ i l, η.v (N i l) ≤ Nm := fun i l =>
    ((Finset.single_le_sum (fun l _ => η.nonneg (N i l)) (Finset.mem_univ l)).trans
      (Finset.single_le_sum (f := fun i => ∑ l, η.v (N i l)) (fun i _ => Finset.sum_nonneg fun l _ => η.nonneg _)
        (Finset.mem_univ i))).trans (le_add_of_nonneg_left zero_le_one)
  have hNm1 : 1 ≤ Nm := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => η.nonneg _)
  have hA : 1 ≤ Nm * M := one_le_mul_of_one_le_of_one_le hNm1 hM1
  obtain ⟨lam, hl0, hl1, hlam⟩ := exists_ne_zero_toFun_pow_mul_le_one η hR s0 (Nm * M) hs0p hs01 hA
  have hlp : 0 < η.v lam := toFun_pos η hR lam hl0
  let mm : σ → MvPowerSeries σ K := fun i => ∑ l, MvPowerSeries.C ((lam⁻¹ • N) i l) * X l
  let m' : σ → MvPowerSeries σ K := fun j => ∑ i, MvPowerSeries.C ((lam • L) j i) * X i
  have hmm' : ∀ j, subst mm (m' j) = X j := fun j =>
    subst_linear_eq_X_of_mul_eq_one (lam • L) (lam⁻¹ • N) (by
      rw [Matrix.smul_mul, Matrix.mul_smul, hLN, smul_smul, mul_inv_cancel₀ hl0, one_smul]) j
  let sl : Fin n → MvPowerSeries (Fin n) K := (fun _ : Fin n => lam) • (X : Fin n → MvPowerSeries (Fin n) K)
  let c : σ → MvPowerSeries (Fin n) K := fun i => subst sl (subst h (mm i))
  have hsl0 : ∀ i, constantCoeff (sl i) = 0 := fun i => by simp [sl]
  have hmm0 : ∀ i, constantCoeff (mm i) = 0 := fun i => by simp [mm]
  have hhS : HasSubst h := hasSubst_of_constantCoeff_zero hh0
  have hmmS : HasSubst mm := hasSubst_of_constantCoeff_zero hmm0
  have hm'S : HasSubst m' := hasSubst_of_constantCoeff_zero (fun i => by simp [m'])
  have hslS : HasSubst sl := hasSubst_of_constantCoeff_zero hsl0
  have hhm0 : ∀ i, constantCoeff (subst h (mm i)) = 0 := fun i => by
    rw [PushedValuationIsInvariant.constantCoeff_subst_of_constantCoeff_eq_zero hhS hh0, hmm0]
  have hhmS : HasSubst (fun i => subst h (mm i)) := hasSubst_of_constantCoeff_zero hhm0
  have hc0 : ∀ i, constantCoeff (c i) = 0 := fun i => by
    simp only [c]; rw [PushedValuationIsInvariant.constantCoeff_subst_of_constantCoeff_eq_zero hslS hsl0, hhm0]
  have hsubh : ∀ i, subst h (mm i) = ∑ l, MvPowerSeries.C ((lam⁻¹ • N) i l) * h l := by
    intro i; simp only [mm]
    rw [← coe_substAlgHom hhS, map_sum]
    simp only [map_mul, coe_substAlgHom, subst_C, subst_X hhS]
  have hprod : ∀ d : Fin n →₀ ℕ, (d.prod fun _ m => lam ^ m) = lam ^ d.degree := fun d => by
    rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
  have hcoefc : ∀ i d, coeff d (c i) = lam ^ d.degree * ∑ l, (lam⁻¹ • N) i l * coeff d (h l) := by
    intro i d
    simp only [c, sl]
    rw [← rescale_eq_subst, coeff_rescale, hprod, hsubh, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [coeff_C_mul]
  have hJ : (Matrix.of fun i l => coeff (Finsupp.single (e l) 1) (c i)) = 1 := by
    ext i l
    rw [Matrix.of_apply, hcoefc, Finsupp.degree_single, pow_one]
    have : ∑ j, (lam⁻¹ • N) i j * coeff (Finsupp.single (e l) 1) (h j) = lam⁻¹ * (N * L) i l := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [L, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]; ring
    rw [this, hNL, ← mul_assoc, mul_inv_cancel₀ hl0, one_mul]
  have hZeroConstantCoeff : HasZeroConstantCoeffIn ((valuationSubalgebra η hR : Subalgebra k K) : Set K) c := by
    intro i
    refine ⟨fun d => ?_, hc0 i⟩
    show η.v (coeff d (c i)) ≤ 1
    by_cases hd0 : d = 0
    · subst hd0; rw [coeff_zero_eq_constantCoeff_apply, hc0 i, toFun_zero η hR]; exact zero_le_one
    by_cases hd1 : d.degree = 1
    · obtain ⟨s, hs⟩ : d ∈ Set.range (fun a : Fin n => (Finsupp.single a (1 : ℕ) : Fin n →₀ ℕ)) := by
        rw [Finsupp.range_single_one]; exact hd1
      subst hs
      have := congrFun (congrFun hJ i) (e.symm s)
      simp only [Matrix.of_apply, Equiv.apply_symm_apply] at this
      rw [this, Matrix.one_apply]
      split_ifs
      · rw [η.one]
      · rw [toFun_zero η hR]; exact zero_le_one
    · have hm2 : 2 ≤ d.degree := by
        have := (Finsupp.degree_eq_zero_iff d).not.2 hd0; omega
      set y : K := ∑ l, N i l * coeff d (h l) with hy
      have hcy : coeff d (c i) = lam ^ (d.degree - 1) * y := by
        rw [hcoefc, hy, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        have : lam ^ d.degree = lam ^ (d.degree - 1) * lam := by
          rw [← pow_succ]; congr 1; omega
        rw [this, Matrix.smul_apply, smul_eq_mul]
        field_simp
      have hyb : η.v y * s0 ^ d.degree ≤ Nm * M := by
        have hs0m : 0 < s0 ^ d.degree := pow_pos hs0p _
        have : η.v y ≤ Nm * M / s0 ^ d.degree := by
          refine toFun_sum_le η hR _ _ _ (div_nonneg (le_trans zero_le_one hA) hs0m.le) fun l _ => ?_
          rw [toFun_mul η hR, le_div_iff₀ hs0m, mul_assoc]
          exact mul_le_mul (hNm i l) (hhb l d hd0) (mul_nonneg (η.nonneg _) hs0m.le) (by linarith)
        calc η.v y * s0 ^ d.degree ≤ Nm * M / s0 ^ d.degree * s0 ^ d.degree :=
              mul_le_mul_of_nonneg_right this hs0m.le
          _ = Nm * M := div_mul_cancel₀ _ hs0m.ne'
      rw [hcy, toFun_mul η hR, toFun_pow η hR]
      exact hlam y _ hm2 hyb
  obtain ⟨c', hc'1, hc'2⟩ := hPowerSeriesHomExtensionLaws.inv (R := valuationSubalgebra η hR) c e hZeroConstantCoeff (by
    rw [hJ, Matrix.det_one]
    exact ⟨(valuationSubalgebra η hR).one_mem, one_ne_zero, by rw [inv_one]; exact (valuationSubalgebra η hR).one_mem⟩)
  have e2 : ∀ G : MvPowerSeries σ K, subst mm (subst m' G) = G := by
    intro G
    rw [subst_comp_subst_apply hm'S hmmS]
    have : (fun s => subst mm (m' s)) = (X : σ → MvPowerSeries σ K) := funext hmm'
    rw [this, subst_self]; rfl
  have hq : ∀ f, q f = subst mm (subst c' (subst sl (q0 f))) := by
    intro f
    have hF : subst c (subst m' (q f)) = subst sl (q0 f) := by
      rw [hfac f]
      have e1 : ∀ F : MvPowerSeries σ K, subst c F = subst sl (subst h (subst mm F)) := by
        intro F
        rw [subst_comp_subst_apply hmmS hhS, subst_comp_subst_apply hhmS hslS]
      rw [e1, e2]
    calc q f = subst mm (subst m' (q f)) := (e2 _).symm
      _ = subst mm (subst c' (subst c (subst m' (q f)))) := by rw [hc'2]
      _ = subst mm (subst c' (subst sl (q0 f))) := by rw [hF]
  set ρ1 : ℝ := s0 / η.v lam with hρ1d
  have hρ1 : 0 < ρ1 := div_pos hs0p hlp
  set ρ2 : ℝ := min 1 ρ1 with hρ2d
  have hρ2 : 0 < ρ2 := lt_min one_pos hρ1
  set Nm' : ℝ := 1 + ∑ i, ∑ l, η.v ((lam⁻¹ • N) i l) with hNm'd
  have hNm' : ∀ i l, η.v ((lam⁻¹ • N) i l) ≤ Nm' := fun i l =>
    ((Finset.single_le_sum (fun l _ => η.nonneg ((lam⁻¹ • N) i l)) (Finset.mem_univ l)).trans
      (Finset.single_le_sum (f := fun i => ∑ l, η.v ((lam⁻¹ • N) i l))
        (fun i _ => Finset.sum_nonneg fun l _ => η.nonneg _) (Finset.mem_univ i))).trans
      (le_add_of_nonneg_left zero_le_one)
  have hNm'1 : 1 ≤ Nm' := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => η.nonneg _)
  set ρ3 : ℝ := ρ2 / Nm' with hρ3d
  have hρ3 : 0 < ρ3 := div_pos hρ2 (lt_of_lt_of_le one_pos hNm'1)
  refine ⟨ρ3, hρ3, fun f _ => ?_⟩
  rw [hq f]
  have b1 : IsBoundedOnPolydisc η (fun _ => ρ1) (subst sl (q0 f)) (η.v f) := by
    refine hGaussBoundRules.subst (ρ := fun _ => s0) (fun _ => hs0p.le) (fun _ => hρ1.le) (hfix' f (hmem f)) (fun i => ⟨hsl0 i, ?_⟩)
    have hsi : sl i = MvPowerSeries.C lam * X i := by simp [sl, MvPowerSeries.smul_eq_C_mul]
    rw [hsi]
    have := hGaussBoundRules.mul (fun _ => hρ1.le) ((hGaussBoundRules.const (w := η) (fun _ => hρ1.le)).1 lam (hmem lam))
      ((hGaussBoundRules.const (w := η) (fun _ => hρ1.le)).2 i)
    refine hGaussBoundRules.mono this (fun _ => ⟨hρ1.le, le_rfl⟩) (le_of_eq ?_)
    simp only [hρ1d]; field_simp
  have b2 : IsBoundedOnPolydisc η (fun _ => ρ2) (subst c' (subst sl (q0 f))) (η.v f) := by
    refine hGaussBoundRules.subst (fun _ => hρ1.le) (fun _ => hρ2.le) b1 (fun i => ⟨(hc'1 i).2, ?_⟩)
    exact hGaussBoundRules.mono (isBoundedOnPolydisc_of_integral_of_constantCoeff_eq_zero η hR hGaussBoundRules (c' i) (fun d => (hc'1 i).1 d) (hc'1 i).2 ρ2 hρ2.le (min_le_left _ _))
      (fun _ => ⟨hρ2.le, le_rfl⟩) (min_le_right _ _)
  refine hGaussBoundRules.subst (fun _ => hρ2.le) (fun _ => hρ3.le) b2 (fun i => ⟨hmm0 i, ?_⟩)
  refine isBoundedOnPolydisc_sum_C_mul_X η hR hGaussBoundRules Finset.univ (fun l => (lam⁻¹ • N) i l) (fun l => l) ρ3 ρ2 hρ3.le hρ2.le (fun l _ => ?_)
  calc η.v ((lam⁻¹ • N) i l) * ρ3 ≤ Nm' * ρ3 := mul_le_mul_of_nonneg_right (hNm' i l) hρ3.le
    _ = ρ2 := by simp only [hρ3d]; field_simp

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.TorusCoordinateAdmissibility

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable (k : Type u) [Field k]

def AdmissibleWithTorusCoordinate (A : LocalizedFrame k) (lam : A.K) : Prop :=
  IsAdmissible k A lam ∧ ∃ i : Fin A.c.tor.N, A.c.tor.τ lam = C lam * (1 + X i)

def GaussPointsStabilizeBallOfTorusCoordinate : Prop := ∀ (A : LocalizedFrame k) (lam : A.K), AdmissibleWithTorusCoordinate k A lam → ∀ w ∈ A.F.tube A.space,
  ∀ η, A.c.IsGaussPoint w η → Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.IsInvariantUnderEtaleBall η

def FrameAdmissibleOfTorusCoordinate : Prop := ∀ (A : LocalizedFrame k) (lam : A.K), AdmissibleWithTorusCoordinate k A lam → A.IsAdmissible

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.TorusCoordinateAdmissibility
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.PolydiscBoundedness Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LinearPartExpansion
universe u

theorem gaussPointsStabilizeBallOfTorusCoordinate (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hGaussBoundRules : Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussBoundRules k) (hSA : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesMapProperties k)
    (hPowerSeriesHomExtensionLaws : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesHomExtensionLaws k) (hGaussPointExistsUnique : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.GaussPointExistsUnique k) (hI : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IdealSheafProperties k)
    (hN2 : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizedBlowupUniversalProperties k) : GaussPointsStabilizeBallOfTorusCoordinate k := by
  intro A lam hA w hw η hG
  classical
  have hR : η.R = ⊤ := gaussPointSupportEqTop k A lam hA.1 w hw η hG
  have hB := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.subalgebraSpec_properties k
  have hL := hGaussPointExistsUnique A.K A.j A.F A.F.X A.F.X A.c (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ModelProperties.isNormalizedBlowup_space_and_isAdmissibleIdeal hI hN2 A.F).1
    (Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.SpaceOpenInSelf.isOpenIn_self k A.F.var) A.F.inv w hw
  have hη := hL.2 η hG
  obtain ⟨ξ, hξX, hξc⟩ := hη.1.2.2
  have hfixL := hη.2.2 ξ hξX hξc
  obtain ⟨m, hm, hnull⟩ := hA.1.null
  obtain ⟨i', hi'⟩ := m.cover ξ hξX
  have hpAt : m.p i' ∈ m.presentationsAt ξ := ⟨i', rfl, ξ, hi', le_rfl, subset_rfl⟩
  obtain ⟨hnp, -⟩ := hnull i'
  obtain ⟨τ, -, hpb, hτv⟩ := hnp.basis
  obtain ⟨i0, hi0⟩ := hA.2
  have hlam0 : lam ≠ 0 := (hA.1.mono ξ hξX).2.1
  have hfp : ∀ f ∈ ξ, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm η ((m.p i').τ f) = η.v f := hfixL _ (Or.inr ⟨m, hm, hpAt⟩)
  have hft : ∀ f ∈ ξ, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm η (A.c.tor.τ f) = η.v f := hfixL _ (Or.inl rfl)
  have hkp : ∀ f ∈ ξ, HasCoeffsIn (ξ : Set A.K) ((m.p i').τ f) :=
    hasCoeffsIn_expansion_of_isLocOf _ (m.p i').id0 (hB.spec_iff.1 hi').2 ((m.chart i').2.2.1).2.1
  have hkt : ∀ f ∈ ξ, HasCoeffsIn (ξ : Set A.K) (A.c.tor.τ f) := by
    obtain ⟨A', -, hAinv, hTA, -⟩ := A.F.inv ξ hξX
    exact hasCoeffsIn_expansion_of_isLocOf A.c.tor.τ A.c.tor.id0 (hB.spec_iff.1 hTA).2 (hasCoeffsIn_expansion_of_isTorusPresentation A.c.isTor hAinv)
  have hloc : IsLocalizationOf ξ η.R := by
    obtain ⟨-, -, hfrac, -⟩ := hB.pt (isPoint_of_mem_of_isNormalSeparatedVariety A.F.var hξX)
    refine ⟨by rw [hR]; exact le_top, fun x _ => ?_⟩
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfrac x
    exact ⟨a, ha, b, hb, ⟨by rw [hR]; trivial, hb0, by rw [hR]; trivial⟩, rfl⟩
  have bd1 : ∀ {σ : Type} (F : MvPowerSeries σ A.K) (f : A.K), HasCoeffsIn (ξ : Set A.K) F → Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm η F = η.v f →
      IsBoundedOnPolydisc η (fun _ => 1) F (η.v f) := fun F f hF he =>
    (hGaussBoundRules.gauss_iff (hGaussBoundRules.keeps hξc (fun _ => ⟨zero_le_one, le_rfl⟩) hF)).1 (le_of_eq he)
  have hFixP : IsInvariantUnderPolydisc η (fun _ => (1 : ℝ)) (m.p i').τ :=
    hGaussBoundRules.frac (m.p i').τ (fun _ => zero_le_one) (m.p i').id0 hloc (fun f hf => bd1 _ f (hkp f hf) (hfp f hf))
  have hbdD : ∀ f ∈ ξ, IsBoundedOnPolydisc η (fun _ => 1) (compExpansion (m.p i').τ A.c.tor.τ f) (η.v f) := by
    intro f hf
    have h := hGaussBoundRules.double_of_fixes (ρ' := fun _ => (1 : ℝ)) (fun _ => zero_le_one) hFixP (bd1 _ f (hkt f hf) (hft f hf))
    have e1 : (Sum.elim (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) : Fin (m.p i').N ⊕ Fin A.c.tor.N → ℝ) = fun _ => 1 := by
      funext x; cases x <;> rfl
    rw [e1] at h; exact h
  let z : Fin (m.p i').N ⊕ Fin A.c.tor.N → MvPowerSeries (Fin ((m.p i').N + 1)) A.K :=
    Sum.elim (fun j => X (Fin.castSucc j)) (fun l => if l = i0 then X (Fin.last _) else 0)
  have hz0 : ∀ i, constantCoeff (z i) = 0 := by
    intro i; rcases i with j | l
    · simp [z]
    · simp only [z, Sum.elim_inr]; split_ifs <;> simp
  have hzS : HasSubst z := hasSubst_of_constantCoeff_zero hz0
  let q0 : PowerSeriesHom k A.K (Fin ((m.p i').N + 1)) :=
    ((substAlgHom (R := A.K) hzS).restrictScalars (⊥ : Subfield k)).comp ((FlattenedPowerSeries.mapCoeffsFlatten (m.p i').τ).comp A.c.tor.τ)
  have hq0 : ∀ f, q0 f = subst z (compExpansion (m.p i').τ A.c.tor.τ f) := by
    intro f
    simp only [q0, AlgHom.comp_apply, AlgHom.restrictScalars_apply, coe_substAlgHom]
    rw [FlattenedPowerSeries.compExpansion_eq_mapCoeffsFlatten]
  have hq0m : IsConstantCoeffSection q0 := by
    intro f; rw [hq0, PushedValuationIsInvariant.constantCoeff_subst_of_constantCoeff_eq_zero hzS hz0]; exact hSA.dbl_move (m.p i').id0 A.c.tor.id0 f
  have hfix0 : IsInvariantUnderPolydisc η (fun _ => (1 : ℝ)) q0 := by
    refine hGaussBoundRules.frac q0 (fun _ => zero_le_one) hq0m hloc (fun f hf => ?_)
    rw [hq0]
    refine hGaussBoundRules.subst (fun _ => zero_le_one) (fun _ => zero_le_one) (hbdD f hf) (fun i => ⟨hz0 i, ?_⟩)
    rcases i with j | l
    · exact (hGaussBoundRules.const (w := η) (fun _ => zero_le_one)).2 _
    · simp only [z, Sum.elim_inr]
      split_ifs
      · exact (hGaussBoundRules.const (w := η) (fun _ => zero_le_one)).2 _
      · exact isBoundedOnPolydisc_zero η hR _ _ zero_le_one
  let x : Fin ((m.p i').N + 1) → A.K := Fin.snoc τ lam
  let ε : Fin ((m.p i').N + 1) → Bool := Fin.snoc (α := fun _ => Bool) (fun _ => false) true
  have hp : 1 < ringExpChar A.K := by rw [Desingularization.LogResolution.ringExpChar_eq_of_algebra k A.K]; exact Desingularization.LogResolution.FFiniteCharPos.pos
  have hsep : GeneratesOverPthPowers k x := by
    show Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsPGenerating (⊤ : Subalgebra k A.K) (Set.range x)
    refine ⟨hp, fun _ _ => Algebra.mem_top, fun f _ => ?_⟩
    obtain ⟨a, ha, -⟩ := hpb f
    rw [ha]
    refine sum_mem ?_
    intro I _
    refine mul_mem (prod_mem ?_) ?_
    · intro i _
      exact pow_mem (Subring.subset_closure (Set.mem_union_right _ (Set.mem_range_self i))) _
    · exact Subring.subset_closure (Set.mem_union_left _ ⟨a I, Algebra.mem_top, rfl⟩)
  have hpd : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.HasPDegree (ringExpChar A.K) A.K (Fintype.card (Fin ((m.p i').N + 1))) := by
    rw [Fintype.card_fin]; exact ⟨hp, _, hpb⟩
  have hε : ∀ j, ε j = true → x j ≠ 0 := by
    intro j hj
    induction j using Fin.lastCases with
    | last => simpa [x] using hlam0
    | cast j => simp [ε] at hj
  obtain ⟨q, hq⟩ := ScaledBallIsCarried.exists_isTranslationBall x ε hsep hpd hε
  have lin : ∀ f (l : Fin ((m.p i').N + 1)), coeff (Finsupp.single l 1) (q0 f) =
      ∑ i, coeff (Finsupp.single i 1) (compExpansion (m.p i').τ A.c.tor.τ f) * coeff (Finsupp.single l 1) (z i) :=
    fun f l => by rw [hq0]; exact (hSA.subst_lin _ l hz0).2
  have dInl : ∀ f j, coeff (Finsupp.single (Sum.inl j) 1) (compExpansion (m.p i').τ A.c.tor.τ f) =
      coeff (Finsupp.single j 1) ((m.p i').τ f) := by
    intro f j
    have e : Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.single (Sum.inl j : Fin (m.p i').N ⊕ Fin A.c.tor.N) 1) =
        (Finsupp.single j 1, 0) := by
      refine Prod.ext (Finsupp.ext fun y => ?_) (Finsupp.ext fun y => ?_) <;>
        simp [Finsupp.single_apply]
    show coeff (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.single (Sum.inl j) 1)).1 ((m.p i').τ
      (coeff (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.single (Sum.inl j) 1)).2 (A.c.tor.τ f))) = _
    rw [e, coeff_zero_eq_constantCoeff_apply, A.c.tor.id0]
  have dInr : ∀ f l, coeff (Finsupp.single (Sum.inr l) 1) (compExpansion (m.p i').τ A.c.tor.τ f) =
      coeff (Finsupp.single l 1) (A.c.tor.τ f) := by
    intro f l
    have e : Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.single (Sum.inr l : Fin (m.p i').N ⊕ Fin A.c.tor.N) 1) =
        (0, Finsupp.single l 1) := by
      refine Prod.ext (Finsupp.ext fun y => ?_) (Finsupp.ext fun y => ?_) <;>
        simp [Finsupp.single_apply]
    show coeff (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.single (Sum.inr l) 1)).1 ((m.p i').τ
      (coeff (Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.single (Sum.inr l) 1)).2 (A.c.tor.τ f))) = _
    rw [e, coeff_zero_eq_constantCoeff_apply, (m.p i').id0]
  have q0Cast : ∀ f j, coeff (Finsupp.single (Fin.castSucc j) 1) (q0 f) = coeff (Finsupp.single j 1) ((m.p i').τ f) := by
    intro f j
    rw [lin, Fintype.sum_sum_type]
    simp only [z, Sum.elim_inl, Sum.elim_inr, dInl, dInr, coeff_X, Finsupp.single_left_inj one_ne_zero,
      Fin.castSucc_inj]
    have h2 : ∀ l, coeff (Finsupp.single (Fin.castSucc j) 1)
        (if l = i0 then (X (Fin.last (m.p i').N) : MvPowerSeries (Fin ((m.p i').N + 1)) A.K) else 0) = 0 := by
      intro l; split_ifs
      · rw [coeff_X, if_neg]; intro h; exact Fin.castSucc_ne_last j ((Finsupp.single_left_inj one_ne_zero).1 h)
      · exact map_zero _
    simp only [h2, mul_zero, Finset.sum_const_zero, add_zero, mul_ite, mul_one, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
  have q0Last : ∀ f, coeff (Finsupp.single (Fin.last _) 1) (q0 f) = coeff (Finsupp.single i0 1) (A.c.tor.τ f) := by
    intro f
    rw [lin, Fintype.sum_sum_type]
    simp only [z, Sum.elim_inl, Sum.elim_inr, dInl, dInr, coeff_X, Finsupp.single_left_inj one_ne_zero]
    have h1 : ∀ y : Fin (m.p i').N, (Fin.last (m.p i').N = Fin.castSucc y) ↔ False :=
      fun y => iff_false_intro (Fin.castSucc_ne_last y).symm
    simp only [h1, if_false, mul_zero, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_eq_single i0 (fun b _ hb => by rw [if_neg hb, map_zero, mul_zero]) (by simp), if_pos rfl,
      coeff_X, if_pos rfl, mul_one]
  have pLam : (m.p i').τ lam = C lam := by have h := (m.p i').apply_radius; rwa [hnp.T_eq] at h
  let Mx : Matrix (Fin ((m.p i').N + 1)) (Fin ((m.p i').N + 1)) A.K := Matrix.of fun j l =>
    (if ε j then (x j)⁻¹ else 1) * coeff (Finsupp.single ((Equiv.refl _) l) 1) (q0 (x j))
  have hUT : Mx.BlockTriangular id := by
    intro i j hji
    induction i using Fin.lastCases with
    | last =>
      obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.2 (Fin.ne_last_of_lt hji)
      simp only [Mx, Matrix.of_apply, Equiv.refl_apply, q0Cast, x, Fin.snoc_last, pLam, coeff_C,
        Finsupp.single_eq_zero, one_ne_zero, if_false, mul_zero]
    | cast a =>
      have hj : j ≠ Fin.last _ := fun h => by
        rw [h] at hji; exact absurd hji (not_lt.2 (Fin.le_last _))
      obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.2 hj
      have hji' : j' ≠ a := fun h => by rw [h] at hji; exact lt_irrefl _ hji
      simp only [Mx, Matrix.of_apply, Equiv.refl_apply, q0Cast, x, ε, Fin.snoc_castSucc, hτv, map_add, coeff_C,
        coeff_C_mul, coeff_X, Finsupp.single_eq_zero, one_ne_zero, if_false,
        Finsupp.single_left_inj one_ne_zero, hji', zero_add, mul_zero]
  have hdiag : ∀ i, Mx i i ≠ 0 := by
    intro i
    induction i using Fin.lastCases with
    | last =>
      simp only [Mx, Matrix.of_apply, Equiv.refl_apply, q0Last, x, ε, Fin.snoc_last, hi0, if_true, coeff_C_mul,
        map_add, coeff_X, coeff_one, Finsupp.single_eq_zero, one_ne_zero, if_false,
        zero_add, mul_one]
      rw [inv_mul_cancel₀ hlam0]; exact one_ne_zero
    | cast a =>
      simp only [Mx, Matrix.of_apply, Equiv.refl_apply, q0Cast, x, ε, Fin.snoc_castSucc, hτv, map_add, coeff_C,
        coeff_C_mul, coeff_X, Finsupp.single_eq_zero, one_ne_zero, if_false, if_true,
        zero_add, mul_one, one_mul, Bool.false_eq_true]
      exact hlam0
  have hdet : Mx.det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular hUT]; exact Finset.prod_ne_zero_iff.2 fun i _ => hdiag i
  obtain ⟨r, hr, hfr⟩ := TorusCoordinateAdmissibility.exists_isInvariantUnderPolydisc_of_constantCoeffSection k hGaussBoundRules hPowerSeriesHomExtensionLaws η q x ε hR hq q0 hq0m 1 one_pos hfix0 (Equiv.refl _) hdet
  exact ⟨_, q, x, ε, r, hr, hq, hfr⟩
end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.TorusCoordinateAdmissibility

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.TorusCoordinateAdmissibility
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

theorem exists_torus_expansion_eq_mul_one_add_X {k K : Type u} [Field k] [Field K] [Algebra k K] {j : ℕ} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K}
    (c : PresentationChain F V) {lam : K} (i : Fin j) (h : lam ∈ F.G.pc (Pi.single i 1)) :
    ∃ i' : Fin c.tor.N, c.tor.τ lam = C lam * (1 + X i') := by
  classical
  obtain ⟨-, -, hN, hw⟩ := c.isTor
  refine ⟨Fin.cast hN.symm i, ?_⟩
  have e := hw _ lam h
  have h1 : ∀ i' : Fin c.tor.N, (-(Pi.single i (1 : ℤ) : Fin j → ℤ) (Fin.cast hN i')).toNat = 0 := by
    intro i'; by_cases hh : Fin.cast hN i' = i <;> simp [hh]
  have h2 : ∀ i' : Fin c.tor.N, (1 + X i' : MvPowerSeries (Fin c.tor.N) K) ^
      ((Pi.single i (1 : ℤ) : Fin j → ℤ) (Fin.cast hN i')).toNat =
      if i' = Fin.cast hN.symm i then 1 + X i' else 1 := by
    intro i'
    by_cases hh : Fin.cast hN i' = i
    · have : i' = Fin.cast hN.symm i := by rw [← hh]; simp
      rw [if_pos this, hh]; simp
    · have : i' ≠ Fin.cast hN.symm i := fun h' => hh (by rw [h']; simp)
      rw [if_neg this]; simp [hh]
  simp only [h1, pow_zero, Finset.prod_const_one, mul_one, h2, Finset.prod_ite_eq', Finset.mem_univ, if_true] at e
  exact e

theorem exists_mem_component_single_of_isCubeOneVariable {k : Type u} [Field k] {B C : LocalizedFrame k} {i : B.K →ₐ[k] C.K} {lam : C.K} {N : ℕ}
    (h : IsCubeOneVariable B C i lam N) : ∃ b : Fin C.j, lam ∈ C.F.G.pc (Pi.single b 1) := by
  classical
  obtain ⟨σ, hσ⟩ := h.wt
  refine ⟨σ.symm (Sum.inr ()), ?_⟩
  have := hσ 0 (fun _ => 1) 1 B.F.G.one
  have e : (fun b => Sum.elim (0 : Fin B.j → ℤ) (fun _ : Unit => (1 : ℤ)) (σ b)) = Pi.single (σ.symm (Sum.inr ())) 1 := by
    funext b
    rcases hb : σ b with a | u
    · have : b ≠ σ.symm (Sum.inr ()) := fun h' => by rw [h', Equiv.apply_symm_apply] at hb; cases hb
      simp [this]
    · have : b = σ.symm (Sum.inr ()) := by rw [← hb]; simp
      simp [this]
  rw [e] at this
  simpa using this

theorem admissibleWithTorusCoordinate_of_mem_component {k : Type u} [Field k] {A : LocalizedFrame k} {lam : A.K} (hA : Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.IsAdmissible k A lam)
    (hw : ∃ b : Fin A.j, lam ∈ A.F.G.pc (Pi.single b 1)) : AdmissibleWithTorusCoordinate k A lam := by
  obtain ⟨b, hb⟩ := hw
  exact ⟨hA, exists_torus_expansion_eq_mul_one_add_X A.c b hb⟩

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.TorusCoordinateAdmissibility

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.TorusCoordinateAdmissibility
universe u

theorem frameAdmissibleOfTorusCoordinate (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hGaussBoundRules : Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussBoundRules k) (hSA : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesMapProperties k)
    (hPowerSeriesHomExtensionLaws : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesHomExtensionLaws k) (hGaussPointExistsUnique : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.GaussPointExistsUnique k) (hI : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IdealSheafProperties k)
    (hN2 : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizedBlowupUniversalProperties k) : FrameAdmissibleOfTorusCoordinate k :=
  fun A lam hA w hw η hG => ⟨LinearPartExpansion.gaussPointSupportEqTop k A lam hA.1 w hw η hG, gaussPointsStabilizeBallOfTorusCoordinate k hGaussBoundRules hSA hPowerSeriesHomExtensionLaws hGaussPointExistsUnique hI hN2 A lam hA w hw η hG⟩

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.TorusCoordinateAdmissibility
