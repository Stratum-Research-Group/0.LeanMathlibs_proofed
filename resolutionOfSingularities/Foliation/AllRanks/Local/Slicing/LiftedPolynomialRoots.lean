import Foliation.AllRanks.Local.Slicing.UnitLaurentMonomials
import Foliation.AllRanks.Local.Slicing.TruncatedFlowLiftIndependence
import Foliation.AllRanks.Local.Slicing.SliceEquation
import Foliation.AllRanks.Local.Slicing.LiftedChart

set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 400000

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing MvPowerSeries Statement.RationalCharts Slicing

section

theorem le_sup_toNat_natCast {r : ℕ} (γ : Fin r → ℤ) (j : Fin r) : γ j ≤ ((Finset.univ.sup fun j => (γ j).toNat : ℕ) : ℤ) :=
  (Int.self_le_toNat _).trans (by exact_mod_cast Finset.le_sup (f := fun j => (γ j).toNat) (Finset.mem_univ j))

theorem coe_subalgebra_eval_eq_eval_map {k K : Type*} [Field k] [Field K] [Algebra k K] (S : Subalgebra k K) (f : Polynomial S) (x : S) :
    ((f.eval x : S) : K) = (f.map S.val.toRingHom).eval (x : K) := by
  rw [Polynomial.eval_map]; exact (Polynomial.eval₂_hom S.val.toRingHom x).symm

end

variable (k Ω : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem liftedPolynomialRoots : LiftedPolynomialRoots k Ω := by
  intro n ρ E _ _ D P Q hQ p hap fl gl hl xf xg hx
  classical
  have hl0 := hl
  have hQ0 := hQ
  obtain ⟨hP, hGG, hSl, hcmp, hVh, huth, hepsh, hHO, hMP, hVal, hConv, hRat, hGGH, h1a, h1b, h1c, hgO', hgn, hPsi,
    hψinj, hepsψ, hbe, hbeV, hcmpH, hincl, hβc, hβΦ, hβu, hepsbc, hepsbi, hepsbX, hepsbm, hepsbβ, hsmall⟩ := hQ0
  haveI : IsAlgClosed Q.sliceAmbient := hVal.isAlgClosed
  obtain ⟨hyK, heK, hind0, hirr, haroot, hInRx, hlc, hdiff⟩ := (hRat.2.2.1 p).2.2.resolve_left hap

  let imH : Q.sliceChart.R →+* SliceCompletionWithVariable Q.sliceChart := Q.completionInclusion.comp Q.sliceCompletionMap
  have himH : Function.Injective imH :=
    (injective_of_renameSome Q.completionInclusion hincl.1 hincl.2.1 hincl.2.2).comp (completion_injective_of_isHenselizationAtOrigin hRat.1.isHenselizationAtOrigin hcmpH)
  let xv : Fin Q.sliceChart.r → Option (ChartVars Q.sliceChart) := fun j => some (.inl j)
  have hxpX : ∀ j, imH (Q.sliceChart.monomialParam j) = X (xv j) := fun j => sliceBoundaryInCompletion_eq_X Q hcmpH hincl j
  have hXne : ∀ j, (X (xv j) : SliceCompletionWithVariable Q.sliceChart) ≠ 0 := fun j => by rw [← hxpX]; exact sliceBoundaryInCompletion_ne_zero Q hcmpH hincl j
  have hxpne : ∀ j, ((Q.sliceChart.monomialParam j : Q.sliceChart.R) : Q.sliceAmbient) ≠ 0 := fun j h => hXne j (by
    rw [← hxpX, show Q.sliceChart.monomialParam j = 0 from Subtype.ext h, map_zero])
  have hPPe : Q.boundaryProduct = ∏ j, (X (xv j) : SliceCompletionWithVariable Q.sliceChart) := Finset.prod_congr rfl fun j _ => hxpX j
  have hr : 0 < Q.sliceChart.r := by
    by_contra h0
    have h0' : Q.sliceChart.r = 0 := by omega
    haveI : IsEmpty (Fin Q.sliceChart.r) := by rw [h0']; exact Fin.isEmpty'
    have hm : sliceScaleMonomial Q.sliceChart Q.scaleExponent = 1 := by unfold sliceScaleMonomial; simp
    have he0 : 0 < Q.sliceValue := hMP.2.2.2.2.2.2.2.2.1
    rw [hm, map_one] at hbeV
    simp [Curves.Local.Derivations.addValReal] at hbeV
    linarith

  choose fb gb hfbA hgbA hgb0 hgbU he hfO hgO hjf hjg using hl
  have hfR : ∀ l, fl l ∈ P.chart.R := fun l => (mem_chartRing_inf_field_iff.mp (hfO l)).1
  have hgR : ∀ l, gl l ∈ P.chart.R := fun l => (mem_chartRing_inf_field_iff.mp (hgO l)).1
  let fbR : Fin (Q.sliceChart.numCenterParams p) → Q.sliceChart.R := fun l => Q.ψ ⟨Q.sliceMap ⟨fl l, hfR l⟩, Q.sliceMap.mem_range_self _⟩
  let gbR : Fin (Q.sliceChart.numCenterParams p) → Q.sliceChart.R := fun l => Q.ψ ⟨Q.sliceMap ⟨gl l, hgR l⟩, Q.sliceMap.mem_range_self _⟩
  have hfbR : ∀ l, ((fbR l : Q.sliceChart.R) : Q.sliceAmbient) = fb l := fun l => by
    rw [psi_apply_of_mem_chartRing_inf_field Q hPsi ⟨fl l, hfR l⟩ (hfO l), ← sliceMapExtendByZero_apply_of_mem Q (hfR l), hjf l]
  have hgbR : ∀ l, ((gbR l : Q.sliceChart.R) : Q.sliceAmbient) = gb l := fun l => by
    rw [psi_apply_of_mem_chartRing_inf_field Q hPsi ⟨gl l, hgR l⟩ (hgO l), ← sliceMapExtendByZero_apply_of_mem Q (hgR l), hjg l]

  set Pp := Q.sliceChart.centerPoly p with hPp
  let PE := Pp.map (algebraMap (Algebra.adjoin k (Set.range (Q.sliceChart.centerParam p))) Q.sliceAmbient)
  have hPEdeg : PE.natDegree = Pp.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (fun a b h => Subtype.ext h) _
  set Dg := Pp.natDegree with hDg
  let q : ℕ → MvPolynomial (Fin (Q.sliceChart.numCenterParams p)) k := fun i => hind0.aevalEquiv.symm (Pp.coeff i)
  have hq : ∀ i, algebraMap (Algebra.adjoin k (Set.range (Q.sliceChart.centerParam p))) Q.sliceAmbient (Pp.coeff i) =
      MvPolynomial.aeval (Q.sliceChart.centerParam p) (q i) := fun i => by
    rw [← hind0.algebraMap_aevalEquiv, AlgEquiv.apply_symm_apply]
  let d := (Finset.range (Dg + 1)).sup (fun i => (q i).totalDegree)
  have hd : ∀ i ≤ Dg, ∀ m ∈ (q i).support, ∀ l, m l ≤ d := fun i hi m hm l =>
    (le_totalDegree_of_mem_support hm l).trans (Finset.le_sup (f := fun i => (q i).totalDegree)
      (Finset.mem_range.mpr (by omega)))
  let CHc : ℕ → Q.sliceChart.R := fun i => MvPolynomial.aeval (Sum.elim fbR gbR) (bihomogenize (q i) d)
  let GdH : Q.sliceAmbient := ∏ l, gb l ^ d
  have hCHc : ∀ i ≤ Dg, ((CHc i : Q.sliceChart.R) : Q.sliceAmbient) = GdH * PE.coeff i := by
    intro i hi
    have h1 : ((CHc i : Q.sliceChart.R) : Q.sliceAmbient) = MvPolynomial.aeval (Q.sliceChart.R.val ∘ Sum.elim fbR gbR) (bihomogenize (q i) d) :=
      MvPolynomial.comp_aeval_apply _ Q.sliceChart.R.val _
    have h2 : Q.sliceChart.R.val ∘ Sum.elim fbR gbR = Sum.elim fb gb := by
      funext v; rcases v with l | l
      · exact hfbR l
      · exact hgbR l
    rw [h1, h2, aeval_bihomogenize_eq_prod_pow_mul_aeval_div fb gb hgb0 (q i) d (hd i hi), Polynomial.coeff_map, hq i,
      show (fun l => fb l / gb l) = Q.sliceChart.centerParam p from funext fun l => (he l).symm]

  let PPHE : Q.sliceAmbient := ∏ j, ((Q.sliceChart.monomialParam j : Q.sliceChart.R) : Q.sliceAmbient)
  have hPPHcoe : ∀ m : ℕ, (((∏ j, Q.sliceChart.monomialParam j) ^ m : Q.sliceChart.R) : Q.sliceAmbient) = PPHE ^ m := fun m => by
    simp [PPHE]
  have hULgd : IsUnitMulLaurentMonomial Q.sliceChart.R Q.sliceChart.monomialParam GdH := isUnitMulLaurentMonomial_finset_prod hxpne _ _ fun l _ => isUnitMulLaurentMonomial_pow' hxpne (by
    obtain ⟨w, hw, b, hb⟩ := hgbU l; rw [hb]; exact isUnitMulLaurentMonomial_unit_mul_monomial w hw b) d
  have hULpp : ∀ m : ℕ, IsUnitMulLaurentMonomial Q.sliceChart.R Q.sliceChart.monomialParam (PPHE ^ m) := fun m => by
    have := isUnitMulLaurentMonomial_unit_mul_monomial (S := Q.sliceChart.R) (xp := Q.sliceChart.monomialParam) 1 isUnit_one (fun _ => m)
    simpa [PPHE, Finset.prod_pow] using this
  have hULlc : IsUnitMulLaurentMonomial Q.sliceChart.R Q.sliceChart.monomialParam PE.leadingCoeff := by
    obtain ⟨w, hw, b, hb⟩ := hlc; rw [hb]; exact isUnitMulLaurentMonomial_unit_mul_laurentMonomial w hw b
  have hPE0 : PE ≠ 0 := (Polynomial.map_ne_zero_iff (fun a b h => Subtype.ext h)).mpr hirr.ne_zero

  have hRD : ∀ a' ∈ PE.roots, ∃ (s : ℕ) (α : Q.sliceChart.R), (α : Q.sliceAmbient) = PPHE ^ s * a' ∧
      (scaledPolynomial CHc Dg ((∏ j, Q.sliceChart.monomialParam j) ^ s)).eval α = 0 ∧
      IsUnitMulLaurentMonomial Q.sliceChart.R Q.sliceChart.monomialParam (((scaledPolynomial CHc Dg ((∏ j, Q.sliceChart.monomialParam j) ^ s)).derivative.eval α : Q.sliceChart.R) : Q.sliceAmbient) := by
    intro a' ha'
    obtain ⟨s, hs⟩ := hInRx a' ha'
    have hmap : (scaledPolynomial CHc Dg ((∏ j, Q.sliceChart.monomialParam j) ^ s)).map Q.sliceChart.R.val.toRingHom =
        scaledPolynomial (fun i => ((CHc i : Q.sliceChart.R) : Q.sliceAmbient)) Dg (PPHE ^ s) := by
      rw [scaledPolynomial_map]; congr 1; exact hPPHcoe s
    have hsum : ∀ (g : ℕ → Q.sliceAmbient), ∑ i ∈ Finset.range (Dg + 1), ((CHc i : Q.sliceChart.R) : Q.sliceAmbient) * g i =
        GdH * ∑ i ∈ Finset.range (Dg + 1), PE.coeff i * g i := fun g => by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hCHc i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]; ring
    have hroot : PE.IsRoot a' := (Polynomial.mem_roots hPE0).mp ha'
    refine ⟨s, ⟨_, hs⟩, rfl, ?_, ?_⟩
    · apply Subtype.ext
      rw [coe_subalgebra_eval_eq_eval_map, hmap]
      show (scaledPolynomial (fun i => ((CHc i : Q.sliceChart.R) : Q.sliceAmbient)) Dg (PPHE ^ s)).eval (PPHE ^ s * a') = 0
      rw [scaledPolynomial_eval_mul]
      have := hsum (fun i => a' ^ i)
      rw [this, ← eval_eq_sum_range_of_natDegree_le (hPEdeg.le) a', hroot.eq_zero, MulZeroClass.mul_zero, MulZeroClass.mul_zero]
    · have hd' : ((((scaledPolynomial CHc Dg ((∏ j, Q.sliceChart.monomialParam j) ^ s)).derivative.eval ⟨_, hs⟩ : Q.sliceChart.R) : Q.sliceAmbient)) =
          (PPHE ^ s) ^ (Dg - 1) * GdH * (PE.leadingCoeff * ((PE.roots.erase a').map (fun b => a' - b)).prod) := by
        rw [coe_subalgebra_eval_eq_eval_map, ← Polynomial.derivative_map, hmap]
        show (Polynomial.derivative (scaledPolynomial (fun i => ((CHc i : Q.sliceChart.R) : Q.sliceAmbient)) Dg (PPHE ^ s))).eval (PPHE ^ s * a') = _
        rw [scaledPolynomial_derivative_eval_mul]
        have := hsum (fun i => (i : Q.sliceAmbient) * a' ^ (i - 1))
        simp only [← _root_.mul_assoc] at this
        rw [this, ← derivative_eval_eq_sum_range_of_natDegree_le (hPEdeg.le) a', derivative_eval_root_eq_leadingCoeff_mul_prod PE ha', _root_.mul_assoc]
      rw [hd']
      have hnd : PE.roots.Nodup := by
        have hdeg : Pp.natDegree ≠ 0 := by
          intro h0
          have h1 : Multiset.card PE.roots ≤ PE.natDegree := Polynomial.card_roots' PE
          have h2 : PE.natDegree = 0 := by rw [hPEdeg, hDg, h0]
          rw [h2, Nat.le_zero, Multiset.card_eq_zero] at h1
          rw [h1] at ha'
          exact Multiset.notMem_zero a' ha'
        exact roots_nodup_of_irreducible_over_adjoin_algebraicIndependent (Q.sliceChart.centerParam p) hind0 Pp hirr hdeg
      refine isUnitMulLaurentMonomial_mul' hxpne (isUnitMulLaurentMonomial_mul' hxpne ?_ hULgd) (isUnitMulLaurentMonomial_mul' hxpne hULlc ?_)
      · rw [← pow_mul]; exact hULpp _
      · refine isUnitMulLaurentMonomial_multiset_prod hxpne _ fun z hz => ?_
        obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp hz
        have hba : b ≠ a' := fun h => by
          rw [h] at hb
          exact ((hnd.mem_erase_iff).1 hb).1 rfl
        obtain ⟨w, hw, μ, hμ⟩ := (hdiff a' ha' b (Multiset.mem_of_mem_erase hb) (Ne.symm hba)).1
        rw [hμ]; exact isUnitMulLaurentMonomial_unit_mul_laurentMonomial w hw μ

  have hKr : ∃ Kr : ℕ, ∀ a' ∈ PE.roots.toFinset, ∃ (s : ℕ) (α : Q.sliceChart.R), (α : Q.sliceAmbient) = PPHE ^ s * a' ∧
      (scaledPolynomial CHc Dg ((∏ j, Q.sliceChart.monomialParam j) ^ s)).eval α = 0 ∧
      ∃ (W : Q.sliceChart.R) (γ : Fin Q.sliceChart.r → ℤ) (c : ℕ), IsUnit W ∧
        (((scaledPolynomial CHc Dg ((∏ j, Q.sliceChart.monomialParam j) ^ s)).derivative.eval α : Q.sliceChart.R) : Q.sliceAmbient) =
          (W : Q.sliceAmbient) * ∏ j, ((Q.sliceChart.monomialParam j : Q.sliceChart.R) : Q.sliceAmbient) ^ γ j ∧
        (∀ j, γ j ≤ c) ∧ 2 * c + s ≤ Kr := by
    refine exists_uniform_bound_of_monotone _ _ ?_ ?_
    · rintro a m m' hmm ⟨s, α, h1, h2, W, γ, c, hW, h3, hγ, hK⟩
      exact ⟨s, α, h1, h2, W, γ, c, hW, h3, hγ, hK.trans hmm⟩
    · intro a' ha'
      obtain ⟨s, α, h1, h2, W, hW, γ, h3⟩ := hRD a' (Multiset.mem_toFinset.mp ha')
      exact ⟨_, s, α, h1, h2, W, γ, _, hW, h3, le_sup_toNat_natCast γ, le_rfl⟩
  obtain ⟨Kr, hKr⟩ := hKr
  have hKd : ∃ Kd : ℕ, ∀ pr ∈ PE.roots.toFinset ×ˢ PE.roots.toFinset, pr.1 ≠ pr.2 →
      ∃ (w : Q.sliceChart.R) (μ : Fin Q.sliceChart.r → ℤ), IsUnit w ∧
        pr.1 - pr.2 = (w : Q.sliceAmbient) * ∏ j, ((Q.sliceChart.monomialParam j : Q.sliceChart.R) : Q.sliceAmbient) ^ μ j ∧ ∀ j, μ j ≤ Kd := by
    refine exists_uniform_bound_of_monotone _ _ ?_ ?_
    · rintro pr m m' hmm h hne
      obtain ⟨w, μ, hw, h1, h2⟩ := h hne
      exact ⟨w, μ, hw, h1, fun j => (h2 j).trans (by exact_mod_cast hmm)⟩
    · rintro pr hpr
      rw [Finset.mem_product, Multiset.mem_toFinset, Multiset.mem_toFinset] at hpr
      by_cases hne : pr.1 = pr.2
      · exact ⟨0, fun h => absurd hne h⟩
      · obtain ⟨w, hw, μ, hμ⟩ := (hdiff pr.1 hpr.1 pr.2 hpr.2 hne).1
        exact ⟨_, fun _ => ⟨w, μ, hw, hμ, le_sup_toNat_natCast μ⟩⟩
  obtain ⟨Kd, hKd⟩ := hKd
  have hlcD : ∃ (Wl : Q.sliceChart.R) (γl : Fin Q.sliceChart.r → ℤ), IsUnit Wl ∧
      ((CHc Dg : Q.sliceChart.R) : Q.sliceAmbient) = (Wl : Q.sliceAmbient) * ∏ j, ((Q.sliceChart.monomialParam j : Q.sliceChart.R) : Q.sliceAmbient) ^ γl j := by
    rw [hCHc Dg le_rfl]
    have : PE.coeff Dg = PE.leadingCoeff := by rw [Polynomial.leadingCoeff, hPEdeg]
    rw [this]
    obtain ⟨w, hw, b, hb⟩ := isUnitMulLaurentMonomial_mul' hxpne hULgd hULlc
    exact ⟨w, b, hw, hb⟩
  obtain ⟨Wl, γl, hWl, hlcD⟩ := hlcD
  set Cl := Finset.univ.sup fun j => (γl j).toNat with hCl
  have hgbD : ∃ Cg : ℕ, ∀ l ∈ (Finset.univ : Finset (Fin (Q.sliceChart.numCenterParams p))), ∃ (w : Q.sliceChart.R) (γ : Fin Q.sliceChart.r → ℤ),
      IsUnit w ∧ ((gbR l : Q.sliceChart.R) : Q.sliceAmbient) = (w : Q.sliceAmbient) * ∏ j, ((Q.sliceChart.monomialParam j : Q.sliceChart.R) : Q.sliceAmbient) ^ γ j ∧
        ∀ j, γ j ≤ Cg := by
    refine exists_uniform_bound_of_monotone _ _ ?_ ?_
    · rintro l m m' hmm ⟨w, γ, hw, h1, h2⟩
      exact ⟨w, γ, hw, h1, fun j => (h2 j).trans (by exact_mod_cast hmm)⟩
    · intro l _
      obtain ⟨w, hw, b, hb⟩ := hgbU l
      exact ⟨_, w, fun j => (b j : ℤ), hw, by rw [hgbR, hb]; simp [RationalChart.monomial, zpow_natCast],
        le_sup_toNat_natCast _⟩
  obtain ⟨Cg, hCg⟩ := hgbD
  refine ⟨Kr + Kd + Cl + Cg + 1, fun N hN => ?_⟩
  obtain ⟨hind, φ, hφ, hirrφ, θF, hImg, hFm, hGm, hθl⟩ := truncatedFlow_lifts_algebraicIndependent_and_irreducible Q hQ p hap fl gl hl0 N
  obtain ⟨hF', hG', hG0, hGF, -⟩ := truncatedFlow_lifts_mem_and_algebraicIndependent Q hQ p hap fl gl hl0 N
  refine ⟨hind, φ, hφ, hirrφ, θF, hImg, ?_⟩
  have hcomm : ∀ c : k, imH (algebraMap k Q.sliceChart.R c) = algebraMap k (SliceCompletionWithVariable Q.sliceChart) c := fun c => by
    show Q.completionInclusion (Q.sliceCompletionMap _) = _
    rw [completionMap_algebraMap hcmpH, completionInclusion_algebraMap Q hincl]
  let imA : Q.sliceChart.R →ₐ[k] SliceCompletionWithVariable Q.sliceChart := { imH with commutes' := hcomm }
  let ΦFb : Fin (Q.sliceChart.numCenterParams p) → SliceCompletionWithVariable Q.sliceChart := fun l => Q.βb (Q.completionMap ⟨_, hFm l⟩)
  let ΦGb : Fin (Q.sliceChart.numCenterParams p) → SliceCompletionWithVariable Q.sliceChart := fun l => Q.βb (Q.completionMap ⟨_, hGm l⟩)
  let FF : Fin (Q.sliceChart.numCenterParams p) → Q.ExtendedFractionField := fun l => algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (ΦFb l)
  let GG : Fin (Q.sliceChart.numCenterParams p) → Q.ExtendedFractionField := fun l => algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (ΦGb l)
  have hGG0 : ∀ l, GG l ≠ 0 := hGF
  have hθφ : ∀ c, θF (φ c) = MvPolynomial.aeval (fun l => FF l / GG l) (hind0.aevalEquiv.symm c) := by
    intro c
    have hA : ((θF.comp φ.toAlgHom).comp hind0.aevalEquiv.toAlgHom : MvPolynomial (Fin (Q.sliceChart.numCenterParams p)) k →ₐ[k] Q.ExtendedFractionField) =
        MvPolynomial.aeval (fun l => FF l / GG l) := by
      apply MvPolynomial.algHom_ext
      intro l
      have h1 : hind0.aevalEquiv (MvPolynomial.X l) =
          ⟨Q.sliceChart.centerParam p l, Algebra.subset_adjoin (Set.mem_range_self l)⟩ :=
        Subtype.ext ((hind0.algebraMap_aevalEquiv _).trans (MvPolynomial.aeval_X _ _))
      rw [MvPolynomial.aeval_X, AlgHom.comp_apply, AlgHom.comp_apply]
      show θF (φ (hind0.aevalEquiv (MvPolynomial.X l))) = _
      rw [h1, hφ l, hθl l]
    have e := AlgHom.congr_fun hA (hind0.aevalEquiv.symm c)
    rw [AlgHom.comp_apply, AlgHom.comp_apply] at e
    rw [← e]
    show θF (φ c) = θF (φ (hind0.aevalEquiv (hind0.aevalEquiv.symm c)))
    rw [AlgEquiv.apply_symm_apply]
  let PtF := (((Q.sliceChart.centerPoly p).map φ.toAlgHom.toRingHom).map θF.toRingHom)
  have hPtc : ∀ i, PtF.coeff i = θF (φ (Pp.coeff i)) := fun i => by
    simp only [PtF, Polynomial.coeff_map]; rfl
  have hPtdeg : PtF.natDegree ≤ Dg := Polynomial.natDegree_map_le.trans Polynomial.natDegree_map_le
  let Ct : ℕ → SliceCompletionWithVariable Q.sliceChart := fun i => MvPolynomial.aeval (Sum.elim ΦFb ΦGb) (bihomogenize (q i) d)
  let Gt : Q.ExtendedFractionField := ∏ l, GG l ^ d
  have hGt0 : Gt ≠ 0 := Finset.prod_ne_zero_iff.mpr fun l _ => pow_ne_zero _ (hGG0 l)
  have hCt : ∀ i ≤ Dg, algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Ct i) = Gt * PtF.coeff i := by
    intro i hi
    have e1 : algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Ct i) = MvPolynomial.aeval (Sum.elim FF GG) (bihomogenize (q i) d) := by
      rw [show algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Ct i) = IsScalarTower.toAlgHom k (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Ct i) from rfl,
        MvPolynomial.comp_aeval_apply]
      have : (fun v => IsScalarTower.toAlgHom k (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Sum.elim ΦFb ΦGb v)) = Sum.elim FF GG := by
        funext v; rcases v with l | l <;> rfl
      rw [this]
    rw [e1, aeval_bihomogenize_eq_prod_pow_mul_aeval_div FF GG hGG0 (q i) d (hd i hi), hPtc, hθφ]

  have hmE : imH (sliceScaleMonomial Q.sliceChart Q.scaleExponent) ∈ Ideal.span {∏ j, (X (xv j) : SliceCompletionWithVariable Q.sliceChart)} := by
    unfold sliceScaleMonomial
    rw [map_prod, Ideal.mem_span_singleton]
    refine ⟨∏ j, X (xv j) ^ (Q.scaleExponent j - 1), ?_⟩
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [map_pow, hxpX, ← pow_succ', Nat.sub_add_cancel (hbe j)]
  have hspan : Ideal.span {imH (sliceScaleMonomial Q.sliceChart Q.scaleExponent)} ^ (N + 1) ≤ Ideal.span {∏ j, (X (xv j) : SliceCompletionWithVariable Q.sliceChart)} ^ (N + 1) :=
    Ideal.pow_right_mono ((Ideal.span_singleton_le_iff_mem _).mpr hmE) _
  have hcF : ∀ l, ΦFb l - imH (fbR l) ∈ Ideal.span {∏ j, (X (xv j) : SliceCompletionWithVariable Q.sliceChart)} ^ (N + 1) := fun l =>
    hspan (hsmall N ⟨fl l, hfR l⟩ (hFm l))
  have hcG : ∀ l, ΦGb l - imH (gbR l) ∈ Ideal.span {∏ j, (X (xv j) : SliceCompletionWithVariable Q.sliceChart)} ^ (N + 1) := fun l =>
    hspan (hsmall N ⟨gl l, hgR l⟩ (hGm l))
  have hcong : ∀ i, Ct i - imH (CHc i) ∈ Ideal.span {∏ j, (X (xv j) : SliceCompletionWithVariable Q.sliceChart)} ^ (N + 1) := by
    intro i
    have e2 : imH (CHc i) = MvPolynomial.aeval (Sum.elim (fun l => imH (fbR l)) (fun l => imH (gbR l)))
        (bihomogenize (q i) d) := by
      rw [show imH (CHc i) = imA (CHc i) from rfl, MvPolynomial.comp_aeval_apply]
      have : (fun v => imA (Sum.elim fbR gbR v)) = Sum.elim (fun l => imH (fbR l)) (fun l => imH (gbR l)) := by
        funext v; rcases v with l | l <;> rfl
      rw [this]
    rw [e2]
    exact aeval_sub_aeval_mem_of_sub_mem _ _ _ (fun v => by rcases v with l | l; exact hcF l; exact hcG l) _

  have hNewt : ∀ a' ∈ PE.roots, ∀ aF : Q.ExtendedFractionField, Q.IsSliceFractionImage a' aF → ∃ at0 : Q.ExtendedFractionField, PtF.IsRoot at0 ∧ Q.IsInCompletionLocalized at0 ∧
      (∃ ε ∈ Ideal.span {∏ j, (X (xv j) : SliceCompletionWithVariable Q.sliceChart)} ^ (N + 1 - Kr), at0 - aF = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField ε) ∧
      ∀ at' : Q.ExtendedFractionField, PtF.IsRoot at' →
        (∃ ε ∈ Ideal.span {∏ j, (X (xv j) : SliceCompletionWithVariable Q.sliceChart)} ^ (N + 1 - (Kr + Kd + Cl + Cg + 1)),
          at' - aF = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField ε) → at' = at0 := by
    intro a' ha' aF hImgF
    obtain ⟨s, α, hα, hα0, W, γ, c, hW, hαd, hγ, hK⟩ := hKr a' (Multiset.mem_toFinset.mpr ha')
    let π : SliceCompletionWithVariable Q.sliceChart := (∏ j, X (xv j)) ^ s
    have hπ : imH ((∏ j, Q.sliceChart.monomialParam j) ^ s) = π := by simp only [π, map_pow, map_prod, hxpX]
    let f0 := scaledPolynomial (fun i => imH (CHc i)) Dg π
    let ft := scaledPolynomial Ct Dg π
    have hf0map : f0 = (scaledPolynomial CHc Dg ((∏ j, Q.sliceChart.monomialParam j) ^ s)).map imH := by rw [scaledPolynomial_map, hπ]
    have hf0e : f0.eval (imH α) = 0 := by
      rw [hf0map, Polynomial.eval_map, Polynomial.eval₂_hom, hα0, map_zero]
    have hf0d : f0.derivative.eval (imH α) = imH ((scaledPolynomial CHc Dg ((∏ j, Q.sliceChart.monomialParam j) ^ s)).derivative.eval α) := by
      rw [hf0map, Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval₂_hom]
    have hh : algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (f0.derivative.eval (imH α)) =
        algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (imH W) * ∏ j, algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (X (xv j)) ^ γ j := by
      rw [hf0d]
      have := fractionImage_unit_mul_laurentMonomial himH Q.sliceChart.monomialParam hxpne (fractionImage_of_mem (im := imH) _) W γ hαd
      rw [this]
      simp only [hxpX]
    have hcoef : ∀ i, ft.coeff i - f0.coeff i ∈ Ideal.span {∏ j, (X (xv j) : SliceCompletionWithVariable Q.sliceChart)} ^ (N + 1) := by
      intro i
      rw [scaledPolynomial_coeff, scaledPolynomial_coeff]
      split_ifs
      · rw [← sub_mul]; exact Ideal.mul_mem_right _ _ (hcong i)
      · rw [sub_zero]; exact Ideal.zero_mem _
    have hrel : ∀ (t : SliceCompletionWithVariable Q.sliceChart) (at' : Q.ExtendedFractionField), algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField t = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField π * at' →
        algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (ft.eval t) = Gt * algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField π ^ Dg * PtF.eval at' := by
      intro t at' ht
      have e1 : algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (ft.eval t) = (ft.map (algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField)).eval
          (algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField t) := by rw [Polynomial.eval_map, Polynomial.eval₂_hom]
      rw [e1, scaledPolynomial_map, ht, scaledPolynomial_eval_mul, eval_eq_sum_range_of_natDegree_le hPtdeg at', Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hCt i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]; ring
    have hb : algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (imH α) = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField π * aF := by
      have h1 := fractionImage_mul himH (fractionImage_of_mem (im := imH) ((∏ j, Q.sliceChart.monomialParam j) ^ s)) hImgF
      have h2 : (((∏ j, Q.sliceChart.monomialParam j) ^ s : Q.sliceChart.R) : Q.sliceAmbient) * a' = (α : Q.sliceAmbient) := by rw [hα, hPPHcoe]
      rw [h2] at h1
      have := fractionImage_unique himH (fractionImage_of_mem (im := imH) α) h1
      rw [this, hπ]
    obtain ⟨at0, hroot, ⟨t, ht⟩, ⟨ε, hε, hεe⟩, huniq⟩ := exists_unique_root_fraction_near_root xv hXne hr ft f0 (imH α) (imH W)
      (hW.map imH) γ c s N (Kr + Kd + Cl + Cg + 1) hγ hf0e hh hcoef PtF Gt hGt0 Dg hrel aF hb (by omega) hN
    refine ⟨at0, hroot, ⟨s, t, ?_⟩, ⟨ε, Ideal.pow_le_pow_right (by omega) hε, hεe⟩, huniq⟩
    rw [hPPe, ← map_pow]; exact ht.symm
  have hSmall : ∀ m (x : SliceCompletionWithVariable Q.sliceChart), Q.IsBoundarySmall m x ↔ x ∈ Ideal.span {∏ j, (X (xv j) : SliceCompletionWithVariable Q.sliceChart)} ^ m := by
    intro m x; rw [SliceLiftChoices.IsBoundarySmall, hPPe]
  refine ⟨fun a' ha' aF hImgF => ?_, ?_⟩
  · obtain ⟨at0, hroot, hInRbx, ⟨ε, hε, hεe⟩, huniq⟩ := hNewt a' ha' aF hImgF
    refine ⟨at0, ⟨hroot, hInRbx, ε, (hSmall _ _).mpr (Ideal.pow_le_pow_right (by omega) hε), hεe⟩, ?_⟩
    rintro at' ⟨hroot', -, ε', hε', he'⟩
    exact huniq at' hroot' ⟨ε', (hSmall _ _).mp hε', he'⟩

  have hy0 : ∀ j, algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (X (xv j)) ≠ 0 := fun j =>
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (hXne j)
  have hxbM : ∀ b : Fin Q.sliceChart.r → ℤ, Q.completionLaurentMonomial b = ∏ j, algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (X (xv j)) ^ b j := fun b =>
    Finset.prod_congr rfl fun j _ => by rw [sliceBoundaryInCompletion_eq_X Q hcmpH hincl]
  have hULR : ∀ x : Q.ExtendedFractionField, IsUnitMulMonomialPowerSeries xv x → Q.IsUnitLaurent x := by
    rintro x ⟨w, hw, b, hx⟩; exact ⟨w, hw, b, by rw [hxbM]; exact hx⟩
  have hULne : ∀ x : Q.ExtendedFractionField, IsUnitMulMonomialPowerSeries xv x → x ≠ 0 := by
    rintro x ⟨w, hw, b, rfl⟩
    refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (hy0 j))
    rw [map_ne_zero_iff _ (IsFractionRing.injective _ _)]; exact hw.ne_zero
  have hlcF : IsUnitMulMonomialPowerSeries xv (PtF.coeff Dg) := by
    have hCtD := hCt Dg le_rfl
    have h1 := fractionImage_unit_mul_laurentMonomial himH Q.sliceChart.monomialParam hxpne (fractionImage_of_mem (im := imH) (CHc Dg)) Wl γl hlcD
    simp only [hxpX] at h1
    obtain ⟨ρ, hρ, hρe⟩ := exists_add_eq_mul_one_add_of_unit_laurentMonomial hXne (imH Wl) (hWl.map imH) γl (c := Cl) (fun j => le_sup_toNat_natCast γl j) h1
      (M := N + 1) (by omega) (hcong Dg)
    have h2 : algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Ct Dg) = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (imH (CHc Dg)) *
        algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (1 + ρ) := by rw [← hρe, ← map_add, add_sub_cancel]
    have hULC : IsUnitMulMonomialPowerSeries xv (algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Ct Dg)) := by
      rw [h2]; exact isUnitMulMonomialPowerSeries_mul_isOneAddMem hr ⟨imH Wl, hWl.map imH, γl, h1⟩ (M := N + 1 - Cl) (by omega) ⟨ρ, hρ, rfl⟩
    have hULG : IsUnitMulMonomialPowerSeries xv Gt := isUnitMulMonomialPowerSeries_finset_prod hXne _ _ fun l _ => isUnitMulMonomialPowerSeries_pow hXne (by
        obtain ⟨w, γ, hw, hwe, hγ⟩ := hCg l (Finset.mem_univ l)
        have h1 := fractionImage_unit_mul_laurentMonomial himH Q.sliceChart.monomialParam hxpne (fractionImage_of_mem (im := imH) (gbR l)) w γ hwe
        simp only [hxpX] at h1
        obtain ⟨ρ, hρ, hρe⟩ := exists_add_eq_mul_one_add_of_unit_laurentMonomial hXne (imH w) (hw.map imH) γ (c := Cg) hγ h1 (M := N + 1) (by omega)
          (hcG l)
        have h2 : GG l = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (imH (gbR l)) * algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (1 + ρ) := by
          rw [← hρe, ← map_add, add_sub_cancel]
        rw [h2]; exact isUnitMulMonomialPowerSeries_mul_isOneAddMem hr ⟨imH w, hw.map imH, γ, h1⟩ (M := N + 1 - Cg) (by omega) ⟨ρ, hρ, rfl⟩) d
    have : PtF.coeff Dg = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Ct Dg) * Gt⁻¹ := by rw [hCtD]; field_simp
    rw [this]; exact isUnitMulMonomialPowerSeries_mul hXne hULC (isUnitMulMonomialPowerSeries_inv hXne hULG)
  have hlc0 : PtF.coeff Dg ≠ 0 := hULne _ hlcF
  have hPtdeg' : PtF.natDegree = Dg := le_antisymm hPtdeg (Polynomial.le_natDegree_of_ne_zero hlc0)
  have hPtlc : PtF.leadingCoeff = PtF.coeff Dg := by rw [Polynomial.leadingCoeff, hPtdeg']
  refine ⟨by rw [hPtlc]; exact hULR _ hlcF, ?_⟩
  intro a' ha' a'' ha'' hne aF aF' hI' hI'' at' at'' hr' _ hc' hr'' _ hc''
  obtain ⟨at1, -, -, ⟨ε1, hε1, he1⟩, hu1⟩ := hNewt a' ha' aF hI'
  obtain ⟨at2, -, -, ⟨ε2, hε2, he2⟩, hu2⟩ := hNewt a'' ha'' aF' hI''
  have e1 : at' = at1 := by
    obtain ⟨s1, hs1, hs1e⟩ := hc'; exact hu1 at' hr' ⟨s1, (hSmall _ _).mp hs1, hs1e⟩
  have e2 : at'' = at2 := by
    obtain ⟨s2, hs2, hs2e⟩ := hc''; exact hu2 at'' hr'' ⟨s2, (hSmall _ _).mp hs2, hs2e⟩
  rw [e1, e2]
  obtain ⟨w, μ, hw, hμ, hμb⟩ := hKd (a', a'')
    (Finset.mem_product.mpr ⟨Multiset.mem_toFinset.mpr ha', Multiset.mem_toFinset.mpr ha''⟩) hne
  have hdF : aF - aF' = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (imH w) * ∏ j, algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (X (xv j)) ^ μ j := by
    have := fractionImage_unit_mul_laurentMonomial himH Q.sliceChart.monomialParam hxpne (fractionImage_sub himH hI' hI'') w μ hμ
    simpa only [hxpX] using this
  have hdF0 : aF - aF' ≠ 0 := hULne _ ⟨imH w, hw.map imH, μ, hdF⟩
  have hdiffat : at1 - at2 = (aF - aF') + algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (ε1 - ε2) := by
    rw [map_sub, ← he1, ← he2]; ring
  have hε12 : ε1 - ε2 ∈ Ideal.span {∏ j, (X (xv j) : SliceCompletionWithVariable Q.sliceChart)} ^ (N + 1 - Kr) := Ideal.sub_mem _ hε1 hε2
  obtain ⟨ρ, hρ, hρe⟩ := exists_add_eq_mul_one_add_of_unit_laurentMonomial hXne (imH w) (hw.map imH) μ (c := Kd) hμb hdF (M := N + 1 - Kr) (by omega) hε12
  have hat : at1 - at2 = (aF - aF') * algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (1 + ρ) := by rw [hdiffat, hρe]
  have hULat : IsUnitMulMonomialPowerSeries xv (at1 - at2) := by
    rw [hat]
    exact isUnitMulMonomialPowerSeries_mul_isOneAddMem hr ⟨imH w, hw.map imH, μ, hdF⟩ (M := N + 1 - Kr - Kd) (by omega) ⟨ρ, hρ, rfl⟩
  refine ⟨hULR _ hULat, ?_⟩
  intro m hm1 hm2 xt xtt hxt hxtt
  choose _ sx hsx hxtte using hxtt
  have hJm : Ideal.span {∏ j, (X (xv j) : SliceCompletionWithVariable Q.sliceChart)} ^ m ≤ IsLocalRing.maximalIdeal (SliceCompletionWithVariable Q.sliceChart) :=
    span_prod_X_pow_le_maximalIdeal xv hr (by omega)
  let U : Q.ExtendedFractionField := ∏ i, algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (1 + sx i) ^ Q.sliceChart.radiusExponent p i
  have hprod : ∏ i, xtt i ^ Q.sliceChart.radiusExponent p i = Q.completionLaurentMonomial (Q.sliceChart.radiusExponent p) * U := by
    rw [hxbM, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [hxtte i, map_mul, mul_zpow, sliceBoundaryInCompletion_eq_X Q hcmpH hincl]
  have hU : IsOneAddMem (Ideal.span {∏ j, (X (xv j) : SliceCompletionWithVariable Q.sliceChart)} ^ m) U :=
    isOneAddMem_prod _ _ fun i _ => isOneAddMem_zpow hJm ⟨sx i, (hSmall _ _).mp (hsx i), rfl⟩ _
  have hU0 : U ≠ 0 := by
    obtain ⟨t, ht, hte⟩ := hU
    rw [hte, map_ne_zero_iff _ (IsFractionRing.injective _ _)]
    exact (isUnit_one_add_of_mem_maximalIdeal (hJm ht)).ne_zero
  let V : Q.ExtendedFractionField := algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (1 + ρ) * U⁻¹
  have hV : IsOneAddMem (Ideal.span {∏ j, (X (xv j) : SliceCompletionWithVariable Q.sliceChart)} ^ (min m (N + 1 - Kr - Kd))) V :=
    isOneAddMem_mul (isOneAddMem_mono (Ideal.pow_le_pow_right (min_le_right _ _)) ⟨ρ, hρ, rfl⟩)
      (isOneAddMem_mono (Ideal.pow_le_pow_right (min_le_left _ _)) (isOneAddMem_inv hJm hU))
  obtain ⟨sV, hsV, hVe⟩ := hV
  have hxb0 : Q.completionLaurentMonomial (Q.sliceChart.radiusExponent p) ≠ 0 := by
    rw [hxbM]; exact Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (hy0 j)
  have hratio : (at1 - at2) / ∏ i, xtt i ^ Q.sliceChart.radiusExponent p i =
      (aF - aF') / Q.completionLaurentMonomial (Q.sliceChart.radiusExponent p) * algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (1 + sV) := by
    rw [← hVe, hat, hprod]
    show _ = (aF - aF') / Q.completionLaurentMonomial (Q.sliceChart.radiusExponent p) * (algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (1 + ρ) * U⁻¹)
    field_simp
  refine ⟨sV, (hSmall _ _).mpr (Ideal.pow_le_pow_right (by omega) hsV), hratio, ?_⟩
  have hxmZ : Q.sliceChart.laurentMonomial (Q.sliceChart.radiusExponent p) = ∏ j, ((Q.sliceChart.monomialParam j : Q.sliceChart.R) : Q.sliceAmbient) ^ Q.sliceChart.radiusExponent p j := rfl
  have hxmZ0 : Q.sliceChart.laurentMonomial (Q.sliceChart.radiusExponent p) ≠ 0 := by
    rw [hxmZ]; exact Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (hxpne j)
  rcases (hdiff a' ha' a'' ha'' hne).2 with h | h
  · left
    have ha : a' - a'' = (((⟨_, h⟩ : Q.sliceChart.R) : Q.sliceChart.R) : Q.sliceAmbient) * ∏ j, ((Q.sliceChart.monomialParam j : Q.sliceChart.R) : Q.sliceAmbient) ^ Q.sliceChart.radiusExponent p j := by
      show a' - a'' = (a' - a'') / Q.sliceChart.laurentMonomial (Q.sliceChart.radiusExponent p) * _
      rw [← hxmZ, div_mul_cancel₀ _ hxmZ0]
    have := fractionImage_unit_mul_laurentMonomial himH Q.sliceChart.monomialParam hxpne (fractionImage_sub himH hI' hI'') _ _ ha
    simp only [hxpX] at this
    refine ⟨imH ⟨_, h⟩ * (1 + sV), ?_⟩
    rw [hratio, this, ← hxbM, mul_div_cancel_right₀ _ hxb0, map_mul]
  · right
    have hne0 : a' - a'' ≠ 0 := sub_ne_zero.mpr hne
    have ha : (1 : Q.sliceChart.R) * ∏ j, ((Q.sliceChart.monomialParam j : Q.sliceChart.R) : Q.sliceAmbient) ^ Q.sliceChart.radiusExponent p j =
        (((⟨_, h⟩ : Q.sliceChart.R) : Q.sliceChart.R) : Q.sliceAmbient) * (a' - a'') := by
      show _ = Q.sliceChart.laurentMonomial (Q.sliceChart.radiusExponent p) / (a' - a'') * (a' - a'')
      rw [div_mul_cancel₀ _ hne0, ← hxmZ]; simp
    have hI := fractionImage_mul himH (fractionImage_of_mem (im := imH) ⟨_, h⟩) (fractionImage_sub himH hI' hI'')
    rw [← ha] at hI
    have := fractionImage_unit_mul_laurentMonomial himH Q.sliceChart.monomialParam hxpne hI 1 (Q.sliceChart.radiusExponent p) (by rw [Subalgebra.coe_one])
    simp only [hxpX, map_one, _root_.one_mul] at this
    obtain ⟨t, ht, hte⟩ : ∃ t ∈ Ideal.span {∏ j, (X (xv j) : SliceCompletionWithVariable Q.sliceChart)} ^ (min m (N + 1 - Kr - Kd)),
        (1 : SliceCompletionWithVariable Q.sliceChart) + sV = 1 + t := ⟨sV, hsV, rfl⟩
    obtain ⟨u, hu⟩ := isUnit_one_add_of_mem_maximalIdeal (span_prod_X_pow_le_maximalIdeal xv hr (by omega) hsV)
    refine ⟨imH ⟨_, h⟩ * ↑u⁻¹, ?_⟩
    have hu' : algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (1 + sV) * algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (↑u⁻¹ : SliceCompletionWithVariable Q.sliceChart) = 1 := by
      rw [← hu, ← map_mul, Units.mul_inv, map_one]
    have h1 : (∏ i, xtt i ^ Q.sliceChart.radiusExponent p i) / (at1 - at2) = ((at1 - at2) / ∏ i, xtt i ^ Q.sliceChart.radiusExponent p i)⁻¹ := by
      rw [inv_div]
    rw [h1, hratio, map_mul, hxbM, ← this]
    have hY : algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (imH ⟨_, h⟩) ≠ 0 := by
      intro h0
      rw [h0, MulZeroClass.zero_mul] at this
      exact (Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (hy0 j)) this.symm
    have hE : (aF - aF') / (algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (imH ⟨_, h⟩) * (aF - aF')) =
        (algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (imH ⟨_, h⟩))⁻¹ := by
      field_simp
    apply inv_eq_of_mul_eq_one_right
    rw [hE]
    calc (algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (imH ⟨_, h⟩))⁻¹ * algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (1 + sV) *
          (algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (imH ⟨_, h⟩) * algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (↑u⁻¹ : SliceCompletionWithVariable Q.sliceChart))
        = ((algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (imH ⟨_, h⟩))⁻¹ * algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (imH ⟨_, h⟩)) *
          (algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (1 + sV) * algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (↑u⁻¹ : SliceCompletionWithVariable Q.sliceChart)) := by ring
      _ = 1 := by rw [inv_mul_cancel₀ hY, hu', _root_.one_mul]

end Foliation.AllRanks.Local.Slicing
