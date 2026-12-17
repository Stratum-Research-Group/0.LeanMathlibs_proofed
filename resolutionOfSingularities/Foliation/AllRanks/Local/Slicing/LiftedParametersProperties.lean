import Foliation.AllRanks.Local.Slicing.LiftApproximation
import Foliation.AllRanks.Local.Slicing.LiftedPolynomialRoots

set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 400000

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing MvPowerSeries Statement.RationalCharts Slicing

section

section Cons

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]
variable {D : UniformizationData k Ω E} {P : SliceChoices D} (Q : SliceLiftChoices P)

theorem exists_level_isLiftedParameters_properties {n ρ : ℕ} (hQ : Q.IsAdmissible n ρ) (xf xg : Fin Q.sliceChart.r → E) (tf tg : Fin Q.sliceChart.d → E)
    (al' : Fin Q.sliceChart.c → Fin D.numBoundary → ℤ) (yf yg : Fin Q.sliceChart.c → E) (fl gl : (p : Fin Q.sliceChart.c) → Fin (Q.sliceChart.numCenterParams p) → E)
    (hL : Q.LiftsValid xf xg tf tg al' yf yg fl gl) :
    ∃ D0 : ℕ, 1 ≤ D0 ∧ ∀ D0' N m : ℕ, D0 ≤ D0' → D0' ≤ m → m ≤ N + 1 →
    ∀ (xt xtt : Fin Q.sliceChart.r → Q.ExtendedFractionField) (ttF : Fin Q.sliceChart.d → Q.ExtendedFractionField) (yt atF : Fin Q.sliceChart.c → Q.ExtendedFractionField) (newF : Q.LiftedChartVars → Q.ExtendedFractionField),
    Q.IsLiftedParameters N m xf xg tf tg al' yf yg fl gl xt xtt ttF yt atF newF →

    ((∀ i, ∃ w : SliceCompletionWithVariable Q.sliceChart, IsUnit w ∧ newF (.inr (.inl i)) = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (w * Q.completionInclusion (Q.sliceCompletionMap (Q.sliceChart.boundaryParam i)))) ∧
      (∀ p, Q.sliceChart.center p ≠ 0 → ∃ s, Q.IsBoundarySmall (m - D0') s ∧
        newF (.inr (.inr (some p))) = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.completionInclusion (Q.sliceCompletionMap (Q.sliceChart.u p)) + s)) ∧
      (∀ p, Q.sliceChart.center p = 0 → ∃ w s : SliceCompletionWithVariable Q.sliceChart, IsUnit w ∧ Q.IsBoundarySmall (m - D0') s ∧
        newF (.inr (.inr (some p))) = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (w * (Q.completionInclusion (Q.sliceCompletionMap (Q.sliceChart.u p)) + s))) ∧
      ∃ w : SliceCompletionWithVariable Q.sliceChart, IsUnit w ∧ newF (.inr (.inr none)) = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (w * MvPowerSeries.X none)) ∧

    ((∀ v, Q.IsInCompletion (newF v)) ∧
      Ideal.span {r : SliceCompletionWithVariable Q.sliceChart | ∃ v, algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField r = newF v} = CodimOne.Local.powerSeriesMaximalIdeal (Option (ChartVars Q.sliceChart)) Q.sliceChart.κ ∧
      (∀ j, ∃ r : SliceCompletionWithVariable Q.sliceChart, algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField r = ttF j ∧
        ∀ h : Q.sliceChart.transcendenceBasis j ∈ Q.sliceChart.κ, r - MvPowerSeries.C ⟨Q.sliceChart.transcendenceBasis j, h⟩ ∈ CodimOne.Local.powerSeriesMaximalIdeal (Option (ChartVars Q.sliceChart)) Q.sliceChart.κ)) := by
  classical
  have hQ0 := hQ
  obtain ⟨hP, hGG, hSl, hcmp, hVh, huth, hepsh, hHO, hMP, hVal, hConv, hRat, hGGH, h1a, h1b, h1c, hgO', hgn, hPsi,
    hψinj, hepsψ, hbe, hbeV, hcmpH, hincl, hβc, hβΦ, hβu, hepsbc, hepsbi, hepsbX, hepsbm, hepsbβ, hsmall⟩ := hQ0
  let imH : Q.sliceChart.R →+* SliceCompletionWithVariable Q.sliceChart := Q.completionInclusion.comp Q.sliceCompletionMap
  have himH : Function.Injective imH :=
    (injective_of_renameSome Q.completionInclusion hincl.1 hincl.2.1 hincl.2.2).comp (completion_injective_of_isHenselizationAtOrigin hRat.1.isHenselizationAtOrigin hcmpH)
  let xv : Fin Q.sliceChart.r → Option (ChartVars Q.sliceChart) := fun j => some (.inl j)
  have hvarX : ∀ v : ChartVars Q.sliceChart, imH (Q.sliceChart.vars v) = X (some v) := fun v => by
    show Q.completionInclusion (Q.sliceCompletionMap (Q.sliceChart.vars v)) = _
    rw [hcmpH.2, hincl.1]
  have hxpX : ∀ j, imH (Q.sliceChart.monomialParam j) = X (xv j) := fun j => hvarX (.inl j)
  have hXne : ∀ v : Option (ChartVars Q.sliceChart), (X v : SliceCompletionWithVariable Q.sliceChart) ≠ 0 := fun v h => by
    have := congrArg (MvPowerSeries.coeff (Finsupp.single v 1)) h
    rw [MvPowerSeries.coeff_X, if_pos rfl, map_zero] at this
    exact one_ne_zero this
  have hxpne : ∀ j, ((Q.sliceChart.monomialParam j : Q.sliceChart.R) : Q.sliceAmbient) ≠ 0 := fun j h => hXne (xv j) (by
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
  have hXne' : ∀ j, (X (xv j) : SliceCompletionWithVariable Q.sliceChart) ≠ 0 := fun j => hXne _
  have hy0 : ∀ j, algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (X (xv j)) ≠ 0 := fun j =>
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (hXne _)
  have hxbM : ∀ b : Fin Q.sliceChart.r → ℤ, Q.completionLaurentMonomial b = ∏ j, algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (X (xv j)) ^ b j := fun b =>
    Finset.prod_congr rfl fun j _ => by rw [sliceBoundaryInCompletion_eq_X Q hcmpH hincl]
  have hSmall : ∀ m (x : SliceCompletionWithVariable Q.sliceChart), Q.IsBoundarySmall m x ↔ x ∈ Ideal.span {∏ j, (X (xv j) : SliceCompletionWithVariable Q.sliceChart)} ^ m := by
    intro m x; rw [SliceLiftChoices.IsBoundarySmall, hPPe]

  obtain ⟨Cg1, hCg1⟩ : ∃ C : ℕ, ∀ j ∈ (Finset.univ : Finset (Fin Q.sliceChart.d)), ∃ (w : Q.sliceChart.R) (b : Fin Q.sliceChart.r → ℕ),
      IsUnit w ∧ P.sliceMapExtendByZero Q.sliceMap (tg j) = (w : Q.sliceAmbient) * Q.sliceChart.monomial b ∧ ∀ i, b i ≤ C := by
    refine exists_uniform_bound_of_monotone _ _ (fun j m m' hmm ⟨w, b, hw, h1, h2⟩ => ⟨w, b, hw, h1, fun i => (h2 i).trans hmm⟩) ?_
    intro j _
    obtain ⟨fb, gb, -, -, -, ⟨w, hw, b, hb⟩, -, -, -, -, hjg⟩ := hL.2.1 j
    exact ⟨_, w, b, hw, by rw [hjg, hb], fun i => Finset.le_sup (f := b) (Finset.mem_univ i)⟩
  obtain ⟨Cg2, hCg2⟩ : ∃ C : ℕ, ∀ p ∈ (Finset.univ : Finset (Fin Q.sliceChart.c)), Q.sliceChart.center p ≠ 0 →
      ∃ (w : Q.sliceChart.R) (b : Fin Q.sliceChart.r → ℕ), IsUnit w ∧ P.sliceMapExtendByZero Q.sliceMap (yg p) = (w : Q.sliceAmbient) * Q.sliceChart.monomial b ∧ ∀ i, b i ≤ C := by
    refine exists_uniform_bound_of_monotone _ _ (fun p m m' hmm h hap => ?_) ?_
    · obtain ⟨w, b, hw, h1, h2⟩ := h hap; exact ⟨w, b, hw, h1, fun i => (h2 i).trans hmm⟩
    intro p _
    by_cases hap : Q.sliceChart.center p = 0
    · exact ⟨0, fun h => absurd hap h⟩
    obtain ⟨fb, gb, -, -, -, ⟨w, hw, b, hb⟩, -, -, -, -, hjg⟩ := (hL.2.2.1 p hap).1
    exact ⟨_, fun _ => ⟨w, b, hw, by rw [hjg, hb], fun i => Finset.le_sup (f := b) (Finset.mem_univ i)⟩⟩
  obtain ⟨Crh, hCrh⟩ : ∃ C : ℕ, ∀ p ∈ (Finset.univ : Finset (Fin Q.sliceChart.c)), ∀ i, Q.sliceChart.radiusExponent p i ≤ C := by
    refine exists_uniform_bound_of_monotone _ _ (fun p m m' hmm h i => (h i).trans (by exact_mod_cast hmm)) ?_
    intro p _
    exact ⟨_, le_sup_toNat_natCast (Q.sliceChart.radiusExponent p)⟩
  refine ⟨2 * (Cg1 + Cg2) + Crh + 1, by omega, ?_⟩
  intro D0' N m hD0 hD0m hmN xt xtt ttF yt atF newF hnp
  set Cg := Cg1 + Cg2 with hCg
  have hm1 : 1 ≤ m := by omega
  have hnp0 := hnp
  obtain ⟨hX, hT, hxtt, hnewx, hσ, hpos, hzero, hu1⟩ := hnp
  have hxtt0 := hxtt
  have hJm : Ideal.span {∏ j, (X (xv j) : SliceCompletionWithVariable Q.sliceChart)} ^ m ≤ IsLocalRing.maximalIdeal (SliceCompletionWithVariable Q.sliceChart) :=
    span_prod_X_pow_le_maximalIdeal xv hr hm1
  choose hxttp sx hsx hxtte using hxtt
  obtain ⟨c1, -, c4⟩ := isLiftedParameters_boundary_and_homogeneous_clauses Q hcmpH hincl hm1 hD0m hnp0

  have hc3 : ∀ p, Q.sliceChart.center p = 0 → ∃ w s : SliceCompletionWithVariable Q.sliceChart, IsUnit w ∧ s ∈ Ideal.span {∏ j, (X (xv j) : SliceCompletionWithVariable Q.sliceChart)} ^ m ∧
      newF (.inr (.inr (some p))) = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (w * (imH (Q.sliceChart.u p) + s)) := by
    intro p hp
    obtain ⟨-, -, bL, w, s, hw, hs, hyt, hnew⟩ := hzero p hp
    obtain ⟨w2, hw2, he⟩ := laurent_div_liftedBoundaryParams_eq_unit_mul Q hcmpH hincl hm1 hxtt0 bL (w * (Q.completionInclusion (Q.sliceCompletionMap (Q.sliceChart.u p)) + s))
    refine ⟨w2 * w, s, hw2.mul hw, (hSmall _ _).mp hs, ?_⟩
    show _ = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (w2 * w * (Q.completionInclusion (Q.sliceCompletionMap (Q.sliceChart.u p)) + s))
    rw [hnew, hyt, _root_.mul_assoc w2 w, ← he, map_mul]
    ring

  have hc2 : ∀ p, Q.sliceChart.center p ≠ 0 → ∃ s ∈ Ideal.span {∏ j, (X (xv j) : SliceCompletionWithVariable Q.sliceChart)} ^ (m - 2 * Cg - Crh),
      newF (.inr (.inr (some p))) = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (imH (Q.sliceChart.u p) + s) := by
    intro p hap
    obtain ⟨hly, hyt, ⟨aF, haF, sa, hsa, hsae⟩, -, -, hnew⟩ := hpos p hap
    obtain ⟨fb, gb, hfbA, hgbA, hgb0, hgbU, hye, hfO, hgO, hjf, hjg⟩ := hly
    obtain ⟨w, b, hw, hgbw, hb⟩ := hCg2 p (Finset.mem_univ p) hap
    let fbR : Q.sliceChart.R := ⟨fb, hRat.1.A_subset_R ⟨fb, hfbA⟩⟩
    let gbR : Q.sliceChart.R := ⟨gb, hRat.1.A_subset_R ⟨gb, hgbA⟩⟩
    have hgF0 : algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (imH gbR) ≠ 0 := algebraMap_subalgebraHom_ne_zero himH hgb0
    let yF : Q.ExtendedFractionField := algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (imH fbR) / algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (imH gbR)
    have hyF : Q.IsSliceFractionImage (Q.sliceChart.y p) yF := ⟨fbR, gbR, hgb0, hye, (mul_div_cancel₀ _ hgF0).symm⟩
    obtain ⟨ηy, hηy, hyte⟩ := fractionImage_truncatedFlow_sub_mem Q hQ hfO hgO w hw b hgbw Cg (fun i => (hb i).trans (by omega)) N
      (by omega) yF (by rw [hjf, hjg, ← hye]; exact hyF) (yt p) hyt
    rw [hPPe] at hηy
    have hBp := (hRat.2.2.1 p).1
    have hyaF : yF - aF = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (imH (Q.sliceChart.u p)) *
        ∏ i, algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (X (xv i)) ^ Q.sliceChart.radiusExponent p i := by
      have := fractionImage_unit_mul_laurentMonomial himH Q.sliceChart.monomialParam hxpne (fractionImage_sub himH hyF haF) (Q.sliceChart.u p) (Q.sliceChart.radiusExponent p) hBp.symm
      simpa only [hxpX] using this

    let U : Q.ExtendedFractionField := ∏ i, algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (1 + sx i) ^ Q.sliceChart.radiusExponent p i
    have hprod : ∏ i, xtt i ^ Q.sliceChart.radiusExponent p i = (∏ i, algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (X (xv i)) ^ Q.sliceChart.radiusExponent p i) * U := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [hxtte i, map_mul, mul_zpow, sliceBoundaryInCompletion_eq_X Q hcmpH hincl]
    have hU : IsOneAddMem (Ideal.span {∏ j, (X (xv j) : SliceCompletionWithVariable Q.sliceChart)} ^ m) U :=
      isOneAddMem_prod _ _ fun i _ => isOneAddMem_zpow hJm ⟨sx i, (hSmall _ _).mp (hsx i), rfl⟩ _
    obtain ⟨t, ht, hte⟩ := isOneAddMem_inv hJm hU

    have hδ : ηy - sa ∈ Ideal.span {∏ j, (X (xv j) : SliceCompletionWithVariable Q.sliceChart)} ^ (m - 2 * Cg) :=
      Ideal.sub_mem _ (Ideal.pow_le_pow_right (by omega) hηy)
        (Ideal.pow_le_pow_right (by omega) ((hSmall _ _).mp hsa))
    obtain ⟨ν, hν, hνe⟩ := exists_mem_pow_sub_mul_laurentMonomial (fun j => (X (xv j) : SliceCompletionWithVariable Q.sliceChart)) hXne' (c := Crh) (M := m - 2 * Cg)
      (by omega) (Q.sliceChart.radiusExponent p) (hCrh p (Finset.mem_univ p)) hδ
    beta_reduce at hνe
    have hXX : (∏ i, algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (X (xv i)) ^ Q.sliceChart.radiusExponent p i) *
        (∏ i, algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (X (xv i)) ^ (-Q.sliceChart.radiusExponent p i)) = 1 := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun j _ => by rw [← zpow_add₀ (hy0 j), add_neg_cancel, zpow_zero]
    have hXi : (∏ i, algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (X (xv i)) ^ Q.sliceChart.radiusExponent p i)⁻¹ =
        ∏ i, algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (X (xv i)) ^ (-Q.sliceChart.radiusExponent p i) := by
      rw [← Finset.prod_inv_distrib]
      exact Finset.prod_congr rfl fun j _ => (zpow_neg _ _).symm
    have hat : atF p = aF + algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField sa := by rw [← hsae]; ring
    refine ⟨ν * (1 + t) + imH (Q.sliceChart.u p) * t, Ideal.add_mem _ (Ideal.mul_mem_right _ _ hν)
      (Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (by omega) ht)), ?_⟩
    rw [hnew, hprod, hyte, hat, div_eq_mul_inv, mul_inv, hte, hXi]
    simp only [map_add, map_mul, map_one, map_sub] at hνe ⊢
    linear_combination ((∏ i, algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (X (xv i)) ^ (-Q.sliceChart.radiusExponent p i)) *
      (1 + algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField t)) * hyaF +
      (algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (imH (Q.sliceChart.u p)) * (1 + algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField t)) * hXX +
      (1 + algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField t) * hνe
  have hPPm : ∀ I : Ideal (SliceCompletionWithVariable Q.sliceChart), (∀ i, (X (xv i) : SliceCompletionWithVariable Q.sliceChart) ∈ I) → (∏ j, (X (xv j) : SliceCompletionWithVariable Q.sliceChart)) ∈ I := by
    intro I h
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ (⟨0, hr⟩ : Fin Q.sliceChart.r))]
    exact Ideal.mul_mem_left _ _ (h _)
  have hXm : ∀ v, (X v : SliceCompletionWithVariable Q.sliceChart) ∈ CodimOne.Local.powerSeriesMaximalIdeal (Option (ChartVars Q.sliceChart)) Q.sliceChart.κ := fun v => Ideal.subset_span ⟨v, rfl⟩
  have hPPmP : (∏ j, (X (xv j) : SliceCompletionWithVariable Q.sliceChart)) ∈ CodimOne.Local.powerSeriesMaximalIdeal (Option (ChartVars Q.sliceChart)) Q.sliceChart.κ := hPPm _ fun i => hXm _
  have hpowle : ∀ (I : Ideal (SliceCompletionWithVariable Q.sliceChart)) (k : ℕ), 1 ≤ k → (∏ j, (X (xv j) : SliceCompletionWithVariable Q.sliceChart)) ∈ I →
      Ideal.span {∏ j, (X (xv j) : SliceCompletionWithVariable Q.sliceChart)} ^ k ≤ I := fun I k hk h =>
    (Ideal.pow_le_self (by omega)).trans ((Ideal.span_singleton_le_iff_mem _).mpr h)
  refine ⟨⟨c1, fun p hap => ?_, fun p hp => ?_, c4⟩, ?_, ?_, ?_⟩
  · obtain ⟨s, hs, he⟩ := hc2 p hap
    exact ⟨s, (hSmall _ _).mpr (Ideal.pow_le_pow_right (by omega) hs), he⟩
  · obtain ⟨w, s, hw, hs, he⟩ := hc3 p hp
    exact ⟨w, s, hw, (hSmall _ _).mpr (Ideal.pow_le_pow_right (by omega) hs), he⟩
  · intro v
    rcases v with i | i | o
    · exact ⟨_, by rw [hnewx i, hxtte i]⟩
    · obtain ⟨w, -, he⟩ := c1 i; exact ⟨_, he⟩
    · rcases o with _ | p
      · obtain ⟨w, -, he⟩ := c4; exact ⟨_, he⟩
      · by_cases hp : Q.sliceChart.center p = 0
        · obtain ⟨w, s, -, -, he⟩ := hc3 p hp; exact ⟨_, he⟩
        · obtain ⟨s, -, he⟩ := hc2 p hp; exact ⟨_, he⟩
  · set S := {r : SliceCompletionWithVariable Q.sliceChart | ∃ v, algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField r = newF v} with hS
    have hmemS : ∀ v (z : SliceCompletionWithVariable Q.sliceChart), newF v = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField z → z ∈ Ideal.span S :=
      fun v z h => Ideal.subset_span ⟨v, h.symm⟩
    have hinjF := IsFractionRing.injective (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro r ⟨v, hv⟩
      rcases v with i | i | o
      · rw [hnewx i, hxtte i] at hv
        rw [hinjF hv, sliceBoundaryInCompletion_eq_X Q hcmpH hincl]
        exact Ideal.mul_mem_right _ _ (hXm _)
      · obtain ⟨w, -, he⟩ := c1 i
        rw [hinjF (hv.trans he)]
        have hsg : Q.completionInclusion (Q.sliceCompletionMap (Q.sliceChart.boundaryParam i)) = X (some (.inr (.inl i))) := hvarX (.inr (.inl i))
        rw [hsg]; exact Ideal.mul_mem_left _ _ (hXm _)
      · rcases o with _ | p
        · obtain ⟨w, -, he⟩ := c4
          rw [hinjF (hv.trans he)]
          exact Ideal.mul_mem_left _ _ (hXm _)
        · by_cases hp : Q.sliceChart.center p = 0
          · obtain ⟨w, s, -, hs, he⟩ := hc3 p hp
            rw [hinjF (hv.trans he)]
            refine Ideal.mul_mem_left _ _ (Ideal.add_mem _ ?_ (hpowle _ m hm1 hPPmP hs))
            rw [show imH (Q.sliceChart.u p) = X (some (.inr (.inr p))) from hvarX (.inr (.inr p))]; exact hXm _
          · obtain ⟨s, hs, he⟩ := hc2 p hp
            rw [hinjF (hv.trans he)]
            refine Ideal.add_mem _ ?_ (hpowle _ _ (by omega) hPPmP hs)
            rw [show imH (Q.sliceChart.u p) = X (some (.inr (.inr p))) from hvarX (.inr (.inr p))]; exact hXm _
    · have hxbS : ∀ i, (X (xv i) : SliceCompletionWithVariable Q.sliceChart) ∈ Ideal.span S := by
        intro i
        obtain ⟨u, hu⟩ := isUnit_one_add_of_mem_maximalIdeal (hJm ((hSmall _ _).mp (hsx i)))
        have hz := hmemS (.inl i) _ ((hnewx i).trans (hxtte i))
        have : (X (xv i) : SliceCompletionWithVariable Q.sliceChart) = Q.sliceBoundaryInCompletion i * (1 + sx i) * ↑u⁻¹ := by
          rw [← hu, _root_.mul_assoc, Units.mul_inv, _root_.mul_one, sliceBoundaryInCompletion_eq_X Q hcmpH hincl]
        rw [this]; exact Ideal.mul_mem_right _ _ hz
      have hPPS : (∏ j, (X (xv j) : SliceCompletionWithVariable Q.sliceChart)) ∈ Ideal.span S := hPPm _ hxbS
      rw [CodimOne.Local.powerSeriesMaximalIdeal, Ideal.span_le]
      rintro _ ⟨w, rfl⟩
      rcases w with _ | v
      · obtain ⟨w, hw, he⟩ := c4
        obtain ⟨W, rfl⟩ := hw
        have hz := hmemS (.inr (.inr none)) _ he
        have : (X none : SliceCompletionWithVariable Q.sliceChart) = ((W⁻¹ : (SliceCompletionWithVariable Q.sliceChart)ˣ) : SliceCompletionWithVariable Q.sliceChart) * ((W : SliceCompletionWithVariable Q.sliceChart) * X none) := by rw [← _root_.mul_assoc, Units.inv_mul, _root_.one_mul]
        rw [this]; exact Ideal.mul_mem_left _ _ hz
      · rcases v with i | i | p
        · exact hxbS i
        · obtain ⟨w, hw, he⟩ := c1 i
          obtain ⟨W, rfl⟩ := hw
          have hz := hmemS (.inr (.inl i)) _ he
          have : (X (some (.inr (.inl i))) : SliceCompletionWithVariable Q.sliceChart) = ((W⁻¹ : (SliceCompletionWithVariable Q.sliceChart)ˣ) : SliceCompletionWithVariable Q.sliceChart) * ((W : SliceCompletionWithVariable Q.sliceChart) * Q.completionInclusion (Q.sliceCompletionMap (Q.sliceChart.boundaryParam i))) := by
            rw [← _root_.mul_assoc, Units.inv_mul, _root_.one_mul]; exact (hvarX (.inr (.inl i))).symm
          rw [this]; exact Ideal.mul_mem_left _ _ hz
        · by_cases hp : Q.sliceChart.center p = 0
          · obtain ⟨w, s, hw, hs, he⟩ := hc3 p hp
            obtain ⟨W, rfl⟩ := hw
            have hz := hmemS (.inr (.inr (some p))) _ he
            have : (X (some (.inr (.inr p))) : SliceCompletionWithVariable Q.sliceChart) = ((W⁻¹ : (SliceCompletionWithVariable Q.sliceChart)ˣ) : SliceCompletionWithVariable Q.sliceChart) * ((W : SliceCompletionWithVariable Q.sliceChart) * (imH (Q.sliceChart.u p) + s)) - s := by
              rw [← _root_.mul_assoc, Units.inv_mul, _root_.one_mul, add_sub_cancel_right]; exact (hvarX (.inr (.inr p))).symm
            rw [this]
            exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ hz) (hpowle _ m hm1 hPPS hs)
          · obtain ⟨s, hs, he⟩ := hc2 p hp
            have hz := hmemS (.inr (.inr (some p))) _ he
            have : (X (some (.inr (.inr p))) : SliceCompletionWithVariable Q.sliceChart) = (imH (Q.sliceChart.u p) + s) - s := by
              rw [add_sub_cancel_right]; exact (hvarX (.inr (.inr p))).symm
            rw [this]
            exact Ideal.sub_mem _ hz (hpowle _ _ (by omega) hPPS hs)
  · intro j
    obtain ⟨hlt, hImgT⟩ := hT j
    obtain ⟨fb, gb, hfbA, hgbA, hgb0, hgbU, hte', hfO, hgO, hjf, hjg⟩ := hlt
    obtain ⟨w, b, hw, hgbw, hb⟩ := hCg1 j (Finset.mem_univ j)
    have htmem : Q.sliceChart.transcendenceBasis j ∈ Q.sliceChart.κ := hRat.1.transcendenceBasis_mem j
    have htR : Q.sliceChart.transcendenceBasis j ∈ Q.sliceChart.R := hRat.1.isHenselizationAtOrigin.1 _ htmem
    let ttR : Q.sliceChart.R := ⟨_, htR⟩
    have hImgtt : Q.IsSliceFractionImage (P.sliceMapExtendByZero Q.sliceMap (tf j) / P.sliceMapExtendByZero Q.sliceMap (tg j)) (algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (imH ttR)) := by
      rw [hjf, hjg, ← hte']; exact fractionImage_of_mem (im := imH) ttR
    obtain ⟨η, hη, he⟩ := fractionImage_truncatedFlow_sub_mem Q hQ hfO hgO w hw b hgbw Cg (fun i => (hb i).trans (by omega)) N (by omega)
      _ hImgtt (ttF j) hImgT
    refine ⟨imH ttR + η, by rw [map_add, he], fun h => ?_⟩
    have hC : imH ttR = MvPowerSeries.C ⟨Q.sliceChart.transcendenceBasis j, h⟩ := by
      show Q.completionInclusion (Q.sliceCompletionMap ⟨_, htR⟩) = _
      rw [hcmpH.1 ⟨Q.sliceChart.transcendenceBasis j, h⟩ htR, hincl.2.1]
    rw [hC, add_sub_cancel_left]
    rw [hPPe] at hη
    exact hpowle _ _ (by omega) hPPmP hη

end Cons

end

end Foliation.AllRanks.Local.Slicing
