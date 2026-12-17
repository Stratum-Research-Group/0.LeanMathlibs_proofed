import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousCharts.WeightZeroUnits
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.HomogeneousCharts.KrullDimLocalizationBound
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.GradedMaximalLogCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.HomogeneousLogCoordinates
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension DirectSum
universe u

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K''] [FaithfulSMul k K''] {T : K''} {E : Subalgebra k K''} [GradedRing (weightSubmodule (K' := K') T E)]

theorem exists_isGradedMaximal_logCoordinates [IsLocalRing k] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.KrullDimLocalizationLeTrdegAdd k) {p : ℕ} [Fact p.Prime]
    {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ} {ee m : ℕ} {sb : Fin ee → k} {t : Fin m → k} {ph : k →+* k}
    (hW : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red sb t ph) (hpu : ¬ IsUnit (p : k)) {r : ℕ} {c f : K'}
    (hT : InvariantChartSetting p T E r c f) {P : Ideal E} (hP : P.IsPrime)
    (hfR : algebraMap K' K'' f ∈ nonUnitsIn (localizationAt E P)) :
    ∃ mm : Ideal E, IsGradedMaximal (weightSubmodule (K' := K') T E) mm ∧
      (∀ y : E, SetLike.IsHomogeneousElem (weightSubmodule (K' := K') T E) y → y ∈ P → y ∈ mm) ∧
      ∃ w : ℕ, 0 < w ∧ (w : ℤ) ∣ r ∧ ∃ ν : E, ν ∈ (weightSubmodule (K' := K') T E) w ∧ ν ∉ mm ∧
        (∀ (l : ℤ) (h : E), h ∈ (weightSubmodule (K' := K') T E) l → h ∉ mm → (w : ℤ) ∣ l) ∧
      ∃ n : ℕ, Algebra.trdeg k K'' = n ∧
      ∃ C : LogCoordinates (localizationAt E mm) (spanIn (localizationAt E mm) {algebraMap K' K'' f}),
        (∀ a, a ∈ C.Q ↔ ∀ i, 0 ≤ a i) ∧ C.r + C.c ≤ n + m := by
  classical
  haveI : IsNoetherianRing E := (hB.chart hT.chart).1
  have hI0h : (P.homogeneousCore (weightSubmodule (K' := K') T E)).toIdeal.IsHomogeneous (weightSubmodule (K' := K') T E) :=
    (P.homogeneousCore (weightSubmodule (K' := K') T E)).isHomogeneous
  have hI0t : (P.homogeneousCore (weightSubmodule (K' := K') T E)).toIdeal ≠ ⊤ := fun h =>
    hP.ne_top (top_le_iff.1 (h ▸ Ideal.toIdeal_homogeneousCore_le (weightSubmodule (K' := K') T E) P))
  obtain ⟨mm, hI0, hm⟩ := exists_isGradedMaximal_le (weightSubmodule (K' := K') T E) _ hI0h hI0t
  have hp := hm.isPrime
  have hPm : ∀ y : E, SetLike.IsHomogeneousElem (weightSubmodule (K' := K') T E) y → y ∈ P → y ∈ mm := fun y hy hyP =>
    hI0 (Ideal.mem_homogeneousCore_of_homogeneous_of_mem hy hyP)
  let u : E := ⟨algebraMap K' K'' c * T ^ r, hT.unit.1⟩
  have hu : u ∈ (weightSubmodule (K' := K') T E) (r : ℤ) := ⟨c, by simp [u]⟩
  have hum : u ∉ mm := by
    intro h; apply hm.ne_top; rw [Ideal.eq_top_iff_one]
    have : (1 : E) = u * ⟨(u : K'')⁻¹, hT.unit.2.2⟩ :=
      Subtype.ext (by
        show (1 : K'') = (u : K'') * (u : K'')⁻¹
        rw [mul_inv_cancel₀ hT.unit.2.1])
    rw [this]; exact mm.mul_mem_right _ h
  obtain ⟨w, hw0, hwr, ⟨ν, hν, hνm⟩, hdiv⟩ := exists_weight_dvd_of_isGradedMaximal (weightSubmodule (K' := K') T E) hm hT.pos hu hum
  obtain ⟨ν', -, -, -, hνν1⟩ := exists_mul_sub_one_mem_of_not_mem hm hν hνm
  have hnt := one_not_mem_sup_span_sub_one (weightSubmodule (K' := K') T E) hm.hom hm.ne_top (by exact_mod_cast hw0) hν hνν1
  obtain ⟨M, hMmax, hMle⟩ := Ideal.exists_le_maximal (mm ⊔ Ideal.span {ν - 1})
    (fun h => hnt (by rw [h]; trivial))
  have hlt : mm < M := by
    refine lt_of_le_of_ne (le_sup_left.trans hMle) fun h => ?_
    have h1 : ν - 1 ∈ M := hMle (Ideal.mem_sup_right (Ideal.subset_span rfl))
    rw [← h] at h1
    exact sub_one_not_mem_of_mem_weight_ne_zero hm (by exact_mod_cast hw0.ne') hν hνm h1
  have hF0 : algebraMap K' K'' f ≠ 0 := (map_ne_zero _).2 hT.f_ne
  have hpP : (p : E) ∈ P := by
    rw [NormalAffineChart.mem_iff_not_isUnitIn_localizationAt hP]
    intro hU
    obtain ⟨ρ, hρ, hρe⟩ := mem_spanIn_singleton_iff.1 (hT.p_mem (localizationAt E P) ⟨P, hP, rfl⟩)
    have hpe : (((p : E) : K'')) = (p : K'') := by simp
    rw [hpe] at hU
    apply hfR.2
    refine ⟨hfR.1, hF0, ?_⟩
    have : (algebraMap K' K'' f)⁻¹ = ρ * (p : K'')⁻¹ := by
      rw [hρe, mul_inv, ← mul_assoc, mul_inv_cancel₀ (left_ne_zero_of_mul (hρe ▸ hU.2.1)), one_mul]
    rw [this]; exact (localizationAt E P).mul_mem hρ hU.2.2
  have hpH : SetLike.IsHomogeneousElem (weightSubmodule (K' := K') T E) (p : E) := ⟨0, ⟨(p : K'), by simp⟩⟩
  have hpM : (p : E) ∈ M := hMle (Ideal.mem_sup_left (hPm _ hpH hpP))
  obtain ⟨n, hn, hdimM⟩ := hD p κ red ee m sb t ph hW hpu K'' E M hT.chart hMmax hpM
  have hdim := ringKrullDim_localizationAt_add_one_le hp hMmax.isPrime hlt
  obtain ⟨C, hC⟩ := hT.snc (localizationAt E mm) ⟨mm, hp, rfl⟩
  refine ⟨mm, hm, hPm, w, hw0, hwr, ν, hν, hνm, hdiv, n, hn, C, hC, ?_⟩
  have hCd := C.dim
  rw [hCd] at hdim
  have hdim2 := hdim.trans hdimM
  have : ((C.r + C.c + 1 : ℕ) : WithBot ℕ∞) ≤ ((n + 1 + m : ℕ) : WithBot ℕ∞) := by exact_mod_cast hdim2
  have := WithBot.coe_le_coe.1 this
  have := ENat.coe_le_coe.1 this
  omega

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.GradedMaximalLogCoordinates

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension DirectSum Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.HomogeneousLogCoordinates
universe u
variable (k : Type u) [CommRing k]

theorem weightZeroIsUnitOffCoordinateSpan_of_krullDimLocalizationLe [IsLocalRing k] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hM0 : MonomialIdealIntersectColonPrime k) (hD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.KrullDimLocalizationLeTrdegAdd k)
    (hDF : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.DeltaAtEqTrdegFormula k) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity.WeightZeroIsUnitOffCoordinateSpan k := by
  intro p _ κ _ _ red ee m sb t ph hW hp K' K'' _ _ _ _ _ _ _ _ T E r c f hT hTn R hR hfR
  classical
  obtain ⟨P, hP, rfl⟩ := hR
  letI := gradedRing E hT.tr hT.inv
  have hT0 : T ≠ 0 := ne_zero_of_transcendental hT.tr
  haveI : IsNoetherianRing E := (hB.chart hT.chart).1
  obtain ⟨mm, hm, hPm, w, hw0, hwr, ν, hν, hνm, hdiv, n, hn, C, hC, hCn⟩ := GradedMaximalLogCoordinates.exists_isGradedMaximal_logCoordinates hB hD hW hp hT hP hfR
  have hp := hm.isPrime
  have hFE : algebraMap K' K'' f ∈ E := hT.f_mem
  have hF0 : algebraMap K' K'' f ≠ 0 := (map_ne_zero _).2 hT.f_ne
  have hFh : HasWeight (K' := K') T 0 (algebraMap K' K'' f) := ⟨f, by simp⟩
  have hFm : (⟨algebraMap K' K'' f, hFE⟩ : E) ∈ mm := hPm _ ⟨0, hFh⟩ ((NormalAffineChart.mem_iff_not_isUnitIn_localizationAt hP _).2 hfR.2)
  obtain ⟨hr, X, Y, hX, hY, hspan, hXu⟩ := exists_homogeneous_generators_isUnitIn_div_chartUnits hB hM0 hT.chart hm hFE hFh hF0 hFm C hC hCn
  have hle : E ≤ localizationAt E mm := le_localizationAt E mm
  have hXw : ∀ i, ∃ l, HasWeight (K' := K') T l (X i) := fun i => by
    obtain ⟨y, hy, ⟨l, hl⟩, -⟩ := (hX i).1; exact ⟨l, hy ▸ hl⟩
  have hYw : ∀ j, ∃ l, HasWeight (K' := K') T l (Y j) := fun j => by
    obtain ⟨y, hy, ⟨l, hl⟩, -⟩ := (hY j).1; exact ⟨l, hy ▸ hl⟩
  choose dx hdx using hXw
  choose dy hdy using hYw
  have hXE : ∀ i, X i ∈ E := fun i => homogeneousElemsOf_subset mm (hX i).1
  have hYE : ∀ j, Y j ∈ E := fun j => homogeneousElemsOf_subset mm (hY j).1
  obtain ⟨a, ha, u0, hu0, hFe⟩ := exists_eq_isUnitIn_mul_monomial_one_le C hC (hle hFE) hF0
  obtain ⟨N, hN⟩ := hT.T_div (localizationAt E mm) ⟨mm, hp, rfl⟩
  obtain ⟨b, hb, u1, hu1, hTe⟩ := exists_eq_isUnitIn_mul_monomial_of_pow_mem_spanIn C hC (hle hFE) (hle hT.T_mem) hT0 hN
  have e1 : algebraMap K' K'' f / ∏ i, X i ^ a i = u0 * (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.monomial C a / ∏ i, X i ^ a i) := by
    rw [← mul_div_assoc]; exact congrArg (fun z => z / ∏ i, X i ^ a i) hFe
  have e2 : T / ∏ i, X i ^ b i = u1 * (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.monomial C b / ∏ i, X i ^ b i) := by
    rw [← mul_div_assoc]; exact congrArg (fun z => z / ∏ i, X i ^ b i) hTe
  have hgfU : IsUnitIn (localizationAt E mm) (algebraMap K' K'' f / ∏ i, X i ^ a i) := by
    rw [e1]; exact isUnitIn_mul hu0 (isUnitIn_monomial_div_prod_zpow C X hXu a)
  have hgTU : IsUnitIn (localizationAt E mm) (T / ∏ i, X i ^ b i) := by
    rw [e2]; exact isUnitIn_mul hu1 (isUnitIn_monomial_div_prod_zpow C X hXu b)
  have hgfw := hasWeight_div hT0 hFh (hasWeight_prod hT0 Finset.univ _ _ (fun i _ => hasWeight_zpow hT0 (hdx i) (a i)))
  have hTw : HasWeight (K' := K') T 1 T := ⟨1, by simp⟩
  have hgTw := hasWeight_div hT0 hTw (hasWeight_prod hT0 Finset.univ _ _ (fun i _ => hasWeight_zpow hT0 (hdx i) (b i)))
  have hνU : IsUnitIn (localizationAt E mm) (ν : K'') := isUnitIn_localizationAt hνm
  set G : Set K'' := Set.range X ∪ Set.range Y with hGdef
  have hG : G ⊆ homogeneousElemsOf (K' := K') (T := T) mm := by
    rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact (hX i).1
    · exact (hY j).1
  have hGE : G ⊆ E := hG.trans (homogeneousElemsOf_subset mm)
  have hGh : ∀ x ∈ G, ∃ l, HasWeight (K' := K') T l x := by
    rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨_, hdx i⟩
    · exact ⟨_, hdy j⟩
  obtain ⟨Tf, hTfH, hTffin, hTfspan⟩ := hB.fin_span (inferInstance : IsNoetherianRing E) (homogeneousElemsOf_subset (K' := K') (T := T) mm)
  have hshrT : HasBasicOpenNeighborhood (K' := K') (T := T) mm (fun A => ∀ t ∈ hTffin.toFinset, t ∈ spanIn A G) := by
    apply hasBasicOpenNeighborhood_finset_forall hm _ (fun t A => t ∈ spanIn A G) (fun t => isUpwardClosed_mem_spanIn G t)
    intro t htf
    rw [Set.Finite.mem_toFinset] at htf
    obtain ⟨y, rfl, ⟨l, hl⟩, hym⟩ := hTfH htf
    refine hasBasicOpenNeighborhood_mem_spanIn hm hGE hGh hl ?_
    rw [← hspan]; exact ⟨hle y.2, (NormalAffineChart.mem_iff_not_isUnitIn_localizationAt hp y).1 hym⟩
  obtain ⟨s, hs0, hsm, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := hasBasicOpenNeighborhood_and hm
    (isUpwardClosed_and k (isUpwardClosed_and k (isUpwardClosed_isUnitIn _) (isUpwardClosed_isUnitIn _)) (isUpwardClosed_isUnitIn _)) (show IsUpwardClosed (fun A => ∀ t ∈ hTffin.toFinset, t ∈ spanIn A G) from
      fun A B h hA t ht => isUpwardClosed_mem_spanIn G t A B h (hA t ht))
    (hasBasicOpenNeighborhood_and hm (isUpwardClosed_and k (isUpwardClosed_isUnitIn _) (isUpwardClosed_isUnitIn _)) (isUpwardClosed_isUnitIn _)
      (hasBasicOpenNeighborhood_and hm (isUpwardClosed_isUnitIn _) (isUpwardClosed_isUnitIn _) (hasBasicOpenNeighborhood_isUnitIn hT.tr hm hgfw hgfU) (hasBasicOpenNeighborhood_isUnitIn hT.tr hm hgTw hgTU))
      (hasBasicOpenNeighborhood_isUnitIn hT.tr hm hν hνU)) hshrT
  have h4' : ∀ t ∈ Tf, t ∈ spanIn (away E (s : K'')) G := fun t ht => h4 t (by simpa using ht)
  have hK1 := mem_spanIn_away_iff_mem hm hG hTfspan hsm h4'
  obtain ⟨s0, hs0e⟩ := hs0
  have hss : algebraMap K' K'' s0 = s := by rw [hs0e]; simp
  have hsE : (s : K'') ∈ E := s.2
  have hs00 : (s : K'') ≠ 0 := Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.HomogeneousCoordinates.coe_ne_zero_of_not_mem hsm
  have hsP : s ∉ P := fun h => hsm (hPm s ⟨0, ⟨s0, hs0e⟩⟩ h)
  have hsU : IsUnitIn (localizationAt E P) (s : K'') := isUnitIn_localizationAt hsP
  have hsw : HasWeight (K' := K') T 0 (s : K'') := ⟨s0, hs0e⟩
  have hpowE : ∀ z ∈ away E (s : K''), ∃ M : ℕ, (s : K'') ^ M * z ∈ E := fun z hz =>
    (AwayLocalization.mem_away_iff hsE hs00).1 hz
  have hspw : ∀ M : ℕ, HasWeight (K' := K') T 0 ((s : K'') ^ M) := fun M => by
    have := hasWeight_zpow hT0 hsw (M : ℤ); simpa using this
  have hinvs : ∀ M : ℕ, ((s : K'') ^ M)⁻¹ ∈ away E (s : K'') := fun M => by
    rw [← inv_pow]; exact (away E _).pow_mem (AwayLocalization.inv_mem_away E _) M
  refine ⟨s0, by rw [hss]; exact hsE, by rw [hss]; exact hsU, ?_⟩
  rw [hss]
  let H0 : HomogeneousCoordinates (K' := K') p ee T (away E (s : K'')) r f :=
    { s := C.r
      cc := n + m - C.r
      w := w
      w_pos := hw0
      w_dvd := hwr
      ν := ν
      ν_wt := hν
      ν_unit := h3
      x := X
      y := Y
      dx := dx
      freeCoordWeight := dy
      x_wt := hdx
      y_wt := hdy
      x_mem := fun i => ⟨AwayLocalization.le_away E _ (hXE i), (hX i).2⟩
      y_mem := fun j => ⟨AwayLocalization.le_away E _ (hYE j), (hY j).2⟩
      mm_ne := by
        intro h
        apply hm.ne_top
        rw [Ideal.eq_top_iff_one]
        exact (hK1 1).1 (by simpa using h)
      res := by
        intro l h hh hw
        obtain ⟨M, hM⟩ := hpowE h hh
        have hbw : ((⟨(s : K'') ^ M * h, hM⟩ : E) ∈ weightSubmodule (K' := K') T E l) := by
          have := hasWeight_mul hT0 (hspw M) hw; rwa [zero_add] at this
        by_cases hbm : (⟨(s : K'') ^ M * h, hM⟩ : E) ∈ mm
        · refine ⟨0, zero_mem _, ?_, fun _ => rfl⟩
          rw [zero_mul, sub_zero]
          have hin := (hK1 _).2 hbm
          have : h = ((s : K'') ^ M)⁻¹ * ((s : K'') ^ M * h) := by field_simp
          rw [this]
          exact AwayLocalization.mul_mem_submodule (hinvs M) hin
        · have hwl : (w : ℤ) ∣ l := hdiv l _ hbw hbm
          have hν0 : (ν : K'') ≠ 0 := hνU.2.1
          refine ⟨h * (ν : K'') ^ (-(l / (w : ℤ))), ?_, ?_, fun hnd => absurd hwl hnd⟩
          · rw [mem_weightZeroPart_iff]
            refine ⟨(away E _).mul_mem hh (zpow_mem_of_isUnitIn h3 _), ?_⟩
            have := hasWeight_mul hT0 hw (hasWeight_zpow hT0 hν (-(l / (w : ℤ))))
            have e : l + (w : ℤ) * -(l / (w : ℤ)) = 0 := by
              rw [mul_neg, Int.mul_ediv_cancel' hwl]; ring
            rwa [e] at this
          · rw [mul_assoc, ← zpow_add₀ hν0, neg_add_cancel, zpow_zero, mul_one, sub_self]
            exact zero_mem _
      max0 := by
        intro a0 ha0 hnot
        rw [mem_weightZeroPart_iff] at ha0
        obtain ⟨ha0E, ha0w⟩ := ha0
        obtain ⟨M, hM⟩ := hpowE a0 ha0E
        have hbw : ((⟨(s : K'') ^ M * a0, hM⟩ : E) ∈ weightSubmodule (K' := K') T E 0) := by
          have := hasWeight_mul hT0 (hspw M) ha0w; rwa [zero_add] at this
        have hbm : (⟨(s : K'') ^ M * a0, hM⟩ : E) ∉ mm := by
          intro hbm
          apply hnot
          have hin := (hK1 _).2 hbm
          have : a0 = ((s : K'') ^ M)⁻¹ * ((s : K'') ^ M * a0) := by field_simp
          rw [this]
          exact AwayLocalization.mul_mem_submodule (hinvs M) hin
        obtain ⟨β, hβ, -, -, hβ1⟩ := exists_mul_sub_one_mem_of_not_mem hm hbw hbm
        refine ⟨(s : K'') ^ M * β, ?_, ?_⟩
        · rw [mem_weightZeroPart_iff]
          refine ⟨(away E _).mul_mem ((away E _).pow_mem (AwayLocalization.le_away E _ hsE) M) (AwayLocalization.le_away E _ β.2), ?_⟩
          have := hasWeight_mul hT0 (hspw M) (show HasWeight (K' := K') T 0 (β : K'') by rw [neg_zero] at hβ; exact hβ)
          rwa [zero_add] at this
        · have := (hK1 _).2 hβ1
          have e : (((⟨(s : K'') ^ M * a0, hM⟩ : E) * β - 1 : E) : K'') = a0 * ((s : K'') ^ M * β) - 1 := by
            push_cast; ring
          rwa [e] at this
      a₀ := a
      a₀_pos := ha
      b₀ := 0
      f_eq := by rw [zpow_zero, mul_one]; exact h1
      b₁ := b
      b₁_nn := hb
      c₁ := 0
      T_eq := by rw [zpow_zero, mul_one]; exact h2
      rank := by
        intro R hR hfRR
        have hsp := hB.away_chart hT.chart hsE hs00
        have hR' := hR
        rw [hsp.2] at hR'
        have hL : IsLocalSubalgebra R := (hB.spec_iff.1 hR).1
        obtain ⟨n', hn', hδR⟩ := hDF p κ red ee m sb t ph hW K'' (away E (s : K'')) hsp.1.1 hsp.1.2.1 R hR
          (principal_subset_nonUnitsIn_of_isLocalSubalgebra hB hL hfRR (hT.p_mem R hR'.1)) (fun i => principal_subset_nonUnitsIn_of_isLocalSubalgebra hB hL hfRR (hTn R hR'.1 i))
        have hnn : n' = n := by exact_mod_cast (hn'.symm.trans hn)
        subst hnn
        have e : C.r + (n' + m - C.r) + 1 + ee = n' + 1 + m + ee := by omega
        show Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.DimAddPDegreeEq p R (C.r + (n' + m - C.r) + 1 + ee)
        rw [e]; exact hδR }
  refine ⟨H0, ?_⟩
  intro a0 ha0 hnot
  rw [mem_weightZeroPart_iff] at ha0
  obtain ⟨ha0E, ha0w⟩ := ha0
  obtain ⟨M, hM⟩ := hpowE a0 ha0E
  have hbw : ((⟨(s : K'') ^ M * a0, hM⟩ : E) ∈ weightSubmodule (K' := K') T E 0) := by
    have := hasWeight_mul hT0 (hspw M) ha0w; rwa [zero_add] at this
  have hbm : (⟨(s : K'') ^ M * a0, hM⟩ : E) ∉ mm := by
    intro hbm
    apply hnot
    have hin := (hK1 _).2 hbm
    have : a0 = ((s : K'') ^ M)⁻¹ * ((s : K'') ^ M * a0) := by field_simp
    rw [this]
    exact AwayLocalization.mul_mem_submodule (hinvs M) hin
  have hbP : (⟨(s : K'') ^ M * a0, hM⟩ : E) ∉ P := fun h => hbm (hPm _ ⟨0, hbw⟩ h)
  have hbU : IsUnitIn (localizationAt E P) ((s : K'') ^ M * a0) := isUnitIn_localizationAt hbP
  have e : a0 = ((s : K'') ^ M * a0) / (s : K'') ^ M := by field_simp
  rw [e]
  exact isUnitIn_div hbU (by simpa using isUnitIn_zpow hsU (M : ℤ))

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MonomialChartLogRegularity
