import Foliation.AllRanks.Local.Slicing.LiftedChartAsChart

set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option maxHeartbeats 3200000

universe u

namespace Foliation.AllRanks.Local.Slicing

section

open IsLocalRing Curves.Local.Derivations Statement.RationalCharts Slicing Polynomial

theorem norm_sum_lt_one_of_ultrametric {Ω : Type*} [NormedField Ω] [IsUltrametricDist Ω] {ι : Type*} (s : Finset ι) (f : ι → Ω)
    (h : ∀ i ∈ s, ‖f i‖ < 1) : ‖∑ i ∈ s, f i‖ < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
      (max_lt (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

section Chart

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E} {P : SliceChoices D} (Q : SliceLiftChoices P)

noncomputable def constantCoeffAlgHom : SliceCompletionWithVariable Q.sliceChart →ₐ[k] Q.sliceAmbient :=
  Q.sliceChart.κ.val.comp
    { (MvPowerSeries.constantCoeff (σ := Option (ChartVars Q.sliceChart)) (R := Q.sliceChart.κ)) with
      commutes' := fun c => by
        show MvPowerSeries.constantCoeff (algebraMap k (SliceCompletionWithVariable Q.sliceChart) c) = algebraMap k Q.sliceChart.κ c
        rw [MvPowerSeries.algebraMap_apply, MvPowerSeries.constantCoeff_C] }

theorem constantCoeffAlgHom_apply (f : SliceCompletionWithVariable Q.sliceChart) :
    constantCoeffAlgHom Q f = ((MvPowerSeries.constantCoeff (R := Q.sliceChart.κ) f : Q.sliceChart.κ) : Q.sliceAmbient) := rfl

variable {κ' : IntermediateField k E} {R'E : Subalgebra k E} {ι : R'E →ₐ[k] SliceCompletionWithVariable Q.sliceChart} {yv : Q.LiftedChartVars → R'E}
  {tE : Fin Q.sliceChart.d → R'E} {newF : Q.LiftedChartVars → Q.ExtendedFractionField} {ttF : Fin Q.sliceChart.d → Q.ExtendedFractionField}

theorem liftedChart_isChart {n ρ : ℕ} (hn : 2 ≤ n) (hDv : D.IsValidWithoutDensity n ρ) (hC : P.chart.IsChart)
    (hDH : Q.sliceUniformizationData.IsValidWithoutDensity (n - 1) (ρ - 1)) (hCH : Q.sliceChart.IsChart) (hΓ : divisibleValueGroup Q.sliceUniformizationData.residueField = divisibleValueGroup D.residueField)
    (hcmpH : IsCompletionMap Q.sliceChart Q.sliceCompletionMap) (hincl : IsSliceCompletionInclusion Q.sliceChart Q.completionInclusion)
    (hεi : ∀ z, Q.extendedPoint (Q.completionInclusion (Q.sliceCompletionMap z)) = Q.sliceChart.toAmbient z)
    (hεl : ∀ f, ‖Q.extendedPoint f‖ < 1 ↔ f ∈ CodimOne.Local.powerSeriesMaximalIdeal (Option (ChartVars Q.sliceChart)) Q.sliceChart.κ)
    (hNC : Q.IsLiftedChart newF ttF κ' R'E ι yv tE)
    (htt : ∀ j, ∃ r : SliceCompletionWithVariable Q.sliceChart, algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField r = ttF j ∧
        ∀ h : Q.sliceChart.transcendenceBasis j ∈ Q.sliceChart.κ, r - MvPowerSeries.C ⟨Q.sliceChart.transcendenceBasis j, h⟩ ∈ CodimOne.Local.powerSeriesMaximalIdeal (Option (ChartVars Q.sliceChart)) Q.sliceChart.κ)
    (mp : ℕ) (x : Fin Q.sliceChart.r → E) (qx : Fin Q.sliceChart.r → Fin Q.sliceChart.r → ℤ)
    (nexp : Fin D.numBoundary → Fin Q.sliceChart.r → ℤ) (yS aS : Option (Fin Q.sliceChart.c) → E) (rhS : Option (Fin Q.sliceChart.c) → Fin Q.sliceChart.r → ℤ)
    (je : Fin Q.sliceChart.c → ℕ) (e : (p : Fin Q.sliceChart.c) → Fin (je p) → E)
    (Pp : (p : Fin Q.sliceChart.c) → Polynomial (Algebra.adjoin k (Set.range (e p)))) :
    (liftedChart Q κ' R'E tE yv ((extendedPointAlgHom Q hcmpH hincl hεi).comp ι) mp x qx nexp yS aS rhS je e Pp).IsChart := by
  obtain ⟨hRle, hι, hιR, hyv, htE, hT, hκR, hκ', hκfin, hhens, hdense, hεloc, hεR⟩ := hNC
  have heps : ∀ z : R'E, (liftedChart Q κ' R'E tE yv ((extendedPointAlgHom Q hcmpH hincl hεi).comp ι) mp x qx nexp yS aS rhS je e Pp).toAmbient z = Q.extendedPoint (ι z) := fun z => rfl
  have hT1 : ∀ (q : E) (h : q ∈ R'E), (liftedChart Q κ' R'E tE yv ((extendedPointAlgHom Q hcmpH hincl hεi).comp ι) mp x qx nexp yS aS rhS je e Pp).epsExtended q = Q.extendedPoint (ι ⟨q, h⟩) := by
    intro q h
    classical
    unfold RationalChart.epsExtended
    exact dif_pos (c := q ∈ R'E) h

  have hcc : ∀ j, constantCoeffAlgHom Q (ι (tE j)) = Q.sliceChart.transcendenceBasis j := by
    intro j
    obtain ⟨r, hr, hr0⟩ := htt j
    have h1 : ι (tE j) = r := IsFractionRing.injective (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField ((htE j).trans hr.symm)
    have h2 := hr0 (hCH.transcendenceBasis_mem j)
    rw [CodimOne.Local.mvPowerSeries_mem_maximalIdeal_iff, _root_.map_sub, MvPowerSeries.constantCoeff_C, sub_eq_zero] at h2
    rw [constantCoeffAlgHom_apply, h1, h2]

  have hεC : ∀ c : Q.sliceChart.κ, Q.extendedPoint (MvPowerSeries.C c) = Q.sliceChart.toAmbient ⟨c, hCH.isHenselizationAtOrigin.1 c c.2⟩ := by
    intro c
    have h1 := hεi ⟨c, hCH.isHenselizationAtOrigin.1 c c.2⟩
    rw [hcmpH.1, hincl.2.1] at h1
    exact h1
  refine
    { transcendenceBasis_mem := ?_, transcendenceBasis_algebraicIndependent := ?_, κ_fin := hκfin, isHenselizationAtOrigin := ?_, trdeg_eq := ?_, r_eq_finrank_divisibleValueGroup := ?_, residue_isAlgebraic := ?_,
      A_subset_R := fun a => hRle (hC.A_subset_R a), n_mem := fun i => hRle (hC.n_mem i), norm_toAmbient_le_one := ?_,
      not_isUnit_iff_norm_toAmbient_lt_one := fun z => hεloc z, toAmbient_A := ?_ }
  · intro j
    refine (hκ' (tE j)).2 ?_
    exact isAlgebraic_algebraMap (⟨(tE j : E), Algebra.subset_adjoin ⟨j, rfl⟩⟩ :
      Algebra.adjoin k (Set.range (fun j => ((tE j : R'E) : E))))
  ·
    have h1 : AlgebraicIndependent k ((constantCoeffAlgHom Q).comp ι ∘ tE) := by
      have : (constantCoeffAlgHom Q).comp ι ∘ tE = Q.sliceChart.transcendenceBasis := _root_.funext fun j => hcc j
      rw [this]; exact hCH.transcendenceBasis_algebraicIndependent
    have h2 : AlgebraicIndependent k tE := AlgebraicIndependent.of_comp _ h1
    exact h2.map' (f := R'E.val) Subtype.val_injective
  · rw [liftedChart_vars]
    exact isHenselizationAtOrigin_comp_equiv hhens (finVarsEquivLiftedChartVars Q)
  ·
    have h1 := hDv.trdeg_eq
    have h2 := hDH.trdeg_eq
    have h3 := hCH.trdeg_eq
    have h4 : ((n - 1 : ℕ) : Cardinal) = ((Q.sliceChart.r + D.numBoundary + Q.sliceChart.c + Q.sliceChart.d : ℕ) : Cardinal) := by
      rw [← h2]; push_cast at h3 ⊢; exact h3
    have h5 : n - 1 = Q.sliceChart.r + D.numBoundary + Q.sliceChart.c + Q.sliceChart.d := by exact_mod_cast h4
    show Algebra.trdeg k D.K = _
    rw [h1]
    show ((n : ℕ) : Cardinal) = (Q.sliceChart.r : Cardinal) + D.numBoundary + (Q.sliceChart.c + 1 : ℕ) + Q.sliceChart.d
    have h6 : n = Q.sliceChart.r + D.numBoundary + (Q.sliceChart.c + 1) + Q.sliceChart.d := by omega
    rw [h6]; push_cast; ring
  · show Q.sliceChart.r = _
    rw [← hΓ]; exact hCH.r_eq_finrank_divisibleValueGroup
  ·
    intro a ha ha1
    obtain ⟨Q0, hQ0, hQ0c, hQ0n⟩ := hC.residue_isAlgebraic a ha ha1
    have hCκR : ∀ z ∈ P.chart.κ, z ∈ R'E := fun z hz => hRle (hC.isHenselizationAtOrigin.1 z hz)
    have hres : ∀ z : E, ∃ c : E, c ∈ κ' ∧ (z ∈ P.chart.κ → ∀ (h : z ∈ R'E) (h' : c ∈ R'E),
        ¬ IsUnit ((⟨z, h⟩ : R'E) - ⟨c, h'⟩)) ∧ (z = 0 → c = 0) := by
      intro z
      by_cases hz0 : z = 0
      · exact ⟨0, zero_mem _, fun _ h h' => by
          have : (⟨z, h⟩ : R'E) - ⟨0, h'⟩ = 0 := Subtype.ext (by simp [hz0])
          rw [this]; exact not_isUnit_zero, fun _ => rfl⟩
      by_cases hz : z ∈ R'E
      · obtain ⟨c, hc, hcu⟩ := exists_residue_constant_of_isHenselizationAtOrigin hhens ⟨z, hz⟩
        exact ⟨c, c.2, fun _ h h' => hcu, fun h => absurd h hz0⟩
      · exact ⟨0, zero_mem _, fun hzκ => absurd (hCκR z hzκ) hz, fun h => absurd h hz0⟩
    choose red hredκ hredu hred0 using hres
    let M := Q0.natDegree + 1
    let Q1 : Polynomial E := ∑ i ∈ Finset.range M, Polynomial.monomial i (red (Q0.coeff i))
    have hQ1c : ∀ j, Q1.coeff j = red (Q0.coeff j) := by
      intro j
      rw [Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_monomial_apply]
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hb; simp [hb]
      · intro hj
        rw [if_pos rfl]
        have : Q0.coeff j = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by simp [M] at hj; omega)
        rw [this, hred0 0 rfl]
    have hQ1ne : Q1 ≠ 0 := by
      intro h
      obtain ⟨j, hj⟩ : ∃ j, Q0.coeff j ≠ 0 := by
        by_contra hc; push_neg at hc; exact hQ0 (Polynomial.ext hc)
      have := hQ1c j
      rw [h, Polynomial.coeff_zero] at this
      have hκz := hQ0c j
      have hzR := hCκR _ hκz
      have hu := hredu _ hκz hzR (by rw [← this]; exact zero_mem _)
      apply hu
      have e1 : (⟨Q0.coeff j, hzR⟩ : R'E) - ⟨red (Q0.coeff j), by rw [← this]; exact zero_mem _⟩ =
          ⟨Q0.coeff j, hzR⟩ := Subtype.ext (by simp [← this])
      rw [e1]
      refine IsUnit.of_mul_eq_one (b := ⟨(Q0.coeff j)⁻¹, hCκR _ (inv_mem hκz)⟩) (Subtype.ext ?_)
      simp [hj]
    have hQ1d : Q1.natDegree < M := by
      rw [Polynomial.natDegree_lt_iff_degree_lt hQ1ne, Polynomial.degree_lt_iff_coeff_zero]
      intro j hj
      rw [hQ1c, Polynomial.coeff_eq_zero_of_natDegree_lt (by simp [M] at hj; omega), hred0 0 rfl]
    refine ⟨Q1, hQ1ne, fun j => by rw [hQ1c]; exact hredκ _, ?_⟩
    · have hf0 : ∀ (C0 : RationalChart D) (i : ℕ), C0.epsExtended (0 : E) * a ^ i = 0 := by
        intro C0 i
        simp only [RationalChart.epsExtended, dif_pos (zero_mem C0.R)]
        have : (⟨0, zero_mem C0.R⟩ : C0.R) = 0 := rfl
        rw [this, _root_.map_zero, zero_mul]
      rw [Polynomial.sum_over_range' _ (hf0 _) M hQ1d]
      rw [Polynomial.sum_over_range' _ (hf0 P.chart) M (Nat.lt_succ_self _)] at hQ0n
      rw [← sub_add_cancel (∑ i ∈ Finset.range M, _) (∑ i ∈ Finset.range M, P.chart.epsExtended (Q0.coeff i) * a ^ i),
        ← Finset.sum_sub_distrib, add_comm]
      refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hQ0n (norm_sum_lt_one_of_ultrametric _ _ ?_))
      intro i _
      have hκz := hQ0c i
      have hzC : Q0.coeff i ∈ P.chart.R := hC.isHenselizationAtOrigin.1 _ hκz
      have hzR := hRle hzC
      have hrR : red (Q0.coeff i) ∈ R'E := hκR _ (hredκ _)
      have hu := hredu _ hκz hzR hrR
      have hε2 : P.chart.epsExtended (Q0.coeff i) = Q.extendedPoint (ι ⟨_, hzR⟩) := by
        simp only [RationalChart.epsExtended]
        rw [dif_pos hzC]
        exact (hεR ⟨_, hzC⟩ hzR).symm
      rw [hQ1c, ← sub_mul, norm_mul, hT1 _ hrR, hε2, ← _root_.map_sub, ← _root_.map_sub]
      have hlt : ‖Q.extendedPoint (ι (⟨red (Q0.coeff i), hrR⟩ - ⟨Q0.coeff i, hzR⟩))‖ < 1 := by
        refine (hεloc _).1 fun hu' => hu ?_
        have : (⟨Q0.coeff i, hzR⟩ : R'E) - ⟨red (Q0.coeff i), hrR⟩ =
            -((⟨red (Q0.coeff i), hrR⟩ : R'E) - ⟨Q0.coeff i, hzR⟩) := by ring
        rw [this]; exact hu'.neg
      have ha' : ‖a ^ i‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ha1
      calc _ ≤ ‖Q.extendedPoint (ι (⟨red (Q0.coeff i), hrR⟩ - ⟨Q0.coeff i, hzR⟩))‖ * 1 :=
            mul_le_mul_of_nonneg_left ha' (norm_nonneg _)
        _ < 1 := by rw [mul_one]; exact hlt
  ·
    intro z
    show ‖Q.extendedPoint (ι z)‖ ≤ 1
    set f := ι z
    have h1 : f - MvPowerSeries.C (MvPowerSeries.constantCoeff f) ∈ CodimOne.Local.powerSeriesMaximalIdeal (Option (ChartVars Q.sliceChart)) Q.sliceChart.κ := by
      rw [CodimOne.Local.mvPowerSeries_mem_maximalIdeal_iff, _root_.map_sub, MvPowerSeries.constantCoeff_C, sub_self]
    have h2 := (hεl _).2 h1
    have h3 : ‖Q.extendedPoint (MvPowerSeries.C (MvPowerSeries.constantCoeff f))‖ ≤ 1 := by
      rw [hεC]; exact hCH.norm_toAmbient_le_one _
    have : f = (f - MvPowerSeries.C (MvPowerSeries.constantCoeff f)) + MvPowerSeries.C (MvPowerSeries.constantCoeff f) := by
      ring
    rw [this, _root_.map_add]
    exact le_trans (IsUltrametricDist.norm_add_le_max _ _) (max_le h2.le h3)
  · intro a h
    show Q.extendedPoint (ι ⟨(a : E), h⟩) = _
    rw [hεR ⟨a, hC.A_subset_R a⟩ h]
    exact hC.toAmbient_A a _

end Chart

end

end Foliation.AllRanks.Local.Slicing
