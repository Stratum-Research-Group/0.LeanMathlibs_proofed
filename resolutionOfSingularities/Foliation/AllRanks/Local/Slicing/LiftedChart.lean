import Foliation.AllRanks.Local.Slicing.LiftedChartTransport

set_option linter.style.longLine false
set_option linter.unusedVariables false
set_option linter.style.haveILetI false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Curves.Local.Derivations Statement.RationalCharts Slicing Polynomial Cardinal

section

section Main

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]
variable {D : UniformizationData k Ω E} {P : SliceChoices D} (Q : SliceLiftChoices P)

theorem exists_liftedChart_of_regular_params (hN : CodimOne.ExternalFacts.AlgebraicPowerSeriesIsHenselization.{u}) (hE : IsAlgClosed E)
    (hβ : ∀ z : P.chart.R, Q.βb (Q.completionFlowMap (Q.completionMap z)) = Q.completionInclusion (Q.sliceCompletionMap (Q.ψ ⟨Q.sliceMap z, Q.sliceMap.mem_range_self z⟩)))
    (hcmp : IsCompletionMap P.chart Q.completionMap) (hcmpH : IsCompletionMap Q.sliceChart Q.sliceCompletionMap) (hincl : IsSliceCompletionInclusion Q.sliceChart Q.completionInclusion)
    (hepsh : P.IsContinuousPointExtension Q.completionMap Q.completedPoint) (hεβ : ∀ f, Q.extendedPoint (Q.βb f) = Q.completedPoint f)
    (hεloc : ∀ f, ‖Q.extendedPoint f‖ < 1 ↔ f ∈ CodimOne.Local.powerSeriesMaximalIdeal (Option (ChartVars Q.sliceChart)) Q.sliceChart.κ)
    (htrdeg : Algebra.trdeg k P.chart.R = ((Fintype.card (Option (ChartVars Q.sliceChart)) + Q.sliceChart.d : ℕ) : Cardinal))
    (htmem : ∀ j, Q.sliceChart.transcendenceBasis j ∈ Q.sliceChart.κ) (htind : AlgebraicIndependent k Q.sliceChart.transcendenceBasis)
    (hκfin : ∃ h : IntermediateField.adjoin k (Set.range Q.sliceChart.transcendenceBasis) ≤ Q.sliceChart.κ,
      FiniteDimensional (IntermediateField.adjoin k (Set.range Q.sliceChart.transcendenceBasis)) (IntermediateField.extendScalars h))
    (newF : Q.LiftedChartVars → Q.ExtendedFractionField) (ttF : Fin Q.sliceChart.d → Q.ExtendedFractionField)
    (zF : Q.LiftedChartVars → SliceCompletionWithVariable Q.sliceChart) (hzF : ∀ v, algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (zF v) = newF v)
    (hspan : Ideal.span (Set.range zF) = CodimOne.Local.powerSeriesMaximalIdeal (Option (ChartVars Q.sliceChart)) Q.sliceChart.κ)
    (tF : Fin Q.sliceChart.d → SliceCompletionWithVariable Q.sliceChart) (htF : ∀ j, algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (tF j) = ttF j)
    (htc : ∀ j, MvPowerSeries.constantCoeff (tF j) = ⟨Q.sliceChart.transcendenceBasis j, htmem j⟩)
    (hzalg : ∀ v, ∃ Pol : Polynomial P.chart.R, Pol.map (Q.βb.comp Q.completionMap) ≠ 0 ∧
      (Pol.map (Q.βb.comp Q.completionMap)).eval (zF v) = 0)
    (htalg : ∀ j, ∃ Pol : Polynomial P.chart.R, Pol.map (Q.βb.comp Q.completionMap) ≠ 0 ∧
      (Pol.map (Q.βb.comp Q.completionMap)).eval (tF j) = 0) :
    ∃ (κ' : IntermediateField k E) (R'E : Subalgebra k E) (ι : R'E →ₐ[k] SliceCompletionWithVariable Q.sliceChart) (yv : Q.LiftedChartVars → R'E)
      (tE : Fin Q.sliceChart.d → R'E), Q.IsLiftedChart newF ttF κ' R'E ι yv tE := by
  classical
  let f : P.chart.R →ₐ[k] SliceCompletionWithVariable Q.sliceChart :=
    { (Q.βb.comp Q.completionMap) with
      commutes' := fun c => by
        show Q.βb (Q.completionMap (algebraMap k P.chart.R c)) = _
        rw [completionMap_algebraMap hcmp, extendedCompletionMap_algebraMap Q hβ hcmp hcmpH hincl] }
  have hf : ∀ x, f x = Q.βb (Q.completionMap x) := fun _ => rfl
  let z : Option (ChartVars Q.sliceChart) → SliceCompletionWithVariable Q.sliceChart := fun v => zF (completionVarsEquivLiftedChartVars Q v)
  have hzrange : Set.range z = Set.range zF := (completionVarsEquivLiftedChartVars Q).surjective.range_comp zF
  have hspan' : Ideal.span (Set.range z) = CodimOne.Local.powerSeriesMaximalIdeal (Option (ChartVars Q.sliceChart)) Q.sliceChart.κ := by rw [hzrange, hspan]
  have hzm : ∀ v, z v ∈ CodimOne.Local.powerSeriesMaximalIdeal (Option (ChartVars Q.sliceChart)) Q.sliceChart.κ := fun v => by
    rw [← hspan']; exact Ideal.subset_span ⟨v, rfl⟩
  let tt' : Fin Q.sliceChart.d → Q.sliceChart.κ := fun j => ⟨Q.sliceChart.transcendenceBasis j, htmem j⟩
  have htc' : (fun j => MvPowerSeries.constantCoeff (tF j)) = tt' := _root_.funext htc
  have hind0 : AlgebraicIndependent k (fun j => MvPowerSeries.constantCoeff (tF j)) := by
    rw [htc']; exact AlgebraicIndependent.of_comp (IntermediateField.val Q.sliceChart.κ) htind
  have hfin0 : FiniteDimensional (IntermediateField.adjoin k (Set.range fun j => MvPowerSeries.constantCoeff (tF j)))
      Q.sliceChart.κ := by
    rw [htc']
    obtain ⟨h, hfd⟩ := hκfin
    exact finiteDimensional_of_finiteDimensional_adjoin_map tt' (IntermediateField.val Q.sliceChart.κ) Q.sliceChart.κ
      (fun m => ⟨fun hm => ⟨⟨m, hm⟩, rfl⟩, fun ⟨a, ha⟩ => ha ▸ a.2⟩) h hfd
  obtain ⟨hinj, R', hR'alg, hfR', ⟨κt, iκ, aκ, aκR, tower, tt, y, htt, hy, hind, hfin, hhens⟩, hdense, hloc, -,
      halgR⟩ :=
    CodimOne.Local.algebraicPowerSeriesChart_of_trdeg_eq hN k Q.sliceChart.κ P.chart.R (Option (ChartVars Q.sliceChart)) Q.sliceChart.d f z tF htrdeg hzm hspan' hind0 hfin0
      (fun v => hzalg (completionVarsEquivLiftedChartVars Q v)) (fun j => htalg j)

  let g : P.chart.R →ₐ[k] R' := f.codRestrict R' hfR'
  have hgv : ∀ x, ((g x : R') : SliceCompletionWithVariable Q.sliceChart) = f x := fun _ => rfl
  have hg_inj : Function.Injective g := fun a b h => hinj (congrArg Subtype.val h)
  have hmapg : ∀ p : Polynomial P.chart.R, (p.map (g : P.chart.R →+* R')).map (R'.val : R' →+* SliceCompletionWithVariable Q.sliceChart) =
      p.map (f : P.chart.R →+* SliceCompletionWithVariable Q.sliceChart) := fun p => by
    rw [Polynomial.map_map]; rfl
  obtain ⟨σA, hσinj, key⟩ := exists_injective_extension_to_isAlgClosed (k := k) (P.chart.R.val) Subtype.val_injective g hg_inj (fun t => by
    obtain ⟨p, hne, hev⟩ := halgR t t.2
    refine ⟨p, fun h0 => hne (by rw [← hmapg, h0, Polynomial.map_zero]), ?_⟩
    have h1 : ((Polynomial.eval t (p.map (g : P.chart.R →+* R')) : R') : SliceCompletionWithVariable Q.sliceChart) =
        Polynomial.eval (t : SliceCompletionWithVariable Q.sliceChart) ((p.map (g : P.chart.R →+* R')).map (R'.val : R' →+* SliceCompletionWithVariable Q.sliceChart)) := by
      conv_rhs => rw [Polynomial.eval_map]
      exact (Polynomial.hom_eval₂ (p.map (g : P.chart.R →+* R')) (RingHom.id _) (R'.val : R' →+* SliceCompletionWithVariable Q.sliceChart) t).trans
        (by rw [RingHom.comp_id]; rfl)
    apply Subtype.val_injective
    rw [h1, hmapg]; exact hev)
  have key' : ∀ x : P.chart.R, σA (g x) = (x : E) := key
  obtain ⟨hκ'R, h8, h9, h10⟩ := henselianChart_transport (completionVarsEquivLiftedChartVars Q) R' tt y hind hfin hhens σA hσinj
  let eqv : R' ≃ₐ[k] σA.range := AlgEquiv.ofInjective σA hσinj
  let ι : σA.range →ₐ[k] SliceCompletionWithVariable Q.sliceChart := (R'.val).comp eqv.symm.toAlgHom
  have hιe : ∀ w, ι (eqv w) = (w : SliceCompletionWithVariable Q.sliceChart) := fun w => by
    show ((eqv.symm (eqv w) : R') : SliceCompletionWithVariable Q.sliceChart) = _
    rw [AlgEquiv.symm_apply_apply]
  let yv : Q.LiftedChartVars → σA.range := fun w => eqv (y ((completionVarsEquivLiftedChartVars Q).symm w))
  let tE : Fin Q.sliceChart.d → σA.range := fun j => eqv (algebraMap κt R' (tt j))
  have hιR : ∀ (x : P.chart.R) (h : (x : E) ∈ σA.range), ι ⟨x, h⟩ = Q.βb (Q.completionMap x) := fun x h => by
    rw [show (⟨(x : E), h⟩ : σA.range) = eqv (g x) from Subtype.ext (key' x).symm, hιe, hgv, hf]
  have h4 : ∀ v, ι (yv v) = zF v := fun v => by
    show ι (eqv _) = _
    rw [hιe, hy]
    show zF (completionVarsEquivLiftedChartVars Q ((completionVarsEquivLiftedChartVars Q).symm v)) = _
    rw [Equiv.apply_symm_apply]
  have h5 : ∀ j, ι (tE j) = tF j := fun j => by
    show ι (eqv _) = _
    rw [hιe, htt]
  refine ⟨(σA.comp (IsScalarTower.toAlgHom k κt R')).fieldRange, σA.range, ι, yv, tE, ?_, ?_, hιR, ?_, ?_, ?_,
    hκ'R, h8, h9, h10, ?_, ?_, ?_⟩
  · exact fun x hx => (AlgHom.mem_range σA).2 ⟨g ⟨x, hx⟩, key' ⟨x, hx⟩⟩
  · show Function.Injective (fun w => ((eqv.symm w : R') : SliceCompletionWithVariable Q.sliceChart))
    exact Subtype.val_injective.comp eqv.symm.injective
  · intro v; rw [h4, hzF]
  · intro j; rw [h5, htF]
  · intro r
    have hs : (Set.range fun j => ι (tE j)) ∪ (Set.range fun v => ι (yv v)) = Set.range tF ∪ Set.range z := by
      rw [hzrange, show (fun j => ι (tE j)) = tF from _root_.funext h5, show (fun v => ι (yv v)) = zF from _root_.funext h4]
    rw [hs, ← hR'alg]
    constructor
    · rintro ⟨w, rfl⟩; exact (eqv.symm w).2
    · intro hr; exact ⟨eqv ⟨r, hr⟩, by rw [hιe]⟩
  · intro gg M
    obtain ⟨r, hr, h⟩ := hdense gg M
    exact ⟨eqv ⟨r, hr⟩, by rw [hιe]; exact h⟩
  · intro w
    obtain ⟨w0, rfl⟩ : ∃ w0, eqv w0 = w := ⟨eqv.symm w, eqv.apply_symm_apply w⟩
    have hiu : IsUnit (eqv w0) ↔ IsUnit w0 := MulEquiv.isUnit_map eqv.toMulEquiv
    rw [hιe, hεloc, hiu]
    constructor
    · exact hloc w0
    · intro hm hu
      have hu' : IsUnit (w0 : SliceCompletionWithVariable Q.sliceChart) := hu.map R'.val
      have h1 : (1 : SliceCompletionWithVariable Q.sliceChart) ∈ CodimOne.Local.powerSeriesMaximalIdeal (Option (ChartVars Q.sliceChart)) Q.sliceChart.κ := by
        obtain ⟨u, hu2⟩ := hu'
        have := Ideal.mul_mem_left _ (↑u⁻¹ : SliceCompletionWithVariable Q.sliceChart) hm
        rwa [← hu2, Units.inv_mul] at this
      rw [CodimOne.Local.mvPowerSeries_mem_maximalIdeal_iff, _root_.map_one] at h1
      exact one_ne_zero h1
  · intro x h
    rw [hιR, hεβ, hepsh.1]

end Main

section Tr

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E}

theorem trdeg_ambient_eq {n ρ : ℕ} (hv : D.IsValidWithoutDensity n ρ) : Algebra.trdeg k E = n := by
  haveI : Algebra.IsAlgebraic D.K E := hv.isAlgebraic
  have h2 : Algebra.trdeg D.K E = 0 := (trdeg_eq_zero_iff).2 inferInstance
  have h3 := trdeg_add_eq k D.K (A := E)
  rw [h2, add_zero, hv.trdeg_eq] at h3
  exact h3.symm

theorem trdeg_affineRing_eq {n ρ : ℕ} (hv : D.IsValidWithoutDensity n ρ) : Algebra.trdeg k D.A = n := by
  let f : D.A →+* D.K :=
    { toFun := fun a => ⟨a, hv.A_subset_K a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  letI := f.toAlgebra
  haveI : FaithfulSMul D.A D.K := (faithfulSMul_iff_algebraMap_injective _ _).2 (fun a b h =>
    Subtype.ext (congrArg (fun x : D.K => (x : E)) h))
  haveI : IsFractionRing D.A D.K := IsFractionRing.of_field _ _ (fun z => by
    obtain ⟨a, ha, b, hb, -, hz⟩ := hv.K_eq_fractions z z.2
    refine ⟨⟨a, ha⟩, ⟨b, hb⟩, Subtype.ext ?_⟩
    rw [IntermediateField.coe_div]
    exact hz)
  haveI : IsScalarTower k D.A D.K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.IsAlgebraic D.A D.K := IsLocalization.isAlgebraic D.K (nonZeroDivisors D.A)
  have h2 : Algebra.trdeg D.A D.K = 0 := (trdeg_eq_zero_iff).2 inferInstance
  have h3 := trdeg_add_eq k D.A (A := D.K)
  rw [h2, add_zero, hv.trdeg_eq] at h3
  exact h3

theorem trdeg_subalgebra_eq_of_affine_le {n ρ : ℕ} (hv : D.IsValidWithoutDensity n ρ) (R : Subalgebra k E) (hA : ∀ a : D.A, (a : E) ∈ R) :
    Algebra.trdeg k R = n := by
  apply le_antisymm
  · rw [← trdeg_ambient_eq hv]
    exact trdeg_le_of_injective R.val Subtype.val_injective
  · rw [← trdeg_affineRing_eq hv]
    exact trdeg_le_of_injective (Subalgebra.inclusion (fun x hx => hA ⟨x, hx⟩))
      (Subalgebra.inclusion_injective _)

end Tr

section Wrap

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]
variable {D : UniformizationData k Ω E} {P : SliceChoices D} (Q : SliceLiftChoices P)

theorem exists_liftedChart_of_isAdmissible (hN : CodimOne.ExternalFacts.AlgebraicPowerSeriesIsHenselization.{u}) {n ρ : ℕ} (hQ : Q.IsAdmissible n ρ)
    (newF : Q.LiftedChartVars → Q.ExtendedFractionField) (ttF : Fin Q.sliceChart.d → Q.ExtendedFractionField)
    (zF : Q.LiftedChartVars → SliceCompletionWithVariable Q.sliceChart) (hzF : ∀ v, algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (zF v) = newF v)
    (hspan : Ideal.span (Set.range zF) = CodimOne.Local.powerSeriesMaximalIdeal (Option (ChartVars Q.sliceChart)) Q.sliceChart.κ)
    (tF : Fin Q.sliceChart.d → SliceCompletionWithVariable Q.sliceChart) (htF : ∀ j, algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (tF j) = ttF j)
    (htc : ∀ j, ∃ h : Q.sliceChart.transcendenceBasis j ∈ Q.sliceChart.κ, MvPowerSeries.constantCoeff (tF j) = ⟨Q.sliceChart.transcendenceBasis j, h⟩)
    (hzalg : ∀ v, ∃ Pol : Polynomial P.chart.R, Pol.map (Q.βb.comp Q.completionMap) ≠ 0 ∧
      (Pol.map (Q.βb.comp Q.completionMap)).eval (zF v) = 0)
    (htalg : ∀ j, ∃ Pol : Polynomial P.chart.R, Pol.map (Q.βb.comp Q.completionMap) ≠ 0 ∧
      (Pol.map (Q.βb.comp Q.completionMap)).eval (tF j) = 0) :
    ∃ (κ' : IntermediateField k E) (R'E : Subalgebra k E) (ι : R'E →ₐ[k] SliceCompletionWithVariable Q.sliceChart) (yv : Q.LiftedChartVars → R'E)
      (tE : Fin Q.sliceChart.d → R'E), Q.IsLiftedChart newF ttF κ' R'E ι yv tE := by
  obtain ⟨hP, -, -, hcmp, -, -, hepsh, -, -, hvH, -, hrat, -, -, -, -, -, -, -, -, -, -, -, hcmpH, hincl, -, hβ, -, -,
    -, -, hεloc, hεβ, -⟩ := hQ
  obtain ⟨hS, -⟩ := hP
  have hCH := hrat.1
  have htmem : ∀ j, Q.sliceChart.transcendenceBasis j ∈ Q.sliceChart.κ := hCH.transcendenceBasis_mem
  have htc' : ∀ j, MvPowerSeries.constantCoeff (tF j) = ⟨Q.sliceChart.transcendenceBasis j, htmem j⟩ := fun j => by
    obtain ⟨h, e⟩ := htc j; exact e
  have hn : Algebra.trdeg k P.chart.R = n := trdeg_subalgebra_eq_of_affine_le hS.satisfiesConditionsWithoutDensity P.chart.R hS.isOfRationalType.1.A_subset_R
  have hdim : (((n - 1 : ℕ)) : Cardinal) = ((Q.sliceChart.r + D.numBoundary + Q.sliceChart.c + Q.sliceChart.d : ℕ) : Cardinal) := by
    rw [← hvH.trdeg_eq, hCH.trdeg_eq]
    push_cast
    rfl
  have hdim' : n - 1 = Q.sliceChart.r + D.numBoundary + Q.sliceChart.c + Q.sliceChart.d := Nat.cast_injective hdim
  have hn2 := hS.two_le_dim
  have htrdeg : Algebra.trdeg k P.chart.R = ((Fintype.card (Option (ChartVars Q.sliceChart)) + Q.sliceChart.d : ℕ) : Cardinal) := by
    rw [hn]
    congr 1
    have hr' : (P.sliceData Q.sliceMap Q.slicePrime (fun i => Q.sliceBoundary i ^ P.gradingExponent) Q.sliceBoundary Q.ρH Q.sliceMonomials Q.slicePositives ∅).numBoundary = D.numBoundary := rfl
    simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_fin]
    omega
  exact exists_liftedChart_of_regular_params Q hN hS.satisfiesConditionsWithoutDensity.isAlgClosed hβ hcmp hcmpH hincl hepsh hεβ hεloc htrdeg htmem hCH.transcendenceBasis_algebraicIndependent hCH.κ_fin
    newF ttF zF hzF hspan tF htF htc' hzalg htalg

end Wrap

open IsLocalRing Curves.Local.Derivations Statement.RationalCharts Slicing

theorem algebraMap_units_zpow {Rb Fb : Type*} [CommRing Rb] [Field Fb] [Algebra Rb Fb] (u : Rbˣ) (z : ℤ) :
    algebraMap Rb Fb (↑(u ^ z)) = (algebraMap Rb Fb ↑u) ^ z := by
  let φu : Rbˣ →* Fbˣ := Units.map (algebraMap Rb Fb : Rb →* Fb)
  calc algebraMap Rb Fb (↑(u ^ z)) = ↑(φu (u ^ z)) := rfl
    _ = ↑((φu u) ^ z) := by rw [map_zpow]
    _ = (↑(φu u)) ^ z := Units.val_zpow_eq_zpow_val _ _
    _ = (algebraMap Rb Fb ↑u) ^ z := rfl

theorem laurent_div_one_add_eq_unit_mul {Rb Fb : Type*} [CommRing Rb] [IsDomain Rb] [Field Fb] [Algebra Rb Fb]
    [IsFractionRing Rb Fb] {r : ℕ} (xb s : Fin r → Rb) (hxb : ∀ j, xb j ≠ 0) (hs : ∀ j, IsUnit (1 + s j))
    (b : Fin r → ℤ) (X : Rb) :
    ∃ w : Rb, IsUnit w ∧ algebraMap Rb Fb X * (∏ j, algebraMap Rb Fb (xb j) ^ b j) /
      ∏ j, algebraMap Rb Fb (xb j * (1 + s j)) ^ b j = algebraMap Rb Fb (w * X) := by
  let U : Fin r → Rbˣ := fun j => (hs j).unit
  refine ⟨↑(∏ j, (U j) ^ (-b j)), Units.isUnit _, ?_⟩
  have hinj := IsFractionRing.injective Rb Fb
  have ha : ∀ j, algebraMap Rb Fb (xb j) ≠ 0 := fun j h => hxb j (hinj (h.trans (_root_.map_zero _).symm))
  have hu : ∀ j, algebraMap Rb Fb (1 + s j) ≠ 0 := fun j h =>
    (hs j).ne_zero (hinj (h.trans (_root_.map_zero _).symm))
  rw [_root_.map_mul, Units.coe_prod, _root_.map_prod]
  simp only [algebraMap_units_zpow]
  simp only [U, IsUnit.unit_spec, _root_.map_mul, mul_zpow, Finset.prod_mul_distrib, zpow_neg, Finset.prod_inv_distrib]
  have hA : ∏ j, algebraMap Rb Fb (xb j) ^ b j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (ha j)
  have hB : ∏ j, algebraMap Rb Fb (1 + s j) ^ b j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (hu j)
  field_simp

section Clauses

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E} {P : SliceChoices D} (Q : SliceLiftChoices P)

theorem sliceBoundaryInCompletion_eq_X (hcmpH : IsCompletionMap Q.sliceChart Q.sliceCompletionMap) (hincl : IsSliceCompletionInclusion Q.sliceChart Q.completionInclusion) (j : Fin Q.sliceChart.r) :
    Q.sliceBoundaryInCompletion j = MvPowerSeries.X (some (.inl j)) := by
  show Q.completionInclusion (Q.sliceCompletionMap (Q.sliceChart.monomialParam j)) = _
  rw [show Q.sliceChart.monomialParam j = Q.sliceChart.vars (.inl j) from rfl, hcmpH.2, hincl.1]

theorem sliceBoundaryInCompletion_ne_zero (hcmpH : IsCompletionMap Q.sliceChart Q.sliceCompletionMap) (hincl : IsSliceCompletionInclusion Q.sliceChart Q.completionInclusion) (j : Fin Q.sliceChart.r) : Q.sliceBoundaryInCompletion j ≠ 0 := by
  rw [sliceBoundaryInCompletion_eq_X Q hcmpH hincl]
  intro h
  have := congrArg (MvPowerSeries.coeff (Finsupp.single (some (.inl j) : Option (ChartVars Q.sliceChart)) 1)) h
  rw [MvPowerSeries.coeff_X, if_pos rfl, _root_.map_zero] at this
  exact one_ne_zero this

theorem isUnit_one_add_of_isBoundarySmall (hcmpH : IsCompletionMap Q.sliceChart Q.sliceCompletionMap) (hincl : IsSliceCompletionInclusion Q.sliceChart Q.completionInclusion) {m : ℕ} (hm : 1 ≤ m) {s : SliceCompletionWithVariable Q.sliceChart}
    (hs : Q.IsBoundarySmall m s) (j : Fin Q.sliceChart.r) : IsUnit (1 + s) := by
  have h1 : s ∈ Ideal.span {Q.boundaryProduct} := Ideal.pow_le_self (by omega) hs
  have hPP : Q.boundaryProduct ∈ CodimOne.Local.powerSeriesMaximalIdeal (Option (ChartVars Q.sliceChart)) Q.sliceChart.κ := by
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem Q.sliceBoundaryInCompletion (Finset.mem_univ j)
    show ∏ i, Q.sliceBoundaryInCompletion i ∈ _
    rw [hc, sliceBoundaryInCompletion_eq_X Q hcmpH hincl]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨_, rfl⟩)
  have h2 : s ∈ CodimOne.Local.powerSeriesMaximalIdeal (Option (ChartVars Q.sliceChart)) Q.sliceChart.κ :=
    (Ideal.span_le.2 (Set.singleton_subset_iff.2 hPP)) h1
  rw [CodimOne.Local.mvPowerSeries_mem_maximalIdeal_iff] at h2
  rw [MvPowerSeries.isUnit_iff_constantCoeff, _root_.map_add, _root_.map_one, h2, add_zero]
  exact isUnit_one

theorem laurent_div_liftedBoundaryParams_eq_unit_mul (hcmpH : IsCompletionMap Q.sliceChart Q.sliceCompletionMap) (hincl : IsSliceCompletionInclusion Q.sliceChart Q.completionInclusion) {m : ℕ} (hm : 1 ≤ m)
    {xt xtt : Fin Q.sliceChart.r → Q.ExtendedFractionField} (hx : Q.IsLiftedBoundaryParams xt m xtt) (b : Fin Q.sliceChart.r → ℤ) (X : SliceCompletionWithVariable Q.sliceChart) :
    ∃ w : SliceCompletionWithVariable Q.sliceChart, IsUnit w ∧ algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField X * Q.completionLaurentMonomial b / ∏ j, xtt j ^ b j =
      algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (w * X) := by
  choose s hs hxe using fun i => (hx i).2
  have hxtt : (∏ j, xtt j ^ b j) = ∏ j, algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.sliceBoundaryInCompletion j * (1 + s j)) ^ b j := by
    simp only [hxe]
  rw [hxtt]
  exact laurent_div_one_add_eq_unit_mul Q.sliceBoundaryInCompletion s (sliceBoundaryInCompletion_ne_zero Q hcmpH hincl) (fun j => isUnit_one_add_of_isBoundarySmall Q hcmpH hincl hm (hs j) j) b X

theorem isLiftedParameters_boundary_and_homogeneous_clauses (hcmpH : IsCompletionMap Q.sliceChart Q.sliceCompletionMap) (hincl : IsSliceCompletionInclusion Q.sliceChart Q.completionInclusion) {N m D0 : ℕ} (hm : 1 ≤ m)
    (hD : D0 ≤ m) {xf xg : Fin Q.sliceChart.r → E} {tf tg : Fin Q.sliceChart.d → E} {al' : Fin Q.sliceChart.c → Fin D.numBoundary → ℤ}
    {yf yg : Fin Q.sliceChart.c → E} {fl gl : (p : Fin Q.sliceChart.c) → Fin (Q.sliceChart.numCenterParams p) → E} {xt xtt : Fin Q.sliceChart.r → Q.ExtendedFractionField}
    {ttF : Fin Q.sliceChart.d → Q.ExtendedFractionField} {yt atF : Fin Q.sliceChart.c → Q.ExtendedFractionField} {newF : Q.LiftedChartVars → Q.ExtendedFractionField}
    (hnp : Q.IsLiftedParameters N m xf xg tf tg al' yf yg fl gl xt xtt ttF yt atF newF) :
    (∀ i, ∃ w : SliceCompletionWithVariable Q.sliceChart, IsUnit w ∧
      newF (.inr (.inl i)) = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (w * Q.completionInclusion (Q.sliceCompletionMap (Q.sliceChart.boundaryParam i)))) ∧
    (∀ p, Q.sliceChart.center p = 0 → ∃ w s : SliceCompletionWithVariable Q.sliceChart, IsUnit w ∧ Q.IsBoundarySmall (m - D0) s ∧
      newF (.inr (.inr (some p))) = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (w * (Q.completionInclusion (Q.sliceCompletionMap (Q.sliceChart.u p)) + s))) ∧
    ∃ w : SliceCompletionWithVariable Q.sliceChart, IsUnit w ∧ newF (.inr (.inr none)) = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (w * MvPowerSeries.X none) := by
  obtain ⟨-, -, hxtt, -, hsg, -, hz, hu1⟩ := hnp
  refine ⟨fun i => ?_, fun p hp => ?_, ?_⟩
  · obtain ⟨bσ, w, hw, x, -, hx, hnew⟩ := hsg i
    obtain ⟨w2, hw2, he⟩ := laurent_div_liftedBoundaryParams_eq_unit_mul Q hcmpH hincl hm hxtt bσ (w * Q.completionInclusion (Q.sliceCompletionMap (Q.sliceChart.boundaryParam i)))
    refine ⟨w2 * w, hw2.mul hw, ?_⟩
    rw [hnew, hx, he, mul_assoc]
  · obtain ⟨-, -, bL, w, s, hw, hs, hyt, hnew⟩ := hz p hp
    obtain ⟨w2, hw2, he⟩ := laurent_div_liftedBoundaryParams_eq_unit_mul Q hcmpH hincl hm hxtt bL (w * (Q.completionInclusion (Q.sliceCompletionMap (Q.sliceChart.u p)) + s))
    refine ⟨w2 * w, s, hw2.mul hw, Ideal.pow_le_pow_right (Nat.sub_le m D0) hs, ?_⟩
    rw [hnew, hyt, mul_assoc w2 w, ← he, _root_.map_mul]
    ring
  · obtain ⟨b1, w, hw, x, -, hx, hnew⟩ := hu1
    obtain ⟨w2, hw2, he⟩ := laurent_div_liftedBoundaryParams_eq_unit_mul Q hcmpH hincl hm hxtt b1 (w * MvPowerSeries.X none)
    refine ⟨w2 * w, hw2.mul hw, ?_⟩
    rw [hnew, hx, mul_assoc w2, ← he, _root_.map_mul]
    ring

end Clauses

end

end Foliation.AllRanks.Local.Slicing
