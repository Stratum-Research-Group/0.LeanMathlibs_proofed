import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.PolydiscInvariance.VariableScaling
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.ScaledDirectionDictionary
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι : Type}

noncomputable abbrev ofMvPolynomial : MvPolynomial ι K' →+* FractionRing (MvPolynomial ι K') := algebraMap _ _

noncomputable def constRatFunc : K' →+* FractionRing (MvPolynomial ι K') := ofMvPolynomial.comp MvPolynomial.C

noncomputable def fractionX (b : ι) : FractionRing (MvPolynomial ι K') := ofMvPolynomial (MvPolynomial.X b)

theorem ofMvPolynomial_injective : Function.Injective (ofMvPolynomial (ι := ι) (K' := K')) :=
  IsFractionRing.injective (MvPolynomial ι K') _

theorem ofMvPolynomial_C (x : K') : ofMvPolynomial (ι := ι) (MvPolynomial.C x) = constRatFunc x := rfl

theorem constRatFunc_algebraMap (r : k) : constRatFunc (ι := ι) (algebraMap k K' r) = algebraMap k (FractionRing (MvPolynomial ι K')) r := by
  rw [IsScalarTower.algebraMap_apply k (MvPolynomial ι K') (FractionRing (MvPolynomial ι K')),
    MvPolynomial.algebraMap_apply]; rfl

theorem fractionX_ne_zero (b : ι) : fractionX (K' := K') b ≠ 0 := by
  rw [fractionX, ← map_zero (ofMvPolynomial (ι := ι) (K' := K'))]
  exact fun h => MvPolynomial.X_ne_zero b (ofMvPolynomial_injective h)

noncomputable def laurentMonomial [Fintype ι] (n : ι → ℤ) : FractionRing (MvPolynomial ι K') := ∏ b, fractionX b ^ n b

theorem laurentMonomial_ne_zero [Fintype ι] (n : ι → ℤ) : laurentMonomial (K' := K') n ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun b _ => zpow_ne_zero _ (fractionX_ne_zero b)

noncomputable def mapScaleVariables {F : IntermediateField k K'} (μ : ι → K') (P : MvPolynomial ι F) : MvPolynomial ι K' :=
  ∑ c ∈ P.support, MvPolynomial.monomial c (((P.coeff c : F) : K') * c.prod fun b e => μ b ^ e)

theorem coeff_mapScaleVariables {F : IntermediateField k K'} (μ : ι → K') (P : MvPolynomial ι F) (c : ι →₀ ℕ) :
    (mapScaleVariables μ P).coeff c = ((P.coeff c : F) : K') * c.prod fun b e => μ b ^ e := by
  classical
  unfold mapScaleVariables
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp h]; simp

theorem exists_scaling_algHom_of_isPureTranscendental (i : K →ₐ[k] K') (μ : ι → K') (hV : IsPureTranscendentalExtension i μ) :
    ∃ σ : K' →ₐ[k] FractionRing (MvPolynomial ι K'), (∀ x ∈ i.fieldRange, σ x = constRatFunc (ι := ι) x) ∧
      (∀ b, σ (μ b) = fractionX b * constRatFunc (ι := ι) (μ b)) ∧ ∀ P : MvPolynomial ι i.fieldRange,
        σ (MvPolynomial.aeval μ P) = ofMvPolynomial (mapScaleVariables μ P) := by
  classical
  set F := i.fieldRange
  have hinj : Function.Injective (MvPolynomial.aeval μ : MvPolynomial ι F →ₐ[F] K') :=
    algebraicIndependent_iff_injective_aeval.mp hV.1
  let _ : Algebra (MvPolynomial ι F) K' := (MvPolynomial.aeval μ).toRingHom.toAlgebra
  have : FaithfulSMul (MvPolynomial ι F) K' :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  have : IsFractionRing (MvPolynomial ι F) K' := IsFractionRing.of_field _ K' fun z => by
    obtain ⟨P, Q, rfl⟩ := exists_eq_aeval_div_aeval i μ hV z; exact ⟨P, Q, rfl⟩
  let σ₀ : MvPolynomial ι F →+* FractionRing (MvPolynomial ι K') :=
    MvPolynomial.eval₂Hom ((constRatFunc).comp (algebraMap F K')) fun b => fractionX b * constRatFunc (μ b)
  have hσ₀ : ∀ P, σ₀ P = ofMvPolynomial (mapScaleVariables μ P) := by
    intro P
    conv_lhs => rw [P.as_sum]
    rw [map_sum, mapScaleVariables, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [MvPolynomial.eval₂Hom_monomial, MvPolynomial.monomial_eq, map_mul, ofMvPolynomial_C, map_mul,
      map_finsuppProd, map_finsuppProd]
    simp only [RingHom.coe_comp, Function.comp_apply, map_pow, mul_pow, Finsupp.prod_mul, fractionX,
      IntermediateField.algebraMap_apply]
    ring
  have hμc : ∀ c : ι →₀ ℕ, (c.prod fun b e => μ b ^ e) ≠ 0 :=
    fun c => Finsupp.prod_ne_zero_iff.mpr fun b _ => pow_ne_zero _ (hV.1.ne_zero b)
  have hinj₀ : Function.Injective σ₀ := by
    rw [injective_iff_map_eq_zero]
    intro P hP
    rw [hσ₀, ← map_zero (ofMvPolynomial (ι := ι) (K' := K'))] at hP
    have h0 := ofMvPolynomial_injective hP
    ext c
    have := congrArg (fun G => MvPolynomial.coeff c G) h0
    simp only [coeff_mapScaleVariables, MvPolynomial.coeff_zero_apply] at this
    have := (mul_eq_zero.mp this).resolve_right (hμc c)
    simpa using this
  let σ₁ : K' →+* FractionRing (MvPolynomial ι K') := IsFractionRing.lift hinj₀
  have h1 : ∀ P, σ₁ (MvPolynomial.aeval μ P) = σ₀ P := fun P => IsFractionRing.lift_algebraMap hinj₀ P
  have hF : ∀ x ∈ F, σ₁ x = constRatFunc x := by
    intro x hx
    have := h1 (MvPolynomial.C ⟨x, hx⟩)
    simpa [σ₀] using this
  refine ⟨{ σ₁ with commutes' := fun r => ?_ }, hF, fun b => ?_, fun P => ?_⟩
  · show σ₁ _ = _
    rw [hF _ (by rw [← i.commutes r]; exact AlgHom.mem_fieldRange.mpr ⟨_, rfl⟩)]
    exact constRatFunc_algebraMap r
  · show σ₁ _ = _
    have := h1 (MvPolynomial.X b)
    simpa [σ₀] using this
  · show σ₁ _ = _
    rw [h1, hσ₀]

theorem mem_fieldRange_of_scaling_eq_constRatFunc (i : K →ₐ[k] K') (μ : ι → K') (hV : IsPureTranscendentalExtension i μ) (σ : K' →ₐ[k] FractionRing (MvPolynomial ι K'))
    (hσ : ∀ P : MvPolynomial ι i.fieldRange, σ (MvPolynomial.aeval μ P) = ofMvPolynomial (mapScaleVariables μ P))
    (z : K') (h : σ z = constRatFunc (ι := ι) z) : z ∈ i.fieldRange := by
  obtain ⟨P, Q, rfl⟩ := exists_eq_aeval_div_aeval i μ hV z
  by_cases hQ : MvPolynomial.aeval μ Q = 0
  · rw [hQ, div_zero]; exact zero_mem _
  have hQ0 : Q ≠ 0 := by rintro rfl; exact hQ (map_zero _)
  have hσQ : σ (MvPolynomial.aeval μ Q) ≠ 0 := (map_ne_zero σ).mpr hQ
  have hcQ : constRatFunc (ι := ι) (MvPolynomial.aeval μ Q) ≠ 0 := (map_ne_zero _).mpr hQ
  rw [map_div₀, map_div₀, div_eq_div_iff hσQ hcQ, hσ, hσ, ← ofMvPolynomial_C, ← ofMvPolynomial_C, ← map_mul, ← map_mul] at h
  have h' := ofMvPolynomial_injective h
  rw [mul_comm] at h'
  obtain ⟨c, hc⟩ := MvPolynomial.ne_zero_iff.mp hQ0
  have e := congrArg (fun G => MvPolynomial.coeff c G) h'
  simp only [MvPolynomial.coeff_C_mul, coeff_mapScaleVariables] at e
  have hm : (c.prod fun b e => μ b ^ e) ≠ 0 :=
    Finsupp.prod_ne_zero_iff.mpr fun b _ => pow_ne_zero _ (hV.1.ne_zero b)
  have hc' : ((Q.coeff c : i.fieldRange) : K') ≠ 0 := by exact_mod_cast hc
  have : MvPolynomial.aeval μ P / MvPolynomial.aeval μ Q =
      ((P.coeff c : i.fieldRange) : K') / ((Q.coeff c : i.fieldRange) : K') := by
    rw [div_eq_div_iff hQ hc']
    apply mul_right_cancel₀ hm
    linear_combination -e
  rw [this]; exact div_mem (P.coeff c).2 (Q.coeff c).2

theorem rescale_C {K : Type u} [Field K] {σ : Type} (a : σ → K) (x : K) : rescale a (C x) = C x := by
  classical
  ext n
  rw [coeff_rescale, coeff_C]
  split_ifs with h
  · subst h; simp
  · rw [mul_zero]

theorem rescale_X_unit {K : Type u} [Field K] (a : Unit → K) : rescale a (X () : MvPowerSeries Unit K) = C (a ()) * X () := by
  classical
  refine MvPowerSeries.ext fun n => ?_
  rw [coeff_rescale, coeff_C_mul, coeff_X]
  split_ifs with h
  · subst h; simp
  · rw [mul_zero, mul_zero]

theorem finsupp_prod_pow_eq_pow_degree {K : Type u} [Field K] (c : K) (a : Unit →₀ ℕ) :
    (a.prod fun _ m => c ^ m) = c ^ Finsupp.degree a := by
  rw [Finsupp.prod_pow, Finsupp.degree_eq_sum, Fintype.prod_unique, Fintype.sum_unique]

theorem exists_isDeformation_extend_fractionRing (α : SeriesAlgHom k K' Unit) (hα : IsDeformation α) :
    ∃ αT : FractionRing (MvPolynomial ι K') →ₐ[k] MvPowerSeries Unit (FractionRing (MvPolynomial ι K')),
      (∀ f, αT (constRatFunc f) = MvPowerSeries.map (constRatFunc (ι := ι)) (α f)) ∧
      (∀ b, αT (fractionX b) = C (fractionX b)) ∧ IsDeformation αT := by
  let α₀ : MvPolynomial ι K' →+* MvPowerSeries Unit (FractionRing (MvPolynomial ι K')) :=
    MvPolynomial.eval₂Hom ((MvPowerSeries.map (constRatFunc (ι := ι))).comp α.toRingHom) fun b => C (fractionX b)
  have hcc : (constantCoeff : MvPowerSeries Unit (FractionRing (MvPolynomial ι K')) →+*
      FractionRing (MvPolynomial ι K')).comp α₀ = ofMvPolynomial := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simp only [RingHom.coe_comp, Function.comp_apply, α₀, MvPolynomial.eval₂Hom_C,
        MvPowerSeries.constantCoeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hα x, ofMvPolynomial_C]
    · intro b
      simp only [RingHom.coe_comp, Function.comp_apply, α₀, MvPolynomial.eval₂Hom_X', constantCoeff_C, fractionX]
  have hcc' : ∀ p, constantCoeff (α₀ p) = ofMvPolynomial p := fun p => RingHom.congr_fun hcc p
  have hu : ∀ y : nonZeroDivisors (MvPolynomial ι K'), IsUnit (α₀ y) := by
    intro y
    rw [MvPowerSeries.isUnit_iff_constantCoeff, hcc']
    refine isUnit_iff_ne_zero.mpr ?_
    rw [← map_zero (ofMvPolynomial (ι := ι) (K' := K'))]
    exact fun h => nonZeroDivisors.coe_ne_zero y (ofMvPolynomial_injective h)
  let αR : FractionRing (MvPolynomial ι K') →+* MvPowerSeries Unit (FractionRing (MvPolynomial ι K')) :=
    IsLocalization.lift (M := nonZeroDivisors (MvPolynomial ι K')) hu
  have hαR : ∀ p, αR (ofMvPolynomial p) = α₀ p := fun p => IsLocalization.lift_eq hu p
  have hαc : ∀ f, αR (constRatFunc f) = MvPowerSeries.map (constRatFunc (ι := ι)) (α f) := by
    intro f
    rw [← ofMvPolynomial_C, hαR]
    simp [α₀]
  refine ⟨{ αR with commutes' := fun r => ?_ }, hαc, fun b => ?_, fun x => ?_⟩
  · show αR _ = _
    rw [← constRatFunc_algebraMap, hαc, AlgHom.commutes, MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply,
      MvPowerSeries.map_C, constRatFunc_algebraMap]
  · show αR _ = _
    rw [fractionX, hαR]
    simp [α₀, fractionX]
  · show constantCoeff (αR x) = x
    have : (constantCoeff : MvPowerSeries Unit (FractionRing (MvPolynomial ι K')) →+*
        FractionRing (MvPolynomial ι K')).comp αR = RingHom.id _ := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial ι K'))
      ext p
      · simp only [RingHom.coe_comp, Function.comp_apply, RingHom.id_apply]
        exact (congrArg _ (hαR _)).trans (hcc' _)
      · simp only [RingHom.coe_comp, Function.comp_apply, RingHom.id_apply]
        exact (congrArg _ (hαR _)).trans (hcc' _)
    exact RingHom.congr_fun this x

end

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι : Type} [Fintype ι]

theorem map_zpow_eq_C_of_eq_C (αT : FractionRing (MvPolynomial ι K') →ₐ[k] MvPowerSeries Unit (FractionRing (MvPolynomial ι K')))
    (x : FractionRing (MvPolynomial ι K')) (hx : αT x = C x) (n : ℤ) : αT (x ^ n) = C (x ^ n) := by
  have hinv : ∀ y, αT y = C y → αT y⁻¹ = C y⁻¹ := by
    intro y hy
    by_cases h0 : y = 0
    · rw [h0, inv_zero, map_zero, map_zero]
    · have h1 : αT y⁻¹ * C y = 1 := by rw [← hy, ← map_mul, inv_mul_cancel₀ h0, map_one]
      have h2 : C y * C y⁻¹ = (1 : MvPowerSeries Unit (FractionRing (MvPolynomial ι K'))) := by
        rw [← map_mul, mul_inv_cancel₀ h0, map_one]
      calc αT y⁻¹ = αT y⁻¹ * (C y * C y⁻¹) := by rw [h2, mul_one]
        _ = (αT y⁻¹ * C y) * C y⁻¹ := by rw [mul_assoc]
        _ = C y⁻¹ := by rw [h1, one_mul]
  cases n with
  | ofNat m => simp only [Int.ofNat_eq_natCast, zpow_natCast]; rw [map_pow, hx, map_pow]
  | negSucc m => rw [zpow_negSucc]; exact hinv _ (by rw [map_pow, hx, map_pow])

theorem map_laurentMonomial_eq_C (αT : FractionRing (MvPolynomial ι K') →ₐ[k] MvPowerSeries Unit (FractionRing (MvPolynomial ι K')))
    (hαT : ∀ b, αT (fractionX b) = C (fractionX b)) (n : ι → ℤ) : αT (laurentMonomial n) = C (laurentMonomial n) := by
  rw [laurentMonomial, map_prod, map_prod]
  exact Finset.prod_congr rfl fun b _ => map_zpow_eq_C_of_eq_C αT _ (hαT b) _

theorem map_prod_zpow_eq_laurentMonomial_mul (μ : ι → K') (σ : K' →ₐ[k] FractionRing (MvPolynomial ι K'))
    (hσμ : ∀ b, σ (μ b) = fractionX b * constRatFunc (ι := ι) (μ b)) (n : ι → ℤ) :
    σ (∏ b, μ b ^ n b) = laurentMonomial n * constRatFunc (∏ b, μ b ^ n b) := by
  simp only [map_prod, map_zpow₀, hσμ, mul_zpow, Finset.prod_mul_distrib, laurentMonomial]

theorem map_mul_prod_zpow_eq_laurentMonomial_mul (i : K →ₐ[k] K') (μ : ι → K') (σ : K' →ₐ[k] FractionRing (MvPolynomial ι K'))
    (hσF : ∀ x ∈ i.fieldRange, σ x = constRatFunc (ι := ι) x) (hσμ : ∀ b, σ (μ b) = fractionX b * constRatFunc (ι := ι) (μ b))
    (g : K) (n : ι → ℤ) :
    σ (i g * ∏ b, μ b ^ n b) = laurentMonomial n * constRatFunc (i g * ∏ b, μ b ^ n b) := by
  rw [map_mul, map_prod_zpow_eq_laurentMonomial_mul μ σ hσμ n, hσF _ (AlgHom.mem_fieldRange.mpr ⟨g, rfl⟩), map_mul]; ring

theorem map_scaling_deformation_eq_rescale (hB : DeformationExtensionProperties k) (i : K →ₐ[k] K') (μ : ι → K') {η : Desingularization.LogRegularModels.SeminormPoint k K'} (C : LogCoordinateSystem η) (l : C.CoordinateIndex)
    (α : SeriesAlgHom k K' Unit) (e : ι → ℤ) (hsep : IsSeparablyGenerated k C.coord) (hax : C.IsCoordinateTranslation l α)
    (ht : ∀ a, ∃ g, ∃ n : ι → ℤ, C.coord a = i g * ∏ b, μ b ^ n b)
    (he : if C.isMonomialIndex l then e = 0 else ∃ g, C.coord l = i g * ∏ b, μ b ^ e b)
    (σ : K' →ₐ[k] FractionRing (MvPolynomial ι K'))
    (hσF : ∀ x ∈ i.fieldRange, σ x = constRatFunc (ι := ι) x) (hσμ : ∀ b, σ (μ b) = fractionX b * constRatFunc (ι := ι) (μ b))
    (αT : FractionRing (MvPolynomial ι K') →ₐ[k] MvPowerSeries Unit (FractionRing (MvPolynomial ι K')))
    (hαc : ∀ f, αT (constRatFunc f) = MvPowerSeries.map (constRatFunc (ι := ι)) (α f))
    (hαT : ∀ b, αT (fractionX b) = MvPowerSeries.C (fractionX b)) (hαm : IsDeformation αT) (f : K') :
    MvPowerSeries.map σ.toRingHom (α f) = rescale (fun _ => (laurentMonomial e)⁻¹) (αT (σ f)) := by
  set c : FractionRing (MvPolynomial ι K') := (laurentMonomial e)⁻¹
  have key := hB.uniq C.coord ((MvPowerSeries.mapAlgHom σ).comp α)
    (((MvPowerSeries.rescaleAlgHom fun _ => c).restrictScalars k).comp (αT.comp σ)) hsep ?_ ?_
  · have := AlgHom.congr_fun key f
    simpa [MvPowerSeries.mapAlgHom_apply, MvPowerSeries.rescaleAlgHom_apply] using this
  · intro f
    simp only [AlgHom.comp_apply, MvPowerSeries.mapAlgHom_apply, AlgHom.restrictScalars_apply,
      MvPowerSeries.rescaleAlgHom_apply]
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      MvPowerSeries.coeff_map, coeff_rescale, Finsupp.prod_zero_index, one_mul,
      MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      hαm (σ f), hax.1 f]
    rfl
  · intro j
    simp only [AlgHom.comp_apply, MvPowerSeries.mapAlgHom_apply, AlgHom.restrictScalars_apply,
      MvPowerSeries.rescaleAlgHom_apply]
    have hσt : ∀ g (n : ι → ℤ), C.coord j = i g * ∏ b, μ b ^ n b → σ (C.coord j) = laurentMonomial n * constRatFunc (C.coord j) := by
      intro g n h; rw [h]; exact map_mul_prod_zpow_eq_laurentMonomial_mul i μ σ hσF hσμ g n
    have hαt := hax.2 j
    have hL : (MvPowerSeries.C (laurentMonomial (K' := K') e) : MvPowerSeries Unit (FractionRing (MvPolynomial ι K'))) * MvPowerSeries.C c = 1 := by
      rw [← map_mul, mul_inv_cancel₀ (laurentMonomial_ne_zero e), map_one]
    by_cases hj : j = l
    · subst hj
      cases hε : C.isMonomialIndex j
      · simp only [hε, Bool.false_eq_true, if_false] at he
        obtain ⟨g, hg⟩ := he
        rw [hσt g e hg, map_mul αT, map_laurentMonomial_eq_C αT hαT, hαc, hαt]
        simp only [if_true, hε, Bool.false_eq_true, if_false, map_add, map_mul, MvPowerSeries.map_C,
          MvPowerSeries.map_X, rescale_C, rescale_X_unit, RingHom.coe_coe, hσt g e hg]
        linear_combination (-(X () : MvPowerSeries Unit (FractionRing (MvPolynomial ι K')))) * hL
      · simp only [hε, if_true] at he
        subst he
        obtain ⟨g, n, hg⟩ := ht j
        have hc : c = 1 := by simp [c, laurentMonomial]
        rw [hσt g n hg, map_mul αT, map_laurentMonomial_eq_C αT hαT, hαc, hαt, hc]
        simp only [if_true, hε, map_add, map_mul, map_one, MvPowerSeries.map_C,
          MvPowerSeries.map_X, rescale_C, rescale_X_unit, RingHom.coe_coe, hσt g n hg]
        ring
    · obtain ⟨g, n, hg⟩ := ht j
      rw [hσt g n hg, map_mul αT, map_laurentMonomial_eq_C αT hαT, hαc, hαt]
      simp only [if_neg hj, map_mul, MvPowerSeries.map_C, rescale_C, RingHom.coe_coe,
        hσt g n hg]

theorem directionHomogeneousWeights_of_regularChartLogCoord (hB : DeformationExtensionProperties k) (hR : RegularChartLogCoordCorrespondence k) : DirectionHomogeneousWeights k := by
  intro K _ _ K' _ _ ι _ i μ η C l α e hV hax ht he f n a
  obtain ⟨⟨q, hq, -⟩, -, -⟩ := hR.ball C
  have hsep : IsSeparablyGenerated k C.coord := hq.2.1
  obtain ⟨σ, hσF, hσμ, hσP⟩ := exists_scaling_algHom_of_isPureTranscendental i μ hV
  obtain ⟨αT, hαc, hαT, hαm⟩ := exists_isDeformation_extend_fractionRing (ι := ι) α hax.1
  have hμ0 : ∀ b, μ b ≠ 0 := hV.1.ne_zero
  have hN : (∏ b, μ b ^ n b) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun b _ => zpow_ne_zero _ (hμ0 b)
  have hz : coeff a (α (i f * ∏ b, μ b ^ n b)) * (∏ b, μ b ^ e b) ^ Finsupp.degree a / (∏ b, μ b ^ n b)
      ∈ i.fieldRange := by
    apply mem_fieldRange_of_scaling_eq_constRatFunc i μ hV σ hσP
    have hc := map_scaling_deformation_eq_rescale hB i μ C l α e hsep hax ht he σ hσF hσμ αT hαc hαT hαm (i f * ∏ b, μ b ^ n b)
    have h1 := congrArg (coeff a) hc
    rw [MvPowerSeries.coeff_map, coeff_rescale, finsupp_prod_pow_eq_pow_degree, map_mul_prod_zpow_eq_laurentMonomial_mul i μ σ hσF hσμ f n, map_mul αT,
      map_laurentMonomial_eq_C αT hαT, hαc, coeff_C_mul, MvPowerSeries.coeff_map] at h1
    have h1' : σ (coeff a (α (i f * ∏ b, μ b ^ n b))) = ((laurentMonomial e)⁻¹) ^ Finsupp.degree a *
        (laurentMonomial n * constRatFunc (coeff a (α (i f * ∏ b, μ b ^ n b)))) := h1
    have hLe := laurentMonomial_ne_zero (K' := K') e
    have hLn := laurentMonomial_ne_zero (K' := K') n
    have hcN : constRatFunc (ι := ι) (∏ b, μ b ^ n b) ≠ 0 := (map_ne_zero _).mpr hN
    rw [map_div₀ σ, map_mul σ, map_pow σ, map_prod_zpow_eq_laurentMonomial_mul μ σ hσμ e, map_prod_zpow_eq_laurentMonomial_mul μ σ hσμ n, h1', map_div₀ constRatFunc, map_mul constRatFunc,
      map_pow constRatFunc, inv_pow, mul_pow]
    field_simp
  obtain ⟨g, hg⟩ := AlgHom.mem_fieldRange.mp hz
  exact ⟨g, by rw [hg, div_mul_cancel₀ _ hN]⟩

end
end Desingularization.SemistableReduction.CubeTranslations.ScaledDirectionDictionary
