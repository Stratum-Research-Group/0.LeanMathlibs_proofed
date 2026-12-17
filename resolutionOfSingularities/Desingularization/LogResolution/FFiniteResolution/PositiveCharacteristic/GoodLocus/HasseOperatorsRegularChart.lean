import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.ExtOfPthPowerGenerators
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.BotSubalgebraHom
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.ScaleVars
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ScaledDirectionTransfers
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι : Type}

noncomputable abbrev polynomialToFractionRing : MvPolynomial ι K' →+* FractionRing (MvPolynomial ι K') := algebraMap _ _

noncomputable def constToFractionRing : K' →+* FractionRing (MvPolynomial ι K') := polynomialToFractionRing.comp MvPolynomial.C

noncomputable def fractionRingX (b : ι) : FractionRing (MvPolynomial ι K') := polynomialToFractionRing (MvPolynomial.X b)

theorem polynomialToFractionRing_injective : Function.Injective (polynomialToFractionRing (ι := ι) (K' := K')) :=
  IsFractionRing.injective (MvPolynomial ι K') _

theorem polynomialToFractionRing_C (x : K') : polynomialToFractionRing (ι := ι) (MvPolynomial.C x) = constToFractionRing x := rfl

theorem constToFractionRing_algebraMap (r : k) : constToFractionRing (ι := ι) (algebraMap k K' r) = algebraMap k (FractionRing (MvPolynomial ι K')) r := by
  rw [IsScalarTower.algebraMap_apply k (MvPolynomial ι K') (FractionRing (MvPolynomial ι K')),
    MvPolynomial.algebraMap_apply]; rfl

theorem fractionRingX_ne_zero (b : ι) : fractionRingX (K' := K') b ≠ 0 := by
  rw [fractionRingX, ← map_zero (polynomialToFractionRing (ι := ι) (K' := K'))]
  exact fun h => MvPolynomial.X_ne_zero b (polynomialToFractionRing_injective h)

noncomputable def laurentMonomial [Fintype ι] (n : ι → ℤ) : FractionRing (MvPolynomial ι K') := ∏ b, fractionRingX b ^ n b

theorem laurentMonomial_ne_zero [Fintype ι] (n : ι → ℤ) : laurentMonomial (K' := K') n ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun b _ => zpow_ne_zero _ (fractionRingX_ne_zero b)

noncomputable def rescaleVariables {F : IntermediateField k K'} (μ : ι → K') (P : MvPolynomial ι F) : MvPolynomial ι K' :=
  ∑ c ∈ P.support, MvPolynomial.monomial c (((P.coeff c : F) : K') * c.prod fun b e => μ b ^ e)

theorem coeff_rescaleVariables {F : IntermediateField k K'} (μ : ι → K') (P : MvPolynomial ι F) (c : ι →₀ ℕ) :
    (rescaleVariables μ P).coeff c = ((P.coeff c : F) : K') * c.prod fun b e => μ b ^ e := by
  classical
  unfold rescaleVariables
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp h]; simp

theorem exists_algHom_fractionRing_mul_fractionRingX (i : K →ₐ[k] K') (μ : ι → K') (hV : IsPureTranscendentalBy i μ) :
    ∃ σ : K' →ₐ[k] FractionRing (MvPolynomial ι K'), (∀ x ∈ i.fieldRange, σ x = constToFractionRing (ι := ι) x) ∧
      (∀ b, σ (μ b) = fractionRingX b * constToFractionRing (ι := ι) (μ b)) ∧ ∀ P : MvPolynomial ι i.fieldRange,
        σ (MvPolynomial.aeval μ P) = polynomialToFractionRing (rescaleVariables μ P) := by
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
    MvPolynomial.eval₂Hom ((constToFractionRing).comp (algebraMap F K')) fun b => fractionRingX b * constToFractionRing (μ b)
  have hσ₀ : ∀ P, σ₀ P = polynomialToFractionRing (rescaleVariables μ P) := by
    intro P
    conv_lhs => rw [P.as_sum]
    rw [map_sum, rescaleVariables, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [MvPolynomial.eval₂Hom_monomial, MvPolynomial.monomial_eq, map_mul, polynomialToFractionRing_C, map_mul,
      map_finsuppProd, map_finsuppProd]
    simp only [RingHom.coe_comp, Function.comp_apply, map_pow, mul_pow, Finsupp.prod_mul, fractionRingX,
      IntermediateField.algebraMap_apply]
    ring
  have hμc : ∀ c : ι →₀ ℕ, (c.prod fun b e => μ b ^ e) ≠ 0 :=
    fun c => Finsupp.prod_ne_zero_iff.mpr fun b _ => pow_ne_zero _ (hV.1.ne_zero b)
  have hinj₀ : Function.Injective σ₀ := by
    rw [injective_iff_map_eq_zero]
    intro P hP
    rw [hσ₀, ← map_zero (polynomialToFractionRing (ι := ι) (K' := K'))] at hP
    have h0 := polynomialToFractionRing_injective hP
    ext c
    have := congrArg (fun G => MvPolynomial.coeff c G) h0
    simp only [coeff_rescaleVariables, MvPolynomial.coeff_zero_apply] at this
    have := (mul_eq_zero.mp this).resolve_right (hμc c)
    simpa using this
  let σ₁ : K' →+* FractionRing (MvPolynomial ι K') := IsFractionRing.lift hinj₀
  have h1 : ∀ P, σ₁ (MvPolynomial.aeval μ P) = σ₀ P := fun P => IsFractionRing.lift_algebraMap hinj₀ P
  have hF : ∀ x ∈ F, σ₁ x = constToFractionRing x := by
    intro x hx
    have := h1 (MvPolynomial.C ⟨x, hx⟩)
    simpa [σ₀] using this
  refine ⟨{ σ₁ with commutes' := fun r => ?_ }, hF, fun b => ?_, fun P => ?_⟩
  · show σ₁ _ = _
    rw [hF _ (by rw [← i.commutes r]; exact AlgHom.mem_fieldRange.mpr ⟨_, rfl⟩)]
    exact constToFractionRing_algebraMap r
  · show σ₁ _ = _
    have := h1 (MvPolynomial.X b)
    simpa [σ₀] using this
  · show σ₁ _ = _
    rw [h1, hσ₀]

theorem mem_fieldRange_of_apply_eq_constToFractionRing (i : K →ₐ[k] K') (μ : ι → K') (hV : IsPureTranscendentalBy i μ) (σ : K' →ₐ[k] FractionRing (MvPolynomial ι K'))
    (hσ : ∀ P : MvPolynomial ι i.fieldRange, σ (MvPolynomial.aeval μ P) = polynomialToFractionRing (rescaleVariables μ P))
    (z : K') (h : σ z = constToFractionRing (ι := ι) z) : z ∈ i.fieldRange := by
  obtain ⟨P, Q, rfl⟩ := exists_eq_aeval_div_aeval i μ hV z
  by_cases hQ : MvPolynomial.aeval μ Q = 0
  · rw [hQ, div_zero]; exact zero_mem _
  have hQ0 : Q ≠ 0 := by rintro rfl; exact hQ (map_zero _)
  have hσQ : σ (MvPolynomial.aeval μ Q) ≠ 0 := (map_ne_zero σ).mpr hQ
  have hcQ : constToFractionRing (ι := ι) (MvPolynomial.aeval μ Q) ≠ 0 := (map_ne_zero _).mpr hQ
  rw [map_div₀, map_div₀, div_eq_div_iff hσQ hcQ, hσ, hσ, ← polynomialToFractionRing_C, ← polynomialToFractionRing_C, ← map_mul, ← map_mul] at h
  have h' := polynomialToFractionRing_injective h
  rw [mul_comm] at h'
  obtain ⟨c, hc⟩ := MvPolynomial.ne_zero_iff.mp hQ0
  have e := congrArg (fun G => MvPolynomial.coeff c G) h'
  simp only [MvPolynomial.coeff_C_mul, coeff_rescaleVariables] at e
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

theorem rescale_X {K : Type u} [Field K] (a : Unit → K) : rescale a (X () : MvPowerSeries Unit K) = C (a ()) * X () := by
  classical
  refine MvPowerSeries.ext fun n => ?_
  rw [coeff_rescale, coeff_C_mul, coeff_X]
  split_ifs with h
  · subst h; simp
  · rw [mul_zero, mul_zero]

theorem prod_pow_eq_pow_degree {K : Type u} [Field K] (c : K) (a : Unit →₀ ℕ) :
    (a.prod fun _ m => c ^ m) = c ^ Finsupp.degree a := by
  rw [Finsupp.prod_pow, Finsupp.degree_eq_sum, Fintype.prod_unique, Fintype.sum_unique]

theorem exists_extension_isConstantCoeffSection (α : PowerSeriesHom k K' Unit) (hα : IsConstantCoeffSection α) :
    ∃ αT : FractionRing (MvPolynomial ι K') →+* MvPowerSeries Unit (FractionRing (MvPolynomial ι K')),
      (∀ f, αT (constToFractionRing f) = MvPowerSeries.map (constToFractionRing (ι := ι)) (α f)) ∧
      (∀ b, αT (fractionRingX b) = C (fractionRingX b)) ∧ IsConstantCoeffSection αT := by
  let α₀ : MvPolynomial ι K' →+* MvPowerSeries Unit (FractionRing (MvPolynomial ι K')) :=
    MvPolynomial.eval₂Hom ((MvPowerSeries.map (constToFractionRing (ι := ι))).comp α.toRingHom) fun b => C (fractionRingX b)
  have hcc : (constantCoeff : MvPowerSeries Unit (FractionRing (MvPolynomial ι K')) →+*
      FractionRing (MvPolynomial ι K')).comp α₀ = polynomialToFractionRing := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simp only [RingHom.coe_comp, Function.comp_apply, α₀, MvPolynomial.eval₂Hom_C,
        MvPowerSeries.constantCoeff_map, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hα x, polynomialToFractionRing_C]
    · intro b
      simp only [RingHom.coe_comp, Function.comp_apply, α₀, MvPolynomial.eval₂Hom_X', constantCoeff_C, fractionRingX]
  have hcc' : ∀ p, constantCoeff (α₀ p) = polynomialToFractionRing p := fun p => RingHom.congr_fun hcc p
  have hu : ∀ y : nonZeroDivisors (MvPolynomial ι K'), IsUnit (α₀ y) := by
    intro y
    rw [MvPowerSeries.isUnit_iff_constantCoeff, hcc']
    refine isUnit_iff_ne_zero.mpr ?_
    rw [← map_zero (polynomialToFractionRing (ι := ι) (K' := K'))]
    exact fun h => nonZeroDivisors.coe_ne_zero y (polynomialToFractionRing_injective h)
  let αR : FractionRing (MvPolynomial ι K') →+* MvPowerSeries Unit (FractionRing (MvPolynomial ι K')) :=
    IsLocalization.lift (M := nonZeroDivisors (MvPolynomial ι K')) hu
  have hαR : ∀ p, αR (polynomialToFractionRing p) = α₀ p := fun p => IsLocalization.lift_eq hu p
  have hαc : ∀ f, αR (constToFractionRing f) = MvPowerSeries.map (constToFractionRing (ι := ι)) (α f) := by
    intro f
    rw [← polynomialToFractionRing_C, hαR]
    simp [α₀]
  refine ⟨αR, hαc, fun b => ?_, fun x => ?_⟩
  · show αR _ = _
    rw [fractionRingX, hαR]
    simp [α₀, fractionRingX]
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

theorem apply_zpow_eq_C_of_apply_eq_C (αT : FractionRing (MvPolynomial ι K') →+* MvPowerSeries Unit (FractionRing (MvPolynomial ι K')))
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

theorem apply_laurentMonomial_eq_C (αT : FractionRing (MvPolynomial ι K') →+* MvPowerSeries Unit (FractionRing (MvPolynomial ι K')))
    (hαT : ∀ b, αT (fractionRingX b) = C (fractionRingX b)) (n : ι → ℤ) : αT (laurentMonomial n) = C (laurentMonomial n) := by
  rw [laurentMonomial, map_prod, map_prod]
  exact Finset.prod_congr rfl fun b _ => apply_zpow_eq_C_of_apply_eq_C αT _ (hαT b) _

theorem apply_prod_pow_eq_laurentMonomial_mul (μ : ι → K') (σ : K' →ₐ[k] FractionRing (MvPolynomial ι K'))
    (hσμ : ∀ b, σ (μ b) = fractionRingX b * constToFractionRing (ι := ι) (μ b)) (n : ι → ℤ) :
    σ (∏ b, μ b ^ n b) = laurentMonomial n * constToFractionRing (∏ b, μ b ^ n b) := by
  simp only [map_prod, map_zpow₀, hσμ, mul_zpow, Finset.prod_mul_distrib, laurentMonomial]

theorem apply_mul_prod_pow_eq_laurentMonomial_mul (i : K →ₐ[k] K') (μ : ι → K') (σ : K' →ₐ[k] FractionRing (MvPolynomial ι K'))
    (hσF : ∀ x ∈ i.fieldRange, σ x = constToFractionRing (ι := ι) x) (hσμ : ∀ b, σ (μ b) = fractionRingX b * constToFractionRing (ι := ι) (μ b))
    (g : K) (n : ι → ℤ) :
    σ (i g * ∏ b, μ b ^ n b) = laurentMonomial n * constToFractionRing (i g * ∏ b, μ b ^ n b) := by
  rw [map_mul, apply_prod_pow_eq_laurentMonomial_mul μ σ hσμ n, hσF _ (AlgHom.mem_fieldRange.mpr ⟨g, rfl⟩), map_mul]; ring

theorem map_apply_eq_rescale_laurentMonomial_inv (hB : PowerSeriesHomExtensionLaws k) (i : K →ₐ[k] K') (μ : ι → K') {η : SeminormPoint k K'} (C : LogRegularLocalRing η) (l : C.CoordinateIndex)
    (α : PowerSeriesHom k K' Unit) (e : ι → ℤ) (hsep : GeneratesOverPthPowers k C.coord) (hax : C.IsCoordinateTranslation l α)
    (ht : ∀ a, ∃ g, ∃ n : ι → ℤ, C.coord a = i g * ∏ b, μ b ^ n b)
    (he : if C.isLogCoord l then e = 0 else ∃ g, C.coord l = i g * ∏ b, μ b ^ e b)
    (σ : K' →ₐ[k] FractionRing (MvPolynomial ι K'))
    (hσF : ∀ x ∈ i.fieldRange, σ x = constToFractionRing (ι := ι) x) (hσμ : ∀ b, σ (μ b) = fractionRingX b * constToFractionRing (ι := ι) (μ b))
    (αT : FractionRing (MvPolynomial ι K') →+* MvPowerSeries Unit (FractionRing (MvPolynomial ι K')))
    (hαc : ∀ f, αT (constToFractionRing f) = MvPowerSeries.map (constToFractionRing (ι := ι)) (α f))
    (hαT : ∀ b, αT (fractionRingX b) = MvPowerSeries.C (fractionRingX b)) (hαm : IsConstantCoeffSection αT) (f : K') :
    MvPowerSeries.map σ.toRingHom (α f) = rescale (fun _ => (laurentMonomial e)⁻¹) (αT (σ f)) := by
  set c : FractionRing (MvPolynomial ι K') := (laurentMonomial e)⁻¹
  refine BallFamilies.PowerSeriesHomExtension.eqOn_of_isPGenerating hsep ((MvPowerSeries.map σ.toRingHom).comp α.toRingHom)
    ((MvPowerSeries.rescale fun _ => c).comp (αT.comp σ.toRingHom)) ?_ ?_ f trivial
  · intro f _
    show constantCoeff (MvPowerSeries.map σ.toRingHom (α f)) = constantCoeff (rescale (fun _ => c) (αT (σ f)))
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      MvPowerSeries.coeff_map, coeff_rescale, Finsupp.prod_zero_index, one_mul,
      MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_zero_eq_constantCoeff_apply,
      hαm (σ f), hax.1 f]
    rfl
  · rintro _ ⟨j, rfl⟩
    show MvPowerSeries.map (σ : K' →+* _) (α (C.coord j)) = rescale (fun _ => c) (αT (σ (C.coord j)))
    have hσt : ∀ g (n : ι → ℤ), C.coord j = i g * ∏ b, μ b ^ n b → σ (C.coord j) = laurentMonomial n * constToFractionRing (C.coord j) := by
      intro g n h; rw [h]; exact apply_mul_prod_pow_eq_laurentMonomial_mul i μ σ hσF hσμ g n
    have hαt := hax.2 j
    have hL : (MvPowerSeries.C (laurentMonomial (K' := K') e) : MvPowerSeries Unit (FractionRing (MvPolynomial ι K'))) * MvPowerSeries.C c = 1 := by
      rw [← map_mul, mul_inv_cancel₀ (laurentMonomial_ne_zero e), map_one]
    by_cases hj : j = l
    · subst hj
      cases hε : C.isLogCoord j
      · simp only [hε, Bool.false_eq_true, if_false] at he
        obtain ⟨g, hg⟩ := he
        rw [hσt g e hg, map_mul αT, apply_laurentMonomial_eq_C αT hαT, hαc, hαt]
        simp only [if_true, hε, Bool.false_eq_true, if_false, map_add, map_mul, MvPowerSeries.map_C,
          MvPowerSeries.map_X, rescale_C, rescale_X, RingHom.coe_coe, hσt g e hg]
        linear_combination (-(X () : MvPowerSeries Unit (FractionRing (MvPolynomial ι K')))) * hL
      · simp only [hε, if_true] at he
        subst he
        obtain ⟨g, n, hg⟩ := ht j
        have hc : c = 1 := by simp [c, laurentMonomial]
        rw [hσt g n hg, map_mul αT, apply_laurentMonomial_eq_C αT hαT, hαc, hαt, hc]
        simp only [if_true, hε, map_add, map_mul, map_one, MvPowerSeries.map_C,
          MvPowerSeries.map_X, rescale_C, rescale_X, RingHom.coe_coe, hσt g n hg]
        ring
    · obtain ⟨g, n, hg⟩ := ht j
      rw [hσt g n hg, map_mul αT, apply_laurentMonomial_eq_C αT hαT, hαc, hαt]
      simp only [if_neg hj, map_mul, MvPowerSeries.map_C, rescale_C, RingHom.coe_coe,
        hσt g n hg]

theorem hasseOperatorsLowerWeight_of_regularChartLogCoord (hB : PowerSeriesHomExtensionLaws k) (hR : RegularChartLogCoord k) : HasseOperatorsLowerWeight k := by
  intro K _ _ K' _ _ ι _ i μ η C l α e hV hax ht he f n a
  obtain ⟨⟨q, hq, -⟩, -, -⟩ := hR.ball C
  have hsep : GeneratesOverPthPowers k C.coord := hq.2.1
  obtain ⟨σ, hσF, hσμ, hσP⟩ := exists_algHom_fractionRing_mul_fractionRingX i μ hV
  obtain ⟨αT, hαc, hαT, hαm⟩ := exists_extension_isConstantCoeffSection (ι := ι) α hax.1
  have hμ0 : ∀ b, μ b ≠ 0 := hV.1.ne_zero
  have hN : (∏ b, μ b ^ n b) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun b _ => zpow_ne_zero _ (hμ0 b)
  have hz : coeff a (α (i f * ∏ b, μ b ^ n b)) * (∏ b, μ b ^ e b) ^ Finsupp.degree a / (∏ b, μ b ^ n b)
      ∈ i.fieldRange := by
    apply mem_fieldRange_of_apply_eq_constToFractionRing i μ hV σ hσP
    have hc := map_apply_eq_rescale_laurentMonomial_inv hB i μ C l α e hsep hax ht he σ hσF hσμ αT hαc hαT hαm (i f * ∏ b, μ b ^ n b)
    have h1 := congrArg (coeff a) hc
    rw [MvPowerSeries.coeff_map, coeff_rescale, prod_pow_eq_pow_degree, apply_mul_prod_pow_eq_laurentMonomial_mul i μ σ hσF hσμ f n, map_mul αT,
      apply_laurentMonomial_eq_C αT hαT, hαc, coeff_C_mul, MvPowerSeries.coeff_map] at h1
    have h1' : σ (coeff a (α (i f * ∏ b, μ b ^ n b))) = ((laurentMonomial e)⁻¹) ^ Finsupp.degree a *
        (laurentMonomial n * constToFractionRing (coeff a (α (i f * ∏ b, μ b ^ n b)))) := h1
    have hLe := laurentMonomial_ne_zero (K' := K') e
    have hLn := laurentMonomial_ne_zero (K' := K') n
    have hcN : constToFractionRing (ι := ι) (∏ b, μ b ^ n b) ≠ 0 := (map_ne_zero _).mpr hN
    rw [map_div₀ σ, map_mul σ, map_pow σ, apply_prod_pow_eq_laurentMonomial_mul μ σ hσμ e, apply_prod_pow_eq_laurentMonomial_mul μ σ hσμ n, h1', map_div₀ constToFractionRing, map_mul constToFractionRing,
      map_pow constToFractionRing, inv_pow, mul_pow]
    field_simp
  obtain ⟨g, hg⟩ := AlgHom.mem_fieldRange.mp hz
  exact ⟨g, by rw [hg, div_mul_cancel₀ _ hN]⟩

end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ScaledDirectionTransfers
