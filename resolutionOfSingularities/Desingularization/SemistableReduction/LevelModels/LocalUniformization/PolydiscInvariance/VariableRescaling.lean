import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.BlowupCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DirectionConclusionOfNotBallInvariant
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem toFun_div_of_isUnitIn {w : SeminormPoint vk K'} {x y : K'} (hx : x ∈ w.R) (hy : IsUnitIn w.R y) : w.v (x / y) = w.v x / w.v y := by
  have h1 : w.v y * w.v y⁻¹ = 1 := by rw [← w.mul _ hy.1 _ hy.2.2, mul_inv_cancel₀ hy.2.1, w.one]
  rw [div_eq_mul_inv, w.mul _ hx _ hy.2.2, div_eq_mul_inv]
  congr 1
  exact eq_inv_of_mul_eq_one_right h1

theorem preservesCoordinates_and_movesVisibly_rescaleBy_variable (hB : SpecLocalizationProperties vk) (hR : SemistableChartLogCoordinates vk) (hWeightedBoundProperties : WeightedBoundProperties vk) (hKD : MapsCoeffsIntoDescends vk) (hVD : VisibleDescends vk) (hScaledMapsCoeffsInto : ScaledDeformationMapsCoeffsIntoNormalization vk)
    (hAN : AwayCoherentNormalLocalization vk) {η : SeminormPoint vk K} {R : Subalgebra vk.integer K} {p : K} {M : ℕ} {m₀ cap : ℝ}
    (hRpt : IsPoint R) (hpR : p ∈ R) (hp0 : p ≠ 0) (hM1 : 1 ≤ M) (hm0t : m₀ < η.v (p ^ M)) (hcapt : cap < η.v (p ^ M) ^ 4)
    {n : ℕ} {qr : PowerSeriesHom vk K (Fin n)} {xr : Fin n → K} {εr : Fin n → Bool} (hb : IsTranslationBall vk qr xr εr)
    (hkqr : MapsCoeffsInto (rescaleBy (fun _ => p ^ M) qr) (R : Set K)) (hsqrh : ScalesByUnit (R : Set K) (rescaleBy (fun _ => p ^ M) qr) (p ^ M))
    (hxR : ∀ a, xr a ∈ R ∧ (εr a = true → p ^ M / xr a ∈ R))
    {α : PowerSeriesHom vk K Unit} (hαm : IsDeformationMap α) (hαl : MapsFieldOfDefinitionToPowerSeries vk ⇑α) (hkα : MapsCoeffsInto (rescaleBy (fun _ => p ^ M) α) (R : Set K))
    (hsα : ScalesByUnit (R : Set K) (rescaleBy (fun _ => p ^ M) α) p)
    {s : ℕ} {c : Fin s → ℝ} {i : K →ₐ[k] K'} {v : Fin (s + 1) → K'} {η' : SeminormPoint vk K'} {R' : Subalgebra vk.integer K'} {E : Set K'}
    (hV : IsPurelyTranscendentalBy i v) (hG' : IsGaussExtension i v (Fin.cons m₀ c) η η') (hEf : E.Finite) (hvE : Set.range v ⊆ E)
    (hEform : ∀ e ∈ E, ∃ a ∈ monomials (principalIdeal p) R, ∃ b ∈ monomials (principalIdeal p) R, ∃ n : Fin (s + 1) → ℤ, e = i a / i b * ∏ t, v t ^ n t)
    (hR'pt : IsPoint R') (hR'sp : R' ∈ spec (GlobalPrincipalization.normalization (Algebra.adjoin vk.integer (i '' (R : Set K) ∪ E))))
    (hB0 : v 0 / i p ^ M ∈ R') (hpu' : IsUnitIn η'.R (i p)) (hcen' : η'.HasCenter R')
    {η₁' : SeminormPoint vk K'} (hη₁'top : η₁'.R = ⊤) (hvη₁ : ∀ b : Fin s, η₁'.v (v b.succ) = c b)
    (hhη₁ : η₁'.v (i (p ^ M)) = η.v (p ^ M))
    {C : FramedSemistableRing η'} {C1 : FramedSemistableRing η₁'} {C0 : FramedSemistableRing η₁'} {φ' q' : PowerSeriesHom vk K' (Fin n)}
    (hC1 : C1.R ∈ spec C.R) (hgen : IsGenericTranslate φ' C.R C1.R)
    (hmono : ∀ m ∈ C.R, m ∈ monomials (principalIdeal (i p * ∏ t, v t)) C.R ↔ C.IsMonomial m) (hdenC : C.HasMonomialDenominators R')
    (hr : C.r = C1.r) (hxu : ∀ a, IsUnitIn C1.R (C.x a / C1.x (Fin.cast hr a)))
    (hsat : ∀ f ∈ C1.R, ∀ n : ℕ, (i p * ∏ t, v t) ^ n * f ∈ C.R → f ∈ C.R)
    (hkφ : C.PreservesCoordinates φ') (hle01 : C0.R ≤ C1.R) (hmon01 : ∀ f, C0.IsMonomial f → C1.IsMonomial f)
    (hkept01 : ∀ {σ : Type} (τ' : PowerSeriesHom vk K' σ), IsDeformationMap τ' → C0.PreservesCoordinates τ' → C1.PreservesCoordinates τ')
    (hsee : ∀ b : Fin s, C1.IsAdaptedMonomial (v b.succ / i (p ^ M) ^ 4)) (hR'z : R' ≤ C.R)
    (hφm : IsDeformationMap φ') (hq'm : IsDeformationMap q') (hq' : IsExtensionFixing i v qr q') (hφq' : ∀ f, φ' f = rescaleBy (fun _ => v 0) q' f)
    (hiR : ∀ f ∈ R, i f ∈ R') (b : Fin s) (α' : PowerSeriesHom vk K' Unit) (hα' : IsExtensionFixing i v α α')
    (h0 : C0.PreservesCoordinates (rescaleBy (fun _ => v b.succ) α') ∧ (c b < cap → MovesVisibly C0.R (Set.range C0.x) (rescaleBy (fun _ => v b.succ) α')))
    (hCs : C.s = 0) (hC1s : C1.s = 0) :
    C.PreservesCoordinates (rescaleBy (fun _ => v b.succ) α') ∧ (c b < cap → MovesVisibly C.R {m | C.IsMonomial m} (rescaleBy (fun _ => v b.succ) α')) := by
  classical
  set h := p ^ M with hh
  set p' := i p * ∏ t, v t with hp'
  have hh0 : h ≠ 0 := pow_ne_zero _ hp0
  have hhR : h ∈ R := R.pow_mem hpR M
  have hih : i h = i p ^ M := map_pow i p M
  have hih0 : i h ≠ 0 := (map_ne_zero_iff _ i.toRingHom.injective).2 hh0
  have hzξ : C.R ≤ C1.R := (hB.spec_iff.1 hC1).2.1
  have hloc : IsLocalSubalgebra C.R := (hB.pt C.pt).1
  have hα'm : IsDeformationMap α' := ExtensionFixing.isDeformationMap_of_isExtensionFixing hV hαm hα'
  obtain ⟨τs, hτsm, hτs⟩ := hWeightedBoundProperties.exists_deformation_eq_rescale α' (fun _ => v b.succ) hα'm
  have hτfun : (τs : K' → MvPowerSeries Unit K') = rescaleBy (fun _ => v b.succ) α' := funext hτs
  have hvR' : ∀ a, v a ∈ R' := fun a => by
    have hadj : Algebra.adjoin vk.integer (i '' (R : Set K) ∪ E) ≤ R' :=
      le_trans (le_normalization _) (hB.spec_iff.1 hR'sp).2.1
    exact hadj (Algebra.subset_adjoin (Or.inr (hvE ⟨a, rfl⟩)))
  have hp'C : p' ∈ C.R := hR'z (R'.mul_mem (hiR p hpR) (R'.prod_mem fun t _ => hvR' t))
  have hv0 : ∀ a, v a ≠ 0 := fun a => hV.1.ne_zero a
  have hip0 : i p ≠ 0 := (map_ne_zero_iff _ i.toRingHom.injective).2 hp0
  have hk1 : C1.PreservesCoordinates τs := by
    have := hkept01 τs hτsm (by rw [hτfun]; exact h0.1)
    exact this
  have hp'0 : p' ≠ 0 := mul_ne_zero ((map_ne_zero_iff _ i.toRingHom.injective).2 hp0)
    (Finset.prod_ne_zero_iff.2 fun t _ => hv0 t)
  obtain ⟨-, hZnorm, hZn⟩ := hAN C.R p' C.pt hp'C hp'0
  have hgZ : v b.succ / i h ∈ away C.R p' := by
    rw [hB.mem_away hp'C hp'0]
    refine ⟨M, ?_⟩
    have e : p' ^ M * (v b.succ / i h) = (∏ t, v t) ^ M * v b.succ := by
      rw [hp', hih, mul_pow]; field_simp
    rw [e]; exact C.R.mul_mem (C.R.pow_mem (hR'z (R'.prod_mem fun t _ => hvR' t)) _) (hR'z (hvR' _))
  have hKUa := hScaledMapsCoeffsInto i v α τs R p h (v b.succ / i h) E R' (away C.R p') hV hRpt hαm hαl hpR hp0 hhR hh0 hkα hsα
    (fun f d => by
      rw [hτs, rescaleBy, coeff_rescale_const, hα'.1 f d, map_mul, map_pow i h, div_pow]
      have hne : i h ^ Finsupp.degree d ≠ 0 := pow_ne_zero _ hih0
      field_simp)
    (fun b' => scalesByUnit_bot_of_eq_C _ _ (by rw [hτs, rescaleBy, hα'.2 b', rescale_const_C])) hEf hvE hEform hR'pt hR'sp
    (le_trans hR'z (MonomialDenominators.le_away C.R p')) hZn hZnorm hgZ
    (fun f hf => ExtensionFixing.isUnitIn_mono (MonomialDenominators.le_away C.R p')
      (ExtensionFixing.isUnitIn_of_toFun_eq_one C.cen (hR'z hf.1) (ExtensionFixing.toFun_eq_one_of_isUnitIn hcen' hf)))
  have hcoef : ∀ f ∈ R', ∀ d, ∃ n : ℕ, p' ^ n * coeff d (τs f) ∈ C.R := fun f hf d =>
    (hB.mem_away hp'C hp'0).1 (hKUa.1 f hf d)
  have hkC : C.PreservesCoordinates τs := preservesCoordinates_descend hB hR hKD C C1 hτsm hR'z hzξ hp'C hp'0 hsat hcoef hdenC hmono hr hxu hk1 hCs
  refine ⟨by rw [← hτfun]; exact hkC, fun hcb => ?_⟩
  have hvis1 : MovesVisibly C1.R (Set.range C0.x) τs := by
    rw [hτfun]; exact ExtensionFixing.movesVisibly_mono hle01 le_rfl (h0.2 hcb)
  have hhC : i h ∈ R.map (i.restrictScalars vk.integer) := Subalgebra.mem_map.2 ⟨h, hhR, rfl⟩
  have hRsz : R.map (i.restrictScalars vk.integer) ≤ C.R := fun f hf => by
    obtain ⟨g, hg, rfl⟩ := Subalgebra.mem_map.1 hf; exact hR'z (hiR g hg)
  have hihu : IsUnitIn η'.R (i h) := by rw [hih]; exact ExtensionFixing.isUnitIn_pow hpu' M
  have hres' : ∀ f, η'.v (i f) = η.v f := fun f => (hG'.1.2 f).symm
  have hvη' : ∀ a, η'.v (v a) = (Fin.cons m₀ c : Fin (s + 1) → ℝ) a := hG'.2.2.1
  have hvR'' : ∀ a, v a ∈ η'.R := fun a => hG'.2.1.1 (Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩))
  have ht0 : 0 < η.v h := by
    rw [← hres']
    rcases (η'.nonneg (i h)).lt_or_eq with h1 | h1
    · exact h1
    · exact absurd ((η'.supp _ hihu.1).1 h1.symm) (not_not.2 hihu)
  have hu1 : v 0 / i h ∈ nonunitsIn C.R := by
    refine ⟨hR'z (by rw [hih]; exact hB0), fun hu => ?_⟩
    have h1 := ExtensionFixing.toFun_eq_one_of_isUnitIn C.cen hu
    rw [toFun_div_of_isUnitIn (hvR'' 0) hihu, hvη', hres', Fin.cons_zero, div_eq_one_iff_eq ht0.ne'] at h1
    linarith
  have hcb4 : c b < η.v h ^ 4 := lt_trans hcb hcapt
  have hu2 : v b.succ / i h ^ 4 ∈ nonunitsIn C.R := by
    have hsee' := hsee b
    have hv1 : η₁'.v (v b.succ / i h ^ 4) < 1 := by
      rw [RationalFunctionExtension.toFun_div η₁' hη₁'top _ _ (pow_ne_zero _ hih0), RationalFunctionExtension.toFun_pow η₁' hη₁'top, hvη₁, hhη₁,
        div_lt_one (by positivity)]
      exact hcb4
    have hinC1 : v b.succ / i h ^ 4 ∈ C1.R := hsee'.2.1 hv1.le
    have hinC : v b.succ / i h ^ 4 ∈ C.R := by
      refine hsat _ hinC1 (4 * M) ?_
      have e : p' ^ (4 * M) * (v b.succ / i h ^ 4) = (∏ t, v t) ^ (4 * M) * v b.succ := by
        rw [hp', mul_pow, hih, ← pow_mul, mul_comm M 4]
        have : i p ^ (4 * M) ≠ 0 := pow_ne_zero _ hip0
        field_simp
      rw [e]
      exact C.R.mul_mem (C.R.pow_mem (hR'z (R'.prod_mem fun t _ => hvR' t)) _) (hR'z (hvR' _))
    refine ⟨hinC, fun hu => ?_⟩
    have h1 := ExtensionFixing.toFun_eq_one_of_isUnitIn C.cen hu
    rw [toFun_div_of_isUnitIn (hvR'' _) (ExtensionFixing.isUnitIn_pow hihu 4), seminormPoint_toFun_pow η' hihu.1 4, hvη', hres', Fin.cons_succ,
      div_eq_one_iff_eq (pow_pos ht0 4).ne'] at h1
    linarith
  have hvis := hVD q' φ' α' τs (fun a => i (xr a)) εr v (R.map (i.restrictScalars vk.integer)) C.R C1.R {m | C.IsMonomial m} (i h) (v 0) (v b.succ)
    hq'm hα'm (RationalFunctionExtension.isSeparablyGenerated_sumElim_of_isPurelyTranscendentalBy i v xr hV hb.2.1) (isTranslationBy_of_isExtensionFixing hq' hb.2.2.2.1) (fun a => ⟨hq'.2 a, hα'.2 a⟩)
    (fun a => ⟨Subalgebra.mem_map.2 ⟨xr a, (hxR a).1, rfl⟩, fun hε =>
      ⟨(map_ne_zero_iff _ i.toRingHom.injective).2 (hb.2.2.2.2 a hε),
        Subalgebra.mem_map.2 ⟨h / xr a, (hxR a).2 hε, by rw [AlgHom.restrictScalars_apply, map_div₀]⟩⟩⟩)
    hhC hih0 (mapsCoeffsInto_rescaleBy_map_of_isExtensionFixing hq' hkqr) (mapsCoeffsInto_rescaleBy_map_of_isExtensionFixing hα' hkα) (scalesByUnit_rescaleBy_map_of_isExtensionFixing hq' hsqrh)
    (hq'.2 0) (hq'.2 b.succ) (hα'.2 0) (hα'.2 b.succ) (hv0 0) hφq' hτs C.pt hRsz hu1 hu2 hkφ.1 hkC.1 hgen
    (fun m hm => ⟨MonomialDenominators.ne_zero_of_isMonomial C hm, (hR.mon C).2.2.2.2 φ' hφm hkφ m hm,
      (hR.mon C).2.2.2.2 τs hτsm hkC m hm⟩)
    (Set.range C0.x) (by rintro _ ⟨a, rfl⟩; exact exists_isMonomial_isUnitIn_div C C1 hr hxu hC1s (hmon01 _ (ExtensionFixing.isMonomial_boundaryCoord C0 a))) hvis1
  rw [← hτfun]; exact hvis

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DirectionConclusionOfNotBallInvariant
