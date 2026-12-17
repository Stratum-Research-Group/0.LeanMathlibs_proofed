import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.ExtensionFixingTorusPresentation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DirectionConclusionOfNotBallInvariant
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']

attribute [local instance 10000] instAlgebraIntegerRatFunc

noncomputable def blowupPresentationList (hGE : GaussExtensionProperties vk) (hPowerSeriesExtension : PowerSeriesExtensionProperties vk) (hlev : ∃ K₀ : Subfield K, IsFieldOfDefinition vk K₀) {s : ℕ} {i : K →ₐ[k] K'} {v : Fin (s + 1) → K'} (hV : IsPurelyTranscendentalBy i v)
    (P : List (LocalPresentation vk K)) (φ : LocalPresentation vk K') : List (LocalPresentation vk K') :=
  φ :: (P.map (extendPresentation hGE hV) ++ List.ofFn (torusPresentationOfVar hPowerSeriesExtension hlev hV))

theorem scalesByUnit_bot_of_eq_C {σ : Type} (τ : K' → MvPowerSeries σ K') (m : K') (he : τ m = C m) :
    ScalesByUnit ((⊥ : Subalgebra vk.integer K') : Set K') τ m := by
  classical
  refine ⟨1, fun d => ?_, by simp, by rw [he, mul_one]⟩
  rw [coeff_one]; split_ifs
  · exact Subalgebra.one_mem _
  · exact Subalgebra.zero_mem _

theorem isMonomial_prod (hR : SemistableChartLogCoordinates vk) {w : SeminormPoint vk K'} (C0 : FramedSemistableRing w) {ι : Type} (s : Finset ι) (y : ι → K')
    (h : ∀ l, C0.IsMonomial (y l)) : C0.IsMonomial (∏ l ∈ s, y l) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact MonomialDenominators.isMonomial_of_isUnitIn C0 (ExtensionFixing.isUnitIn_one _)
  | insert b s hb ih => rw [Finset.prod_insert hb]; exact MonomialDenominators.isMonomial_mul hR C0 (h b) ih

theorem mapsCoeffsInto_rescaleBy_one_const (R : Subalgebra vk.integer K) : MapsCoeffsInto (rescaleBy (fun _ => (1 : K)) (ExtensionFixing.const vk (Fin 1))) (R : Set K) := by
  classical
  intro f hf d
  rw [rescaleBy_one_apply, ExtensionFixing.const_apply, coeff_C]; split_ifs
  · exact hf
  · exact R.zero_mem

theorem scalesByUnit_rescaleBy_one_const (R : Subalgebra vk.integer K) (p : K) : ScalesByUnit (R : Set K) (rescaleBy (fun _ => (1 : K)) (ExtensionFixing.const vk (Fin 1))) p := by
  classical
  refine ⟨1, fun d => ?_, by simp, by rw [rescaleBy_one_apply, ExtensionFixing.const_apply, mul_one]⟩
  rw [coeff_one]; split_ifs
  · exact R.one_mem
  · exact R.zero_mem

theorem mapsCoeffsInto_rescaleBy_one {σ : Type} {τ : K → MvPowerSeries σ K} {S : Set K} (h : MapsCoeffsInto τ S) :
    MapsCoeffsInto (rescaleBy (fun _ => (1 : K)) τ) S := by
  intro f hf d; rw [rescaleBy_one_apply]; exact h f hf d

theorem scalesByUnit_rescaleBy_one {σ : Type} {τ : K → MvPowerSeries σ K} {S : Set K} {m : K} (h : ScalesByUnit S τ m) :
    ScalesByUnit S (rescaleBy (fun _ => (1 : K)) τ) m := by
  have e : rescaleBy (fun _ => (1 : K)) τ = τ := funext fun f => rescaleBy_one_apply τ f
  rw [e]; exact h

theorem exists_blowupCharts_preservesCoordinates (hB : SpecLocalizationProperties vk) (hGE : GaussExtensionProperties vk) (hPowerSeriesExtension : PowerSeriesExtensionProperties vk) (hWeightedBoundProperties : WeightedBoundProperties vk) (hR : SemistableChartLogCoordinates vk) (hBallGaussPointProperties : BallGaussPointProperties vk)
    (hToricRefinement : ToricRefinement vk) (hChartFromBlowup : ChartFromBlowup vk) (hScaledMapsCoeffsInto : ScaledDeformationMapsCoeffsIntoNormalization vk) (hlev : ∃ K₀ : Subfield K, IsFieldOfDefinition vk K₀)
    {η η₁ : SeminormPoint vk K} {R A : Subalgebra vk.integer K} {P : List (LocalPresentation vk K)} {p : K} {M : ℕ} {m₀ : ℝ}
    (hRpt : IsPoint R) (hpR : p ∈ R) (hpu : IsUnitIn η.R p) (hloc : IsLocalizationOf R η.R) (hM1 : 1 ≤ M)
    (hPk : ∀ q ∈ P, MapsCoeffsInto q.τ (R : Set K) ∧ ScalesByUnit (R : Set K) q.τ p) (hm0 : 0 < m₀) (hm1 : m₀ < 1)
    (hη₁top : η₁.R = ⊤) (hη₁cen : η₁.HasCenter R) (hRA : R ∈ spec A)
    {η₁p : SeminormPoint vk (RatFunc K)} (hg1 : IsGaussExtension (toRatFunc k K) ![RatFunc.X] ![m₀] η₁ η₁p) (hη₁ptop : η₁p.R = ⊤)
    (φP : LocalPresentation vk (RatFunc K)) (qr : PowerSeriesHom vk K (Fin φP.N)) (hqrm : IsDeformationMap qr) (hqrl : MapsFieldOfDefinitionToPowerSeries vk ⇑qr)
    (hkqr : MapsCoeffsInto (rescaleBy (fun _ => p ^ M) qr) (R : Set K)) (hsqr : ScalesByUnit (R : Set K) (rescaleBy (fun _ => p ^ M) qr) p)
    (hpush : IsGaussPointOfBall η qr R m₀ η₁) (hφ : IsScaledExtension (toRatFunc k K) RatFunc.X qr φP.τ)
    {s : ℕ} (c : Fin s → ℝ) (hc : ∀ b, 0 < c b ∧ c b < 1)
    (i : K →ₐ[k] K') (v : Fin (s + 1) → K') (η' : SeminormPoint vk K') (R' : Subalgebra vk.integer K') (E : Set K')
    (hV : IsPurelyTranscendentalBy i v) (hG' : IsGaussExtension i v (Fin.cons m₀ c) η η') (hEf : E.Finite) (hvE : Set.range v ⊆ E)
    (hEform : ∀ e ∈ E, ∃ a ∈ monomials (principalIdeal p) R, ∃ b ∈ monomials (principalIdeal p) R, ∃ n : Fin (s + 1) → ℤ, e = i a / i b * ∏ t, v t ^ n t)
    (hR'pt : IsPoint R') (hR'sp : R' ∈ spec (GlobalPrincipalization.normalization (Algebra.adjoin vk.integer (i '' (R : Set K) ∪ E))))
    (hcen' : η'.HasCenter R') (hB0 : v 0 / i p ^ M ∈ R')
    (i₁ : RatFunc K →ₐ[k] K') (hi₁ : ∀ f, i₁ (algebraMap K (RatFunc K) f) = i f) (hi₁X : i₁ RatFunc.X = v 0)
    (hV₁ : IsPurelyTranscendentalBy i₁ (fun b : Fin s => v b.succ)) (η₁' : SeminormPoint vk K') (hG₁ : IsGaussExtension i₁ (fun b : Fin s => v b.succ) c η₁p η₁')
    (C0 : FramedSemistableRing η₁') (h0ch : C0.IsChart)
    (h0den : C0.HasMonomialDenominators (Algebra.adjoin vk.integer (i₁ '' (Algebra.adjoin vk.integer (toRatFunc k K '' (A : Set K) ∪ {RatFunc.X}) : Set (RatFunc K)) ∪
      Set.range (fun b : Fin s => v b.succ))))
    (h0sp : C0.IsAdaptedMonomial (i₁ (toRatFunc k K p))) (h0sX : C0.IsAdaptedMonomial (i₁ RatFunc.X)) (h0sv : ∀ b : Fin s, C0.IsAdaptedMonomial (v b.succ))
    (h0P : ∀ p' ∈ P.map (extendPresentation hGE isPurelyTranscendentalBy_toRatFunc_X) ++ [torusPresentation hPowerSeriesExtension hlev isPurelyTranscendentalBy_toRatFunc_X, φP], ∀ τ' : PowerSeriesHom vk K' (Fin p'.N),
      IsExtensionFixing i₁ (fun b : Fin s => v b.succ) p'.τ τ' → C0.PreservesCoordinates τ')
    (h0T : ∀ (b : Fin s) (τ' : PowerSeriesHom vk K' Unit), (∀ f, τ' (i₁ f) = C (i₁ f)) →
      (∀ b' : Fin s, τ' (v b'.succ) = if b' = b then C (v b'.succ) * (1 + X ()) else C (v b'.succ)) → C0.PreservesCoordinates τ') :
    ∃ (T : Set K') (j : K') (C : FramedSemistableRing η') (C1 : FramedSemistableRing η₁') (φ' q' : PowerSeriesHom vk K' (Fin φP.N)),
      T.Finite ∧ T ⊆ R' ∧ j ∈ T ∧ j ≠ 0 ∧ (∃ n : ℕ, (i p * ∏ t, v t) ^ n ∈ T) ∧ C.R ∈ spec (normalizedBlowupChart R' T j) ∧
      C1.R ∈ spec C.R ∧ IsGenericTranslate φ' C.R C1.R ∧ (∀ m ∈ C.R, m ∈ monomials (principalIdeal (i p * ∏ t, v t)) C.R ↔ C.IsMonomial m) ∧
      C.HasMonomialDenominators R' ∧ (∃ h : C.r = C1.r, ∀ a, IsUnitIn C1.R (C.x a / C1.x (Fin.cast h a))) ∧
      (∀ f ∈ C1.R, ∀ n : ℕ, (i p * ∏ t, v t) ^ n * f ∈ C.R → f ∈ C.R) ∧
      (∀ q ∈ P, ∀ τ' : PowerSeriesHom vk K' (Fin q.N), IsExtensionFixing i v q.τ τ' → MapsCoeffsInto τ' (span R' T) ∧ C.PreservesCoordinates τ') ∧
      (∀ b (τ' : PowerSeriesHom vk K' Unit), IsVariableTorus i v b τ' → MapsCoeffsInto τ' (span R' T) ∧ C.PreservesCoordinates τ') ∧ C.PreservesCoordinates φ' ∧
      C0.R ≤ C1.R ∧ (∀ f, C0.IsMonomial f → C1.IsMonomial f) ∧ (∀ {σ : Type} (τ' : PowerSeriesHom vk K' σ), IsDeformationMap τ' → C0.PreservesCoordinates τ' → C1.PreservesCoordinates τ') ∧
      (∀ b : Fin s, C1.IsAdaptedMonomial (v b.succ / i (p ^ M) ^ 4)) ∧ R' ≤ C1.R ∧ R' ≤ C.R ∧
      IsDeformationMap φ' ∧ IsDeformationMap q' ∧ IsExtensionFixing i v qr q' ∧ (∀ f, φ' f = rescaleBy (fun _ => v 0) q' f) ∧ (∀ f ∈ R, i f ∈ R') ∧
      η₁'.R = ⊤ ∧ IsGaussExtension i v (Fin.cons m₀ c) η₁ η₁' ∧
      C.s = 0 ∧ C1.s = 0 := by
  classical
  set h := p ^ M with hh
  set v' : Fin s → K' := fun b => v b.succ with hv'
  set p' := i p * ∏ t, v t with hp'
  have hi' : ∀ f, i₁ (toRatFunc k K f) = i f := hi₁
  have hNR' : GlobalPrincipalization.normalization (Algebra.adjoin vk.integer (i '' (R : Set K) ∪ E)) ≤ R' := (hB.spec_iff.1 hR'sp).2.1
  have hadjR' : Algebra.adjoin vk.integer (i '' (R : Set K) ∪ E) ≤ R' := le_trans (le_normalization _) hNR'
  have hiR : ∀ f ∈ R, i f ∈ R' := fun f hf => hadjR' (Algebra.subset_adjoin (Or.inl ⟨f, hf, rfl⟩))
  have hER : ∀ e ∈ E, e ∈ R' := fun e he => hadjR' (Algebra.subset_adjoin (Or.inr he))
  have hvR : ∀ b, v b ∈ R' := fun b => hER _ (hvE ⟨b, rfl⟩)
  have hp0 : p ≠ 0 := hpu.2.1
  have hh0 : h ≠ 0 := pow_ne_zero _ hp0
  have hhR : h ∈ R := R.pow_mem hpR M
  have hih : i h = i p ^ M := map_pow i p M
  have hih0 : i h ≠ 0 := (map_ne_zero_iff _ i.toRingHom.injective).2 hh0
  have hAR : A ≤ R := (hB.spec_iff.1 hRA).2.1
  have hcpos : ∀ b, 0 < c b := fun b => (hc b).1
  have hG1' : IsGaussExtension i v (Fin.cons m₀ c) η₁ η₁' := isGaussExtension_cons_of_ratFunc hGE hm0 hcpos hi₁ hi₁X hV₁ hg1 hG₁
  have hcc : ∀ a, 0 < (Fin.cons m₀ c : Fin (s + 1) → ℝ) a := fun a => Fin.cases hm0 (fun b => hcpos b) a
  have hη₁'top : η₁'.R = ⊤ := ((hGE.top hV₁ hG₁ hcpos).1).2 hη₁ptop
  have hres1 : ∀ f, η₁'.v (i f) = η₁.v f := fun f => (hG1'.1.2 f).symm
  obtain ⟨φ', hφm, hφext, hφcoef, hφfix, -, q', hq'm, hq', hφq'⟩ := exists_scaledExtension_through_ratFunc hGE hWeightedBoundProperties hqrm hφ hV hi₁ hi₁X hV₁
  have hg : v 0 / i h ∈ R' := by rw [hih]; exact hB0
  have hφKU := mapsCoeffsInto_scalesByUnit_of_mem_spec_normalization hB hScaledMapsCoeffsInto i v qr φ' R p h (v 0 / i h) E R' hV hRpt hqrm hqrl hpR hp0 hhR hh0 hkqr hsqr
    (fun f d => by
      have hne : (i p ^ M) ^ Finsupp.degree d ≠ 0 := pow_ne_zero _ (hih ▸ hih0)
      rw [hφcoef, map_mul, map_pow i h, hih, div_pow]
      field_simp)
    (fun b => scalesByUnit_bot_of_eq_C _ _ (hφfix b)) hEf hvE hEform hR'pt hR'sp hg
  have hpush' : IsGaussPointOfBall η qr R ((Fin.cons m₀ c : Fin (s + 1) → ℝ) 0) η₁ := by rw [Fin.cons_zero]; exact hpush
  have hgauss : ∀ f ∈ R', η₁'.v f = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm η' (φ' f) :=
    hBallGaussPointProperties.gauss i v (Fin.cons m₀ c) 0 η η₁ η' η₁' qr q' φ' R R' hV hcc hG' hG1' hqrm (hB.pt hRpt).2.2.1 hloc.1
      hpush' hq' hφq' hcen' hφKU.1
  obtain ⟨hle1, hun⟩ := le_one_and_unit_eq_one_of_gaussNorm hgauss hφKU.1 hφm hcen'
  have hA₁sub : ∀ g ∈ Algebra.adjoin vk.integer (toRatFunc k K '' (A : Set K) ∪ {RatFunc.X}), i₁ g ∈ C0.R :=
    fun g hg => h0den.1 (Algebra.subset_adjoin (Or.inl ⟨g, hg, rfl⟩))
  have hAC0 : ∀ a ∈ A, i a ∈ C0.R := fun a ha => by
    rw [← hi' a]; exact hA₁sub _ (Algebra.subset_adjoin (Or.inl ⟨a, ha, rfl⟩))
  have hiC0 := map_mem_ring_of_mem_spec hB hRA C0 hη₁cen hres1 hAC0
  have hmp : C0.IsMonomial (i p) := by rw [← hi' p]; exact h0sp.1
  have hmv : ∀ b, C0.IsMonomial (v b) := fun b => Fin.cases (by rw [← hi₁X]; exact h0sX.1) (fun b => (h0sv b).1) b
  have hmE := isMonomial_of_eq_div_mul_prod hR hEform C0 hiC0 hmp hpR hmv
  have hmp' : C0.IsMonomial p' := MonomialDenominators.isMonomial_mul hR C0 hmp (isMonomial_prod hR C0 _ _ hmv)
  have hmh : C0.IsMonomial (i h) := by rw [hih]; exact MonomialDenominators.isMonomial_pow hR C0 hmp M
  have hmg : C0.IsMonomial (v 0 / i h) := MonomialDenominators.isMonomial_div hR C0 (hmv 0) hmh
  have hmw : ∀ b : Fin s, C0.IsMonomial (v b.succ / i h ^ 4) :=
    fun b => MonomialDenominators.isMonomial_div hR C0 (hmv _) (MonomialDenominators.isMonomial_pow hR C0 hmh 4)
  set Ψ : Finset K' := hEf.toFinset ∪ {p', v 0 / i h} ∪ Finset.univ.image (fun b : Fin s => v b.succ / i h ^ 4)
    with hΨdef
  have hΨ : ∀ ψ ∈ Ψ, C0.IsMonomial ψ := by
    intro ψ hψ
    simp only [hΨdef, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Set.Finite.mem_toFinset, Finset.mem_univ, true_and] at hψ
    rcases hψ with ((he | rfl | rfl) | ⟨b, rfl⟩)
    · exact hmE _ he
    · exact hmp'
    · exact hmg
    · exact hmw b
  obtain ⟨C1, h1ch, hsee1, -, hle01, hmon01, -, hden01, hkept01⟩ := hToricRefinement η₁' C0 Ψ hη₁'top h0ch hΨ
  have hiC1 : ∀ f ∈ R, i f ∈ C1.R := fun f hf => hle01 (hiC0 f hf)
  have hEC1 : ∀ e ∈ E, e ∈ C1.R := fun e he =>
    (hsee1 e (by simp [hΨdef, he])).2.1 (hle1 e (hER e he))
  have hR'C1 : R' ≤ C1.R := le_ring_of_mem_spec_normalization hB C1 hR'sp hiC1 hEC1 hun
  have hBR' : Algebra.adjoin vk.integer (i₁ '' (Algebra.adjoin vk.integer (toRatFunc k K '' (A : Set K) ∪ {RatFunc.X}) : Set (RatFunc K)) ∪
      Set.range (fun b : Fin s => v b.succ)) ≤ R' := by
    refine Algebra.adjoin_le ?_
    rintro _ (⟨g, hg, rfl⟩ | ⟨b, rfl⟩)
    · have hle : Algebra.adjoin vk.integer (toRatFunc k K '' (A : Set K) ∪ {RatFunc.X}) ≤ R'.comap (i₁.restrictScalars vk.integer) := by
        refine Algebra.adjoin_le ?_
        rintro _ (⟨a, ha, rfl⟩ | hx)
        · show i₁ (toRatFunc k K a) ∈ R'
          rw [hi']; exact hiR a (hAR ha)
        · rw [Set.mem_singleton_iff] at hx; subst hx
          show i₁ RatFunc.X ∈ R'
          rw [hi₁X]; exact hvR 0
      exact hle hg
    · exact hvR _
  have hden1 := hden01 _ h0den
  have hDen1 : C1.HasMonomialDenominators R' := ⟨hR'C1, fun f hf => by
    obtain ⟨b, hb, hbm, hfb⟩ := hden1.2 f hf
    exact ⟨b, hBR' hb, hbm, hBR' hfb⟩⟩
  have hp'R' : p' ∈ R' := R'.mul_mem (hiR p hpR) (R'.prod_mem fun t _ => hvR t)
  have hp'see := hsee1 p' (by simp [hΨdef])
  have hvη1 : η₁'.v p' < 1 := by
    rw [hp', RationalFunctionExtension.toFun_mul η₁' hη₁'top, apply_prod_of_support_eq_top η₁' hη₁'top, hres1]
    have hv : ∀ t, η₁'.v (v t) = (Fin.cons m₀ c : Fin (s + 1) → ℝ) t := hG1'.2.2.1
    simp_rw [hv]
    rw [Fin.prod_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]
    have h1 : η₁.v p ≤ 1 := (hη₁cen.2 p hpR).1
    have h2 : ∏ b : Fin s, c b ≤ 1 := Finset.prod_le_one₀ (fun b _ => (hcpos b).le) (fun b _ => (hc b).2.le)
    have h3 : 0 ≤ ∏ b : Fin s, c b := Finset.prod_nonneg (fun b _ => (hcpos b).le)
    calc η₁.v p * (m₀ * ∏ b : Fin s, c b) ≤ 1 * (m₀ * 1) := by
          apply mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 hm0.le) (by positivity) zero_le_one
      _ < 1 := by linarith
  have hp'x : p' ∈ span C1.R {g | ∃ c : k, vk c < 1 ∧ g = algebraMap k K' c} := hp'see.2.2 hvη1
  have hipu : IsUnitIn η'.R (i p) := by
    have hle := hG'.2.1.1
    refine ⟨hle (Algebra.subset_adjoin (Or.inl ⟨p, hpu.1, rfl⟩)), (map_ne_zero_iff _ i.toRingHom.injective).2 hp0, ?_⟩
    rw [← map_inv₀]; exact hle (Algebra.subset_adjoin (Or.inl ⟨_, hpu.2.2, rfl⟩))
  have hp'u : IsUnitIn η'.R p' := ExtensionFixing.isUnitIn_mul hipu (ExtensionFixing.isUnitIn_prod _ _ fun t _ => (hGE.top hV hG' hcc).2 t)
  set φ'P : LocalPresentation vk K' := LocalPresentation.mk φP.N φ' hφm (v 0) φP.ε (hφfix 0) (ExtensionFixing.mapsFieldOfDefinitionToPowerSeries_of_isExtensionFixing hGE hV₁ φP hφext) with hφ'P
  have hL : ∀ q ∈ blowupPresentationList hGE hPowerSeriesExtension hlev hV P φ'P, MapsCoeffsInto q.τ (R' : Set K') ∧ ScalesByUnit (R' : Set K') q.τ p' ∧ C1.PreservesCoordinates q.τ := by
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact ⟨hφKU.1, hφKU.2, hkept01 φ' hφm (h0P φP (by simp) φ' hφext)⟩
    rcases List.mem_append.1 hq with hq | hq
    · obtain ⟨q0, hq0, rfl⟩ := List.mem_map.1 hq
      have hx : IsExtensionFixing i v q0.τ (exists_isExtensionFixing_presentation hGE hV q0).choose :=
        (exists_isExtensionFixing_presentation hGE hV q0).choose_spec.choose_spec.choose_spec.1
      have hmx : IsDeformationMap (exists_isExtensionFixing_presentation hGE hV q0).choose := ExtensionFixing.isDeformationMap_of_isExtensionFixing hV q0.id0 hx
      have hKUq := mapsCoeffsInto_scalesByUnit_of_mem_spec_normalization hB hScaledMapsCoeffsInto i v q0.τ (exists_isExtensionFixing_presentation hGE hV q0).choose R p 1 1 E R' hV hRpt q0.id0 q0.lev hpR hp0
        R.one_mem one_ne_zero (mapsCoeffsInto_rescaleBy_one (hPk q0 hq0).1) (scalesByUnit_rescaleBy_one (hPk q0 hq0).2)
        (fun f d => by rw [hx.1 f d]; simp) (fun b => scalesByUnit_bot_of_eq_C _ _ (hx.2 b)) hEf hvE hEform hR'pt hR'sp
        R'.one_mem
      have hext1 : IsExtensionFixing i₁ (fun b : Fin s => v b.succ) (extendPresentation hGE isPurelyTranscendentalBy_toRatFunc_X q0).τ (exists_isExtensionFixing_presentation hGE hV q0).choose :=
        isExtensionFixing_comp isPurelyTranscendentalBy_toRatFunc_X hi₁ (isExtensionFixing_extendPresentation hGE isPurelyTranscendentalBy_toRatFunc_X q0) (fun f d => hx.1 f d)
          (fun a => by rw [Fin.fin_one_eq_zero a]; simp only [Matrix.cons_val_fin_one]; rw [hi₁X]; exact hx.2 0)
          (fun b => hx.2 b.succ)
      exact ⟨hKUq.1, hKUq.2, hkept01 _ hmx (h0P (extendPresentation hGE isPurelyTranscendentalBy_toRatFunc_X q0) (List.mem_append_left _ (List.mem_map_of_mem hq0)) _ hext1)⟩
    · obtain ⟨b, rfl⟩ := List.mem_ofFn.1 hq
      have hmt : IsDeformationMap (torusPresentationOfVar hPowerSeriesExtension hlev hV b).τ := (torusPresentationOfVar hPowerSeriesExtension hlev hV b).id0
      have hKUt := mapsCoeffsInto_scalesByUnit_of_mem_spec_normalization hB hScaledMapsCoeffsInto i v (ExtensionFixing.const vk (Fin 1)) (torusPresentationOfVar hPowerSeriesExtension hlev hV b).τ R p 1 1 E R' hV hRpt
        (fun f => by rw [ExtensionFixing.const_apply, constantCoeff_C])
        (by obtain ⟨K₀, h0⟩ := hlev
            exact ⟨K₀, h0, fun f hf d => by rw [ExtensionFixing.const_apply, coeff_C]; split_ifs; exacts [hf, K₀.zero_mem]⟩)
        hpR hp0 R.one_mem one_ne_zero (mapsCoeffsInto_rescaleBy_one_const R)
        (scalesByUnit_rescaleBy_one_const R p) (fun f d => by rw [torusPresentationOfVar_expansion_apply_base, ExtensionFixing.const_apply]; simp [coeff_C]; split_ifs <;> simp)
        (fun b' => ?_) hEf hvE hEform hR'pt hR'sp R'.one_mem
      · refine ⟨hKUt.1, hKUt.2, ?_⟩
        refine Fin.cases ?_ (fun b' => ?_) b
        · exact hkept01 _ (torusPresentationOfVar hPowerSeriesExtension hlev hV 0).id0 (h0P (torusPresentation hPowerSeriesExtension hlev isPurelyTranscendentalBy_toRatFunc_X) (by simp) _ (isExtensionFixing_torusPresentation_torusPresentationOfVar_zero hPowerSeriesExtension hlev hV hi₁ hi₁X))
        · obtain ⟨hc1, hc2⟩ := renameVariables_torusPresentationOfVar_succ_apply hPowerSeriesExtension hlev hV hi₁ hi₁X b'
          have h0 := h0T b' _ hc1 hc2
          exact hkept01 _ (torusPresentationOfVar hPowerSeriesExtension hlev hV b'.succ).id0
            (preservesCoordinates_of_eq_rename C0 finOneEquivUnit.symm (fun f => (rename_symm_rename finOneEquivUnit _).symm) h0)
      · by_cases hbb : b' = b
        · refine ⟨1 + X 0, fun d => ?_, by simp, by rw [torusPresentationOfVar_expansion_apply_var hPowerSeriesExtension hlev hV, if_pos hbb]⟩
          rw [map_add, coeff_one, coeff_X]
          split_ifs with h1 h2 h2
          · subst h1; exact absurd h2.symm (Finsupp.single_ne_zero.2 one_ne_zero)
          · simp
          · simp
          · simp
        · exact scalesByUnit_bot_of_eq_C _ _ (by rw [torusPresentationOfVar_expansion_apply_var hPowerSeriesExtension hlev hV, if_neg hbb])
  obtain ⟨T, sB, z, jj, C, hTf, hTR', hjT, hj0, hpn, hkT, hs, hz, hCR, hC1z, hgen, hkC, hdenC, ⟨hr, hxu⟩, hsat,
    hmono, hCs⟩ := hChartFromBlowup η' η₁' R' (blowupPresentationList hGE hPowerSeriesExtension hlev hV P φ'P) φ'P C1 p' hR'pt hcen' hp'u (exists_isUnitIn_mul_mem_of_isGaussExtension hB hG' hloc hiR hvR)
    (List.mem_cons_self ..) hL hη₁'top (fun f hf => hgauss f hf) hDen1 hp'R' hp'see.1 hp'x h1ch.2.2.2.2
  subst hs
  have hR'blc : R' ≤ normalizedBlowupChart R' T jj := le_trans (fun x hx => Algebra.subset_adjoin (Or.inl hx)) (le_normalization _)
  have hR'z : R' ≤ C.R := by rw [hCR]; exact le_trans hR'blc (hB.spec_iff.1 hz).2.1
  refine ⟨T, jj, C, C1, φ', q', hTf, hTR', hjT, hj0, hpn, by rw [hCR]; exact hz, by rw [hCR]; exact hC1z,
    by rw [hCR]; exact hgen, fun m hm => by rw [hCR] at hm ⊢; exact hmono m hm, hdenC, ⟨hr, hxu⟩,
    fun f hf n hn => by rw [hCR] at hn ⊢; exact hsat f hf n hn, ?_, ?_,
    hkC φ'P (List.mem_cons_self ..), hle01, hmon01, hkept01, fun b => hsee1 _ (by simp [hΨdef]), hR'C1, hR'z,
    hφm, hq'm, hq', hφq', hiR, hη₁'top, hG1', hCs, h1ch.2.2.2.2⟩
  · intro q hq τ' hτ'
    have e : τ' = (exists_isExtensionFixing_presentation hGE hV q).choose :=
      ExtensionFixing.isExtensionFixing_unique hV hτ' (exists_isExtensionFixing_presentation hGE hV q).choose_spec.choose_spec.choose_spec.1
    subst e
    have hmem : extendPresentation hGE hV q ∈ blowupPresentationList hGE hPowerSeriesExtension hlev hV P φ'P :=
      List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem hq))
    exact ⟨hkT _ hmem, hkC _ hmem⟩
  · intro b τ' hT
    have he := eq_rename_torusPresentationOfVar_of_isVariableTorus hPowerSeriesExtension hlev hV b hT
    have hmem : torusPresentationOfVar hPowerSeriesExtension hlev hV b ∈ blowupPresentationList hGE hPowerSeriesExtension hlev hV P φ'P :=
      List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_ofFn.2 ⟨b, rfl⟩))
    exact ⟨mapsCoeffsInto_of_eq_rename finOneEquivUnit he (hkT _ hmem), preservesCoordinates_of_eq_rename C finOneEquivUnit he (hkC _ hmem)⟩

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DirectionConclusionOfNotBallInvariant
