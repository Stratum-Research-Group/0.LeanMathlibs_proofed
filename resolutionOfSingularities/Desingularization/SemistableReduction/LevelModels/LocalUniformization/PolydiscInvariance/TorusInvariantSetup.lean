import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.RatFuncGaussExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.AlgebraMapValue
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DirectionConclusionOfNotBallInvariant
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

attribute [local instance 10000] instAlgebraIntegerRatFunc

theorem mapsFieldOfDefinitionToPowerSeries_of_isScaledExtension {σ : Type} {K' : Type u} [Field K'] [Algebra k K'] {i : K →ₐ[k] K'} {u : K'} (hV : IsPurelyTranscendentalBy i ![u])
    {q : PowerSeriesHom vk K σ} (hq : MapsFieldOfDefinitionToPowerSeries vk q) {ψ : PowerSeriesHom vk K' σ} (hψ : IsScaledExtension i u q ψ) : MapsFieldOfDefinitionToPowerSeries vk ψ := by
  obtain ⟨L, hL, hc⟩ := hq
  have hu : u ∈ Subfield.closure ((i : K → K') '' (L : Set K) ∪ Set.range ![u]) :=
    Subfield.subset_closure (Or.inr ⟨0, rfl⟩)
  refine ExtensionFixing.mapsFieldOfDefinitionToPowerSeries_of_coeff_mem_closure hV hψ.1 hL (fun f hf d => ?_) (fun a d => ?_)
  · have hm : i (coeff d (q f)) ∈ Subfield.closure ((i : K → K') '' (L : Set K) ∪ Set.range ![u]) :=
      Subfield.subset_closure (Or.inl ⟨_, hc f hf d, rfl⟩)
    rw [hψ.2.1]; exact mul_mem (pow_mem hu _) hm
  · rw [Matrix.cons_val_fin_one u _ a, hψ.2.2]; exact ExtensionFixing.coeff_C_mem_subfield hu d

theorem isTranslationBall_apply_mem_polynomialSubalgebra {σ : Type} [Fintype σ] {q : PowerSeriesHom vk K σ} {x : σ → K} {ε : σ → Bool} (hb : IsTranslationBall vk q x ε)
    {P : Subalgebra vk.integer K} (hP : ∀ i, x i ∈ P) (i : σ) : q (x i) ∈ polynomialSubalgebra P σ := by
  have hC : (C (x i) : MvPowerSeries σ K) ∈ polynomialSubalgebra P σ := Algebra.subset_adjoin (Or.inl ⟨x i, hP i, rfl⟩)
  have hX : (X i : MvPowerSeries σ K) ∈ polynomialSubalgebra P σ := Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)
  rw [hb.2.2.2.1 i, map_one, one_mul]
  split_ifs
  · exact mul_mem hC (add_mem (one_mem _) hX)
  · exact add_mem hC hX

theorem prod_mul_apply_complementaryCoord_of_isTranslationBall {η : SeminormPoint vk K} (τ : FramedSemistableRing η) {σ : Type} [Fintype σ] (e : τ.CoordIndex ≃ σ) {q : PowerSeriesHom vk K σ}
    (hb : IsTranslationBall vk q (τ.coord ∘ e.symm) (τ.isMultiplicative ∘ e.symm)) :
    (∏ a : Fin τ.r, (1 + X (e (Sum.inl a)) : MvPowerSeries σ K)) * q τ.complementaryCoord = C τ.complementaryCoord := by
  have hq : ∀ a : Fin τ.r, q (τ.x a) = C (τ.x a) * (1 + X (e (Sum.inl a))) := fun a => by
    have h := hb.2.2.2.1 (e (Sum.inl a))
    simp only [Function.comp_apply, Equiv.symm_apply_apply, map_one, one_mul] at h
    rw [if_pos (show τ.isMultiplicative (Sum.inl a) = true from rfl)] at h
    exact h
  have hne : (∏ a, (C (τ.x a) : MvPowerSeries σ K)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun a _ h =>
    τ.x_ne a (by have := congrArg constantCoeff h; simpa using this)
  have hx0 : τ.complementaryCoord * ∏ a, τ.x a = algebraMap k K τ.ϖ := by
    unfold FramedSemistableRing.complementaryCoord; exact div_mul_cancel₀ _ (Finset.prod_ne_zero_iff.2 fun a _ => τ.x_ne a)
  have h1 : q τ.complementaryCoord * ∏ a, q (τ.x a) = C τ.complementaryCoord * ∏ a, C (τ.x a) := by
    rw [← map_prod q, ← map_mul q, ← map_prod (C : K →+* MvPowerSeries σ K), ← map_mul (C : K →+* MvPowerSeries σ K),
      hx0, AlgHom.commutes, MvPowerSeries.algebraMap_apply]
  simp_rw [hq] at h1
  rw [Finset.prod_mul_distrib] at h1
  apply mul_right_cancel₀ hne
  rw [← h1]; ring

theorem isFractionSubalgebra_top : IsFractionSubalgebra (⊤ : Subalgebra vk.integer K) := fun x => ⟨x, trivial, 1, trivial, one_ne_zero, by simp⟩

theorem exists_torusInvariantSetup_ratFunc (hB : SpecLocalizationProperties vk) (hExistsCenterOfValuation : ExistsCenterOfValuation vk) (hVS : (VarsSnocOfIntermediateField (k := k))) (hGE : GaussExtensionProperties vk) (hPowerSeriesExtensionProperties : PowerSeriesExtensionProperties vk) (hAW : SeparableAlgebraicityOfWords vk)
    (hBC : ScaledBallCarried vk) (hWeightedBoundProperties : WeightedBoundProperties vk) (hR : SemistableChartLogCoordinates vk) (hBallGaussPointProperties : BallGaussPointProperties vk)
    {j : ℕ} (K₀ : IntermediateField k K) (χ : Fin j → K) (η : SeminormPoint vk K) (R : Subalgebra vk.integer K) (P : List (LocalPresentation vk K))
    (p : K) (Γ : Type) (σ : Γ → FramedSemistableRing η) (α : ∀ γ, (σ γ).CoordIndex → PowerSeriesHom vk K Unit) (gen : ∀ γ, (σ γ).CoordIndex → Prop)
    (D m : ℝ) (τ : FramedSemistableRing η) (q : PowerSeriesHom vk K τ.CoordIndex)
    (hIn : CoordinateDirectionData K₀ χ η R P p σ α gen D m τ q) {M : ℕ} {m₀ : ℝ} {η₁ : SeminormPoint vk K} (hE : IsMaximalFixingPush η R P q (p ^ M) m₀ η₁)
    (hm0 : 0 < m₀) (hm1 : m₀ < 1)
    (hlev : ∃ K₀ : Subfield K, IsFieldOfDefinition vk K₀) (hql : MapsFieldOfDefinitionToPowerSeries vk q) :
    ∃ (η₁p : SeminormPoint vk (RatFunc K)) (A : Subalgebra vk.integer K) (R₁ : Subalgebra vk.integer (RatFunc K)) (φP : LocalPresentation vk (RatFunc K))
      (e : τ.CoordIndex ≃ Fin φP.N),
      IsRatFuncGaussExtension η₁ m₀ η₁p R₁ R ∧
      TorusInvariantSetup (K₀.map (toRatFunc k K)) (Fin.snoc (α := fun _ => RatFunc K) (fun a => toRatFunc k K (χ a)) RatFunc.X) η₁p
        (Algebra.adjoin vk.integer (toRatFunc k K '' (A : Set K) ∪ {RatFunc.X})) R₁
        (P.map (extendPresentation hGE isPurelyTranscendentalBy_toRatFunc_X) ++ [torusPresentation hPowerSeriesExtensionProperties hlev isPurelyTranscendentalBy_toRatFunc_X, φP]) ∧
      Algebra.trdeg k (K₀.map (toRatFunc k K)) = Algebra.trdeg k K₀ ∧ IsInvariantUnderEtaleBall η₁p ∧ A ≤ R ∧ R ∈ spec A ∧
      IsScaledExtension (toRatFunc k K) RatFunc.X (RenameVariables.renameVariables e q) φP.τ ∧ φP.T = RatFunc.X := by
  classical
  have hd := hIn.data
  obtain ⟨A_R, hAR, hRsp⟩ := hd.pt
  obtain ⟨-, -, A_τ, h0, hAτfg, hτsp, hstd, hh0, hx0A⟩ := hR.ball τ
  obtain ⟨sR, hsR⟩ := hAR.1
  obtain ⟨sτ, hsτ⟩ := id hAτfg
  set A : Subalgebra vk.integer K := Algebra.adjoin vk.integer ((sR : Set K) ∪ sτ ∪ {h0⁻¹}) with hAdef
  have hAFG : A.FG := ⟨sR ∪ sτ ∪ {h0⁻¹}, by simp [hAdef]⟩
  have hAR_le : A_R ≤ A := by
    rw [← hsR]; exact Algebra.adjoin_mono (fun x hx => Or.inl (Or.inl hx))
  have hAτ_le : A_τ ≤ A := by
    rw [← hsτ]; exact Algebra.adjoin_mono (fun x hx => Or.inl (Or.inr hx))
  have hh0A : h0⁻¹ ∈ A := Algebra.subset_adjoin (Or.inr rfl)
  have hARR : A_R ≤ R := (hB.spec_iff.1 hRsp).2.1
  have hAττ : A_τ ≤ τ.R := (hB.spec_iff.1 hτsp).2.1
  have hτR : τ.R ≤ R := hIn.belowτ.1
  have hA_R : A ≤ R := by
    refine Algebra.adjoin_le ?_
    rintro x ((hx | hx) | hx)
    · exact hARR (hsR ▸ Algebra.subset_adjoin hx)
    · exact hτR (hAττ (hsτ ▸ Algebra.subset_adjoin hx))
    · rw [Set.mem_singleton_iff] at hx; subst hx; exact hτR hh0.2.2
  have hfr : IsFractionSubalgebra η₁.R := by rw [hE.top]; exact isFractionSubalgebra_top
  obtain ⟨η₁p, hgext, -⟩ := hGE.ex (toRatFunc k K) ![RatFunc.X] ![m₀] η₁ isPurelyTranscendentalBy_toRatFunc_X hfr (fun a => by
    rw [Fin.fin_one_eq_zero a]; simpa using hm0)
  have htop : η₁p.R = ⊤ := ((hGE.top isPurelyTranscendentalBy_toRatFunc_X hgext (fun a => by rw [Fin.fin_one_eq_zero a]; simpa using hm0)).1).2 hE.top
  have hres : ∀ f, η₁p.v (toRatFunc k K f) = η₁.v f := fun f => (hgext.1.2 f).symm
  have hvX : η₁p.v RatFunc.X = m₀ := by simpa using hgext.2.2.1 0
  set A₁ := Algebra.adjoin vk.integer (toRatFunc k K '' (A : Set K) ∪ {RatFunc.X}) with hA₁def
  have hA₁le : A₁ ≤ valuationLeOne η₁p htop := by
    refine Algebra.adjoin_le ?_
    rintro _ (⟨a, ha, rfl⟩ | hx)
    · show η₁p.v (toRatFunc k K a) ≤ 1
      rw [hres]; exact (hE.cen.2 a (hA_R ha)).1
    · rw [Set.mem_singleton_iff] at hx; subst hx
      show η₁p.v RatFunc.X ≤ 1
      rw [hvX]; exact hm1.le
  have hA₁frac : IsFractionSubalgebra A₁ := RationalFunctionExtension.isFractionSubalgebra_of_isPurelyTranscendentalBy (toRatFunc k K) ![RatFunc.X] isPurelyTranscendentalBy_toRatFunc_X A_R hAR.2.1 A₁
    (fun f hf => Algebra.subset_adjoin (Or.inl ⟨f, hAR_le hf, rfl⟩))
    (fun a => Algebra.subset_adjoin (Or.inr (by rw [Fin.fin_one_eq_zero a]; rfl)))
  obtain ⟨R₁, hR₁sp, hcen₁⟩ := hExistsCenterOfValuation η₁p A₁ htop hA₁frac (fun f hf => hA₁le hf)
  have hR₁loc : IsLocalSubalgebra R₁ := (hB.spec_iff.1 hR₁sp).1
  have hA₁R₁ : A₁ ≤ R₁ := (hB.spec_iff.1 hR₁sp).2.1
  have hXR₁ : RatFunc.X ∈ R₁ := hA₁R₁ (Algebra.subset_adjoin (Or.inr rfl))
  have hiA : ∀ a ∈ A, toRatFunc k K a ∈ A₁ := fun a ha => Algebra.subset_adjoin (Or.inl ⟨a, ha, rfl⟩)
  have hdom := dominates_map_of_hasCenter (toRatFunc k K) hres hE.cen hcen₁ (hB.spec_iff.1 hRsp).2 (fun a ha => hA₁R₁ (hiA a (hAR_le ha)))
  have hU : IsRatFuncGaussExtension η₁ m₀ η₁p R₁ R := ⟨hgext, htop, hE.top, hres, hvX, hcen₁, hR₁loc, hdom, hXR₁, hm0⟩
  set e := Fintype.equivFin τ.CoordIndex
  have hb := RenameVariables.isTranslationBall_renameVariables e hIn.ball
  have hqlr : MapsFieldOfDefinitionToPowerSeries vk (RenameVariables.renameVariables e q) := by
    obtain ⟨L, hL, hc⟩ := hql
    exact ⟨L, hL, fun f hf d => by rw [RenameVariables.renameVariables_apply, RenameVariables.coeff_rename_equiv]; exact hc f hf _⟩
  have hSA : ∀ f ∈ insert τ.complementaryCoord (Set.range τ.coord), f ∈ A_τ := by
    obtain ⟨θ, g, -, -, -, -, hxA, -⟩ := hstd
    rintro f (rfl | ⟨i, rfl⟩)
    · exact hx0A
    · exact hxA i
  have hquot : ∀ f ∈ insert τ.complementaryCoord (Set.range τ.coord),
      ∃ P₁ ∈ polynomialSubalgebra (Algebra.adjoin vk.integer (insert τ.complementaryCoord (Set.range τ.coord))) (Fin (Fintype.card τ.CoordIndex)),
      ∃ P₂ ∈ polynomialSubalgebra (Algebra.adjoin vk.integer (insert τ.complementaryCoord (Set.range τ.coord))) (Fin (Fintype.card τ.CoordIndex)),
        constantCoeff P₂ = 1 ∧ P₂ * RenameVariables.renameVariables e q f = P₁ := by
    rintro f (rfl | ⟨i, rfl⟩)
    · refine ⟨C τ.complementaryCoord, Algebra.subset_adjoin (Or.inl ⟨_, Algebra.subset_adjoin (Or.inl rfl), rfl⟩),
        ∏ a : Fin τ.r, (1 + X (e (Sum.inl a))),
        Subalgebra.prod_mem _ fun a _ => add_mem (one_mem _) (Algebra.subset_adjoin (Or.inr ⟨_, rfl⟩)),
        by simp [map_prod], prod_mul_apply_complementaryCoord_of_isTranslationBall τ e hb⟩
    · refine ⟨RenameVariables.renameVariables e q (τ.coord i), ?_, 1, one_mem _, map_one _, one_mul _⟩
      have h := isTranslationBall_apply_mem_polynomialSubalgebra hb (P := Algebra.adjoin vk.integer (insert τ.complementaryCoord (Set.range τ.coord)))
        (fun j => Algebra.subset_adjoin (Or.inr ⟨e.symm j, rfl⟩)) (e i)
      simpa using h
  obtain ⟨N₀, hN⟩ := hBC (RenameVariables.renameVariables e q) (insert τ.complementaryCoord (Set.range τ.coord)) (τ.coord ∘ e.symm) (τ.isMultiplicative ∘ e.symm) A_τ h0 hb hqlr hAτfg
    hSA hquot (isStandardEtale_comp_equiv e hstd)
  obtain ⟨-, hK⟩ := hN N₀ le_rfl
  have hh0R : h0 ∈ R := hτR hh0.1
  have hh0v : η₁.v h0 = 1 := ExtensionFixing.toFun_eq_one_of_isUnitIn hE.cen ⟨hh0R, hh0.2.1, hτR hh0.2.2⟩
  have hgenS : RatFunc.X / toRatFunc k K h0 ^ N₀ ∈ A₁ := by
    rw [div_eq_mul_inv, ← inv_pow, ← map_inv₀]
    exact A₁.mul_mem (Algebra.subset_adjoin (Or.inr rfl)) (A₁.pow_mem (hiA _ hh0A) _)
  set S := Algebra.adjoin vk.integer (toRatFunc k K '' (A_τ : Set K) ∪ {RatFunc.X / toRatFunc k K h0 ^ N₀}) with hSdef
  have hSR₁ : S ≤ R₁ := by
    refine Algebra.adjoin_le ?_
    rintro _ (⟨a, ha, rfl⟩ | hx)
    · exact hA₁R₁ (hiA a (hAτ_le ha))
    · rw [Set.mem_singleton_iff] at hx; subst hx; exact hA₁R₁ hgenS
  have hvS : η₁p.v (RatFunc.X / toRatFunc k K h0 ^ N₀) = m₀ := by
    have hne : toRatFunc k K h0 ^ N₀ ≠ 0 := pow_ne_zero _ ((map_ne_zero_iff _ (toRatFunc k K).toRingHom.injective).2 hh0.2.1)
    rw [RationalFunctionExtension.toFun_div η₁p htop _ _ hne, RationalFunctionExtension.toFun_pow η₁p htop, hres, hh0v, one_pow, div_one, hvX]
  have hnu : RatFunc.X / toRatFunc k K h0 ^ N₀ ∈ nonunitsIn R₁ := by
    refine ⟨hA₁R₁ hgenS, fun hu => ?_⟩
    have := ExtensionFixing.toFun_eq_one_of_isUnitIn hcen₁ hu
    rw [hvS] at this; linarith
  obtain ⟨⟨ψ, hψ⟩, hall⟩ := hK (RatFunc K) (toRatFunc k K) RatFunc.X R₁ isPurelyTranscendentalBy_toRatFunc_X hR₁loc hSR₁ hnu
  have hcar := (hall ψ hψ).1
  have hSfrac : IsFractionSubalgebra S := by
    have hV' := RationalFunctionExtension.isPurelyTranscendentalBy_div (toRatFunc k K) RatFunc.X (h0 ^ N₀) isPurelyTranscendentalBy_toRatFunc_X (pow_ne_zero _ hh0.2.1)
    refine RationalFunctionExtension.isFractionSubalgebra_of_isPurelyTranscendentalBy (toRatFunc k K) _ hV' A_τ (isFractionSubalgebra_of_isLocalizationOf (hB.spec_iff.1 hτsp).2 (hB.pt τ.pt).2.2.1) S
      (fun f hf => Algebra.subset_adjoin (Or.inl ⟨f, hf, rfl⟩)) (fun a => ?_)
    rw [Fin.fin_one_eq_zero a]
    exact Algebra.subset_adjoin (Or.inr (by simp [map_pow]))
  have hfamφ := isFamilyAt_mk_of_isScaledExtension hGE hPowerSeriesExtensionProperties hWeightedBoundProperties hU hm1.le (RenameVariables.renameVariables e q) (τ.coord ∘ e.symm) (τ.isMultiplicative ∘ e.symm) hb
    (isInvariantUnderPolydisc_renameVariables e hE.fixq) S ψ hψ hcar hSfrac (mapsFieldOfDefinitionToPowerSeries_of_isScaledExtension isPurelyTranscendentalBy_toRatFunc_X hqlr hψ)
  have hgr₁ : ∀ c : k, η₁.v (algebraMap k K c) = ((vk c : NNReal) : ℝ) := by
    rcases η₁.triv with h | h
    · exact h
    · exfalso
      have hmem : algebraMap k K τ.ϖ ∈ τ.R := (Subalgebra.algebraMap_mem τ.R (⟨τ.ϖ, τ.ϖlt.le⟩ : vk.integer))
      have hlt : η.v (algebraMap k K τ.ϖ) < 1 := by rw [τ.toFun_algebraMap]; exact_mod_cast τ.ϖlt
      have hnu : ¬ IsUnitIn R (algebraMap k K τ.ϖ) := (hd.cen.2 _ (hτR hmem)).2.1 hlt
      have hlt₁ : η₁.v (algebraMap k K τ.ϖ) < 1 := (hE.cen.2 _ (hτR hmem)).2.2 hnu
      rw [h τ.ϖ τ.ϖne] at hlt₁
      exact lt_irrefl _ hlt₁
  have hVs := hVS (toRatFunc k K) RatFunc.X K₀ χ isPurelyTranscendentalBy_toRatFunc_X hd.vars
  refine ⟨η₁p, A, R₁, LocalPresentation.mk (Fintype.card τ.CoordIndex) ψ hψ.1 RatFunc.X (τ.isMultiplicative ∘ e.symm) hψ.2.2 (mapsFieldOfDefinitionToPowerSeries_of_isScaledExtension isPurelyTranscendentalBy_toRatFunc_X hqlr hψ), e, hU,
    { val := htop
      nt := ⟨RatFunc.X, RatFunc.X_ne_zero, by rw [hvX]; exact hm1⟩
      ground := fun c => by rw [← (toRatFunc k K).commutes c, hres]; exact hgr₁ c
      fg := fg_adjoin_image_insert (toRatFunc k K) hAFG RatFunc.X
      frac := hA₁frac
      mem := hR₁sp
      cen := hcen₁
      vars := hVs.1
      exists_isTorusPresentation := fun i => ?_
      fam := fun p' hp' => ?_ }, hVs.2,
    hBallGaussPointProperties.ballExt (toRatFunc k K) ![RatFunc.X] ![m₀] η₁ η₁p isPurelyTranscendentalBy_toRatFunc_X (fun a => by rw [Fin.fin_one_eq_zero a]; simpa using hm0)
      hgext hE.top (isInvariantUnderEtaleBall_of_isInvariantUnderPolydisc τ hm0 hIn.ball hE.fixq), hA_R, hB.mid hRsp hAR_le hA_R, hψ, rfl⟩
  · induction i using Fin.lastCases with
    | last =>
      refine ⟨torusPresentation hPowerSeriesExtensionProperties hlev isPurelyTranscendentalBy_toRatFunc_X, List.mem_append_right _ (List.mem_cons_self ..), (0 : Fin 1), fun f hf => ?_, fun i' => ?_⟩
      · rw [IntermediateField.mem_map] at hf
        obtain ⟨g, -, rfl⟩ := hf
        exact torusPresentation_expansion_apply hPowerSeriesExtensionProperties hlev isPurelyTranscendentalBy_toRatFunc_X g
      · induction i' using Fin.lastCases with
        | last => rw [Fin.snoc_last, if_pos rfl]; exact torusPresentation_expansion_variable hPowerSeriesExtensionProperties hlev isPurelyTranscendentalBy_toRatFunc_X
        | cast a => rw [Fin.snoc_castSucc, if_neg (Fin.castSucc_ne_last a)]; exact torusPresentation_expansion_apply hPowerSeriesExtensionProperties hlev isPurelyTranscendentalBy_toRatFunc_X _
    | cast b =>
      obtain ⟨q', hq', ht⟩ := hd.exists_torus b
      exact ⟨extendPresentation hGE isPurelyTranscendentalBy_toRatFunc_X q', List.mem_append_left _ (List.mem_map_of_mem hq'), isTorusPresentation_extendPresentation hGE isPurelyTranscendentalBy_toRatFunc_X K₀ χ b q' ht⟩
  · rcases List.mem_append.1 hp' with h | h
    · obtain ⟨q', hq', rfl⟩ := List.mem_map.1 h
      obtain ⟨S', hS'⟩ := hd.fam q' hq'
      exact ⟨_, isFamilyAt_extendPresentation hGE hAW hU q' hS' (hE.cen.2 _ (hIn.T_mem q' hq')).1 (hE.fixes_presentations q' hq')⟩
    · rcases List.mem_cons.1 h with h | h
      · subst h
        exact ⟨A₁, isFamilyAt_torusPresentation hGE hPowerSeriesExtensionProperties hlev hU A hA₁R₁ hA₁frac τ.coord (isSeparablyGenerated_coord hR τ)⟩
      · rw [List.mem_singleton] at h; subst h
        exact ⟨S, hfamφ⟩

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.DirectionConclusionOfNotBallInvariant
