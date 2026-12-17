import Desingularization.SemistableReduction.PolydiscInvariance.GaussExtensionToRatFunc
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.DirectionConclusionOfNotInvariantBall
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.CubeTranslations
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem spansFractionField_top : SpansFractionField (⊤ : Subalgebra k K) := fun x => ⟨x, trivial, 1, trivial, one_ne_zero, by simp⟩

theorem exists_torusInvariantData_of_isMaximalFixingPush (hB : SubalgebraSpectrumProperties k) (hExistsCenterOfBoundedSubalgebra : ExistsCenterOfBoundedSubalgebra k) (hVS : VarsSnocTrdeg k) (hGE : GaussExtensionProperties k) (hDeformationExtensionProperties : DeformationExtensionProperties k) (hAW : CarriedDeformationsSeparablyAlgebraic k)
    (hBC : ScaledBallCarried k) (hWeightedBoundProperties : WeightedBoundProperties k) (hR : RegularChartLogCoordCorrespondence k) (hBallGaussPointProperties : BallGaussPointProperties k)
    {j : ℕ} (K₀ : IntermediateField k K) (χ : Fin j → K) (η : Desingularization.LogRegularModels.SeminormPoint k K) (R : Subalgebra k K) (P : List (LocalPresentation k K))
    (p : K) (Γ : Type) (σ : Γ → LogCoordinateSystem η) (α : ∀ γ, (σ γ).CoordinateIndex → SeriesAlgHom k K Unit) (gen : ∀ γ, (σ γ).CoordinateIndex → Prop)
    (D m : ℝ) (τ : LogCoordinateSystem η) (q : SeriesAlgHom k K τ.CoordinateIndex)
    (hIn : DirectionHypotheses K₀ χ η R P p σ α gen D m τ q) {M : ℕ} {m₀ : ℝ} {η₁ : Desingularization.LogRegularModels.SeminormPoint k K} (hE : IsMaximalFixingPush η R P q (p ^ M) m₀ η₁)
    (hm0 : 0 < m₀) (hm1 : m₀ < 1) :
    ∃ (η₁p : Desingularization.LogRegularModels.SeminormPoint k (RatFunc K)) (A : Subalgebra k K) (R₁ : Subalgebra k (RatFunc K)) (φP : LocalPresentation k (RatFunc K))
      (e : τ.CoordinateIndex ≃ Fin φP.N),
      IsGaussExtensionToRatFunc η₁ m₀ η₁p R₁ R ∧
      TorusInvariantData (K₀.map (toRatFunc k K)) (Fin.snoc (α := fun _ => RatFunc K) (fun a => toRatFunc k K (χ a)) RatFunc.X) η₁p
        (Algebra.adjoin k (toRatFunc k K '' (A : Set K) ∪ {RatFunc.X})) R₁
        (P.map (extendPresentation hGE isPureTranscendentalExtension_toRatFunc) ++ [torusPresentation hDeformationExtensionProperties isPureTranscendentalExtension_toRatFunc, φP]) ∧
      Algebra.trdeg k (K₀.map (toRatFunc k K)) = Algebra.trdeg k K₀ ∧ IsInvariantUnderBall η₁p ∧ A ≤ R ∧ R ∈ Desingularization.LogRegularModels.spec A ∧
      IsScaledExtension (toRatFunc k K) RatFunc.X (VariableRenaming.rename e q) φP.τ ∧ φP.T = RatFunc.X := by
  classical
  have hd := hIn.data
  obtain ⟨A_R, hAR, hRsp⟩ := hd.pt
  obtain ⟨-, -, A_τ, h0, hAτfg, hτsp, hstd, hh0⟩ := hR.ball τ
  obtain ⟨sR, hsR⟩ := hAR.1
  obtain ⟨sτ, hsτ⟩ := id hAτfg
  set A : Subalgebra k K := Algebra.adjoin k ((sR : Set K) ∪ sτ ∪ {h0⁻¹}) with hAdef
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
  have hfr : SpansFractionField η₁.R := by rw [hE.top]; exact spansFractionField_top
  obtain ⟨η₁p, hgext, -⟩ := hGE.ex (toRatFunc k K) ![RatFunc.X] ![m₀] η₁ isPureTranscendentalExtension_toRatFunc hfr (fun a => by
    rw [Fin.fin_one_eq_zero a]; simpa using hm0)
  have htop : η₁p.R = ⊤ := ((hGE.top isPureTranscendentalExtension_toRatFunc hgext (fun a => by rw [Fin.fin_one_eq_zero a]; simpa using hm0)).1).2 hE.top
  have hres : ∀ f, η₁p.v (toRatFunc k K f) = η₁.v f := fun f => (hgext.1.2 f).symm
  have hvX : η₁p.v RatFunc.X = m₀ := by simpa using hgext.2.2.1 0
  set A₁ := Algebra.adjoin k (toRatFunc k K '' (A : Set K) ∪ {RatFunc.X}) with hA₁def
  have hA₁le : A₁ ≤ normLeOne η₁p htop := by
    refine Algebra.adjoin_le ?_
    rintro _ (⟨a, ha, rfl⟩ | hx)
    · show η₁p.v (toRatFunc k K a) ≤ 1
      rw [hres]; exact (hE.cen.2 a (hA_R ha)).1
    · rw [Set.mem_singleton_iff] at hx; subst hx
      show η₁p.v RatFunc.X ≤ 1
      rw [hvX]; exact hm1.le
  have hA₁frac : SpansFractionField A₁ := PureTranscendentalExtension.spansFractionField_of_isPureTranscendentalExtension (toRatFunc k K) ![RatFunc.X] isPureTranscendentalExtension_toRatFunc A_R hAR.2.1 A₁
    (fun f hf => Algebra.subset_adjoin (Or.inl ⟨f, hAR_le hf, rfl⟩))
    (fun a => Algebra.subset_adjoin (Or.inr (by rw [Fin.fin_one_eq_zero a]; rfl)))
  obtain ⟨R₁, hR₁sp, hcen₁⟩ := hExistsCenterOfBoundedSubalgebra η₁p A₁ htop hA₁frac (fun f hf => hA₁le hf)
  have hR₁loc : IsLocalSubalgebra R₁ := (hB.spec_iff.1 hR₁sp).1
  have hA₁R₁ : A₁ ≤ R₁ := (hB.spec_iff.1 hR₁sp).2.1
  have hXR₁ : RatFunc.X ∈ R₁ := hA₁R₁ (Algebra.subset_adjoin (Or.inr rfl))
  have hiA : ∀ a ∈ A, toRatFunc k K a ∈ A₁ := fun a ha => Algebra.subset_adjoin (Or.inl ⟨a, ha, rfl⟩)
  have hdom := dominates_map_of_hasCenter (toRatFunc k K) hres hE.cen hcen₁ (hB.spec_iff.1 hRsp).2 (fun a ha => hA₁R₁ (hiA a (hAR_le ha)))
  have hU : IsGaussExtensionToRatFunc η₁ m₀ η₁p R₁ R := ⟨hgext, htop, hE.top, hres, hvX, hcen₁, hR₁loc, hdom, hXR₁, hm0⟩
  set e := Fintype.equivFin τ.CoordinateIndex
  have hb := VariableRenaming.isCoordinateBall_rename e hIn.ball
  obtain ⟨N₀, hN⟩ := hBC (VariableRenaming.rename e q) (τ.coord ∘ e.symm) (τ.isMonomialIndex ∘ e.symm) A_τ h0 hb hAτfg (isStandardEtale_rename e hstd)
  obtain ⟨-, hK⟩ := hN N₀ le_rfl
  have hh0R : h0 ∈ R := hτR hh0.1
  have hh0v : η₁.v h0 = 1 := ExtendedPresentation.toFun_eq_one_of_isUnitIn hE.cen ⟨hh0R, hh0.2.1, hτR hh0.2.2⟩
  have hgenS : RatFunc.X / toRatFunc k K h0 ^ N₀ ∈ A₁ := by
    rw [div_eq_mul_inv, ← inv_pow, ← map_inv₀]
    exact A₁.mul_mem (Algebra.subset_adjoin (Or.inr rfl)) (A₁.pow_mem (hiA _ hh0A) _)
  set S := Algebra.adjoin k (toRatFunc k K '' (A_τ : Set K) ∪ {RatFunc.X / toRatFunc k K h0 ^ N₀}) with hSdef
  have hSR₁ : S ≤ R₁ := by
    refine Algebra.adjoin_le ?_
    rintro _ (⟨a, ha, rfl⟩ | hx)
    · exact hA₁R₁ (hiA a (hAτ_le ha))
    · rw [Set.mem_singleton_iff] at hx; subst hx; exact hA₁R₁ hgenS
  have hvS : η₁p.v (RatFunc.X / toRatFunc k K h0 ^ N₀) = m₀ := by
    have hne : toRatFunc k K h0 ^ N₀ ≠ 0 := pow_ne_zero _ ((map_ne_zero_iff _ (toRatFunc k K).toRingHom.injective).2 hh0.2.1)
    rw [PureTranscendentalExtension.toFun_div η₁p htop _ _ hne, PureTranscendentalExtension.toFun_pow η₁p htop, hres, hh0v, one_pow, div_one, hvX]
  have hnu : RatFunc.X / toRatFunc k K h0 ^ N₀ ∈ Desingularization.LogRegularModels.nonUnits R₁ := by
    refine ⟨hA₁R₁ hgenS, fun hu => ?_⟩
    have := ExtendedPresentation.toFun_eq_one_of_isUnitIn hcen₁ hu
    rw [hvS] at this; linarith
  obtain ⟨⟨ψ, hψ⟩, hall⟩ := hK (RatFunc K) (toRatFunc k K) RatFunc.X R₁ isPureTranscendentalExtension_toRatFunc hR₁loc hSR₁ hnu
  have hcar := (hall ψ hψ).1
  have hSfrac : SpansFractionField S := by
    have hV' := PureTranscendentalExtension.isPureTranscendentalExtension_div (toRatFunc k K) RatFunc.X (h0 ^ N₀) isPureTranscendentalExtension_toRatFunc (pow_ne_zero _ hh0.2.1)
    refine PureTranscendentalExtension.spansFractionField_of_isPureTranscendentalExtension (toRatFunc k K) _ hV' A_τ (spansFractionField_of_isLocalizationOf (hB.spec_iff.1 hτsp).2 (hB.pt τ.pt).2.2.1) S
      (fun f hf => Algebra.subset_adjoin (Or.inl ⟨f, hf, rfl⟩)) (fun a => ?_)
    rw [Fin.fin_one_eq_zero a]
    exact Algebra.subset_adjoin (Or.inr (by simp [map_pow]))
  have hfamφ := isFamilyAt_mk_of_isScaledExtension hGE hDeformationExtensionProperties hWeightedBoundProperties hU hm1.le (VariableRenaming.rename e q) (τ.coord ∘ e.symm) (τ.isMonomialIndex ∘ e.symm) hb
    (isInvariantUnderPolydisc_rename e hE.fixq) S ψ hψ hcar hSfrac
  have hVs := hVS (toRatFunc k K) RatFunc.X K₀ χ isPureTranscendentalExtension_toRatFunc hd.vars
  refine ⟨η₁p, A, R₁, LocalPresentation.mk (Fintype.card τ.CoordinateIndex) ψ hψ.1 RatFunc.X (τ.isMonomialIndex ∘ e.symm) hψ.2.2, e, hU,
    { val := htop
      nt := ⟨RatFunc.X, RatFunc.X_ne_zero, by rw [hvX]; exact hm1⟩
      fg := fg_adjoin_image_union_singleton (toRatFunc k K) hAFG RatFunc.X
      frac := hA₁frac
      mem := hR₁sp
      cen := hcen₁
      vars := hVs.1
      exists_isCoordinateTorus := fun i => ?_
      fam := fun p' hp' => ?_ }, hVs.2,
    hBallGaussPointProperties.ballExt (toRatFunc k K) ![RatFunc.X] ![m₀] η₁ η₁p isPureTranscendentalExtension_toRatFunc (fun a => by rw [Fin.fin_one_eq_zero a]; simpa using hm0)
      hgext hE.top (isInvariantUnderBall_of_isInvariantUnderPolydisc τ hm0 hIn.ball hE.fixq), hA_R, hB.mid hRsp hAR_le hA_R, hψ, rfl⟩
  · induction i using Fin.lastCases with
    | last =>
      refine ⟨torusPresentation hDeformationExtensionProperties isPureTranscendentalExtension_toRatFunc, List.mem_append_right _ (List.mem_cons_self ..), (0 : Fin 1), fun f hf => ?_, fun i' => ?_⟩
      · rw [IntermediateField.mem_map] at hf
        obtain ⟨g, -, rfl⟩ := hf
        exact torusPresentation_expand_algHom hDeformationExtensionProperties isPureTranscendentalExtension_toRatFunc g
      · induction i' using Fin.lastCases with
        | last => rw [Fin.snoc_last, if_pos rfl]; exact torusPresentation_expand_var hDeformationExtensionProperties isPureTranscendentalExtension_toRatFunc
        | cast a => rw [Fin.snoc_castSucc, if_neg (Fin.castSucc_ne_last a)]; exact torusPresentation_expand_algHom hDeformationExtensionProperties isPureTranscendentalExtension_toRatFunc _
    | cast b =>
      obtain ⟨q', hq', ht⟩ := hd.exists_torus b
      exact ⟨extendPresentation hGE isPureTranscendentalExtension_toRatFunc q', List.mem_append_left _ (List.mem_map_of_mem hq'), isCoordinateTorus_extendPresentation hGE isPureTranscendentalExtension_toRatFunc K₀ χ b q' ht⟩
  · rcases List.mem_append.1 hp' with h | h
    · obtain ⟨q', hq', rfl⟩ := List.mem_map.1 h
      obtain ⟨S', hS'⟩ := hd.fam q' hq'
      exact ⟨_, isFamilyAt_extendPresentation hGE hAW hU q' hS' (hE.cen.2 _ (hIn.T_mem q' hq')).1 (hE.fixes_presentations q' hq')⟩
    · rcases List.mem_cons.1 h with h | h
      · subst h
        exact ⟨A₁, isFamilyAt_torusPresentation hGE hDeformationExtensionProperties hU A hA₁R₁ hA₁frac τ.coord (isSeparablyGenerated_coord hR τ)⟩
      · rw [List.mem_singleton] at h; subst h
        exact ⟨S, hfamφ⟩

end Desingularization.SemistableReduction.CubeTranslations.DirectionConclusionOfNotInvariantBall
