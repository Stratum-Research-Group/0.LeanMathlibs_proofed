import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.BallGroupLawCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.RenameVariables
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.MonomialsOfFramedRings
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.AlgebraMapSupport
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.BallGaussPointProperties
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

section
variable {σ : Type}

theorem rescale_C (w : σ → K) (a : K) : rescale w (C a : MvPowerSeries σ K) = C a := by
  classical
  ext d
  rw [coeff_rescale, coeff_C]
  split_ifs with h
  · subst h; simp
  · simp

theorem rescale_X (w : σ → K) (j : σ) : rescale w (X j : MvPowerSeries σ K) = C (w j) * X j := by
  classical
  ext d
  rw [coeff_rescale, coeff_C_mul, coeff_X]
  split_ifs with h
  · subst h; simp
  · simp

def rescaleComp (w : σ → K) (q : PowerSeriesHom vk K σ) : PowerSeriesHom vk K σ where
  toRingHom := (rescale w).comp q.toRingHom
  commutes' := by
    intro c
    show rescale w (q (algebraMap k K c)) = algebraMap k (MvPowerSeries σ K) c
    rw [q.commutes, MvPowerSeries.algebraMap_apply, rescale_C]

theorem rescaleComp_apply (w : σ → K) (q : PowerSeriesHom vk K σ) (f : K) : rescaleComp w q f = rescale w (q f) := rfl

end

def unframe {η : SeminormPoint vk K} (C : FramedSemistableRing η) : FramedSemistableRing η where
  r := C.r
  c := C.c + C.s
  d := C.d
  R := C.R
  x := C.x
  y := Fin.append C.y C.x'
  W := C.W
  pt := C.pt
  cen := C.cen
  x_ne := C.x_ne
  ϖ := C.ϖ
  ϖne := C.ϖne
  ϖlt := C.ϖlt
  x0 := C.x0
  maxl := by
    rw [Set.range_eq_empty (fun _ : Fin 0 => (1 : K)), Set.union_empty]; exact SemistableChartLogCoordinates.nonunitsIn_ring_eq_span C
  res := C.res
  sep := C.sep
  dim := by rw [C.dim]; congr 1; omega

theorem exists_coeff_pos_of_numFrame_eq_zero (hRS : SemistableChartLogCoordinates vk) (hSA : CoeffSpanProperties vk) (hPowerSeriesExtension : PowerSeriesExtensionProperties vk) (hK : CoeffPreservationProperties vk) (hML : LogCharts.TaylorStableIdealEqSpanTerms vk)
    {η : SeminormPoint vk K} (Cr : FramedSemistableRing η) (hs : Cr.s = 0) (q : PowerSeriesHom vk K Cr.CoordIndex) (hb : IsTranslationBall vk q Cr.coord Cr.isMultiplicative)
    (hx : ∀ i, IsUnitIn η.R (Cr.x i)) {f : K} (hf : f ∈ Cr.R) (hf0 : f ≠ 0) :
    ∃ d, 0 < η.v (coeff d (q f)) := by
  classical
  haveI : IsEmpty (Fin Cr.s) := by rw [hs]; infer_instance
  have hqR : MapsCoeffsInto q Cr.R := (preservesCoordinates_ball hRS hPowerSeriesExtension Cr q hb).1
  set S : Set K := coeffSet q {f} with hS
  set I : Set K := span Cr.R S with hI
  have hSR : S ⊆ Cr.R := by
    rintro _ ⟨g, hg, d, rfl⟩
    rw [Set.mem_singleton_iff] at hg; subst hg
    exact hqR g hf d
  have hgl : ∀ s ∈ S, HasCoeffsIn (span Cr.R S) (q s) := by
    rintro _ ⟨g, hg, d, rfl⟩ e
    rw [Set.mem_singleton_iff] at hg; subst hg
    rw [← PushedValuationInvariant.coeff_composeExpansions, PushedValuationInvariant.composeExpansions_self_eq_subst_ballGroupLaw hSA hPowerSeriesExtension q Cr.coord Cr.isMultiplicative hb g]
    refine hSA.coefIn_subst (hasCoeffsInWithoutConstant_ballGroupLaw Cr.R Cr.isMultiplicative) (fun d' => ?_) _
    exact Submodule.subset_span ⟨g, rfl, d', rfl⟩
  have hIk : ∀ g ∈ I, HasCoeffsIn I (q g) := hK.kspan q hqR hgl
  have hIdealSubset : I ⊆ Cr.R := span_subset hSR
  have hII : span Cr.R I = I := by
    show ((Submodule.span Cr.R (Submodule.span Cr.R S : Set K)) : Set K) = _
    rw [Submodule.span_eq]; rfl
  let L : LogCoordinates Cr.R {algebraMap k K Cr.ϖ * ∏ j, Cr.x' j} := SemistableChartLogCoordinates.logCoordOfSemistable Cr _ hs rfl
  let e : Cr.CoordIndex ≃ Fin Cr.r ⊕ Fin Cr.c ⊕ Fin Cr.d :=
    Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _) (Equiv.sumEmpty _ _))
  have hb' := DirectionConclusionOfNotBallInvariant.RenameVariables.isTranslationBall_renameVariables e hb
  have hT : IsLogTranslation L 1 (DirectionConclusionOfNotBallInvariant.RenameVariables.renameVariables e q) :=
    ⟨fun i => (hb'.2.2.2.1 (Sum.inl i)).trans (if_pos rfl),
      fun i => (hb'.2.2.2.1 (Sum.inr (Sum.inl i))).trans (if_neg (by exact Bool.false_ne_true)),
      fun i => (hb'.2.2.2.1 (Sum.inr (Sum.inr i))).trans (if_neg (by exact Bool.false_ne_true))⟩
  have hIk' : ∀ g ∈ I, HasCoeffsIn I (DirectionConclusionOfNotBallInvariant.RenameVariables.renameVariables e q g) := by
    intro g hg d
    rw [DirectionConclusionOfNotBallInvariant.RenameVariables.renameVariables_apply, DirectionConclusionOfNotBallInvariant.RenameVariables.coeff_rename_equiv]; exact hIk g hg _
  have hMI := hML K (fun _ => {algebraMap k K Cr.ϖ * ∏ j, Cr.x' j}) Cr.R Cr.pt L (DirectionConclusionOfNotBallInvariant.RenameVariables.renameVariables e q) I hb'.1 hT hIdealSubset hII hIk'
  have hfI : f ∈ I := hSA.subset_coeffSpan (R := Cr.R) (τ := q) hb.1 (Set.mem_singleton f)
  have hex : ∃ m ∈ I, ∃ a ∈ L.monoid, a.1 ≠ 0 ∧ m = monomialTerm L.e a := by
    by_contra hne
    push_neg at hne
    have h0 : I ∩ {m | ∃ a ∈ L.monoid, a.1 ≠ 0 ∧ m = monomialTerm L.e a} = ∅ := by
      ext m; simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
      rintro hm ⟨a, ha, ha0, rfl⟩; exact hne _ hm a ha ha0 rfl
    rw [hMI, h0] at hfI
    change f ∈ Submodule.span Cr.R (∅ : Set K) at hfI
    rw [Submodule.span_empty, Submodule.mem_bot] at hfI
    exact hf0 hfI
  obtain ⟨m, hmI, a, ha, ha0, rfl⟩ := hex
  have hmU : IsUnitIn η.R (monomialTerm L.e a) := by
    show IsUnitIn η.R (algebraMap k K a.1 * ((∏ i, L.e i ^ a.2 i : Kˣ) : K))
    refine isUnitIn_mul ⟨η.algebraMap_mem_support a.1, (map_ne_zero _).2 ha0, ?_⟩ ?_
    · rw [← map_inv₀]; exact η.algebraMap_mem_support _
    · rw [Units.coe_prod]
      refine isUnitIn_prod _ _ fun i _ => ?_
      rw [Units.val_zpow_eq_zpow_val]
      exact isUnitIn_zpow (hx i) _
  by_contra hall
  push_neg at hall
  have hz := toFun_eq_zero_of_mem_span η Cr.cen.1 (S := S) (fun s hs => by
    obtain ⟨g, hg, d, rfl⟩ := hs
    rw [Set.mem_singleton_iff] at hg; subst hg
    exact ⟨Cr.cen.1 (hqR g hf d), le_antisymm (hall d) (η.nonneg _)⟩) _ hmI
  exact ((η.supp _ hz.1).1 hz.2) hmU

theorem exists_coeff_pos_of_ne_zero (hRS : SemistableChartLogCoordinates vk) (hSA : CoeffSpanProperties vk) (hPowerSeriesExtension : PowerSeriesExtensionProperties vk) (hK : CoeffPreservationProperties vk) (hML : LogCharts.TaylorStableIdealEqSpanTerms vk)
    {η : SeminormPoint vk K} (Cr : FramedSemistableRing η) (q : PowerSeriesHom vk K Cr.CoordIndex) (hb : IsTranslationBall vk q Cr.coord Cr.isMultiplicative)
    (hx : ∀ i, IsUnitIn η.R (Cr.x i)) {f : K} (hf : f ∈ Cr.R) (hf0 : f ≠ 0) :
    ∃ d, 0 < η.v (coeff d (q f)) := by
  classical
  obtain ⟨⟨q₂, hb₂, hk₂⟩, -, -⟩ := hRS.ball (unframe Cr)
  obtain ⟨d, hd⟩ := exists_coeff_pos_of_numFrame_eq_zero hRS hSA hPowerSeriesExtension hK hML (unframe Cr) rfl q₂ hb₂ hx hf hf0
  let e : (unframe Cr).CoordIndex ≃ Cr.CoordIndex := Equiv.sumCongr (Equiv.refl (Fin Cr.r))
    (((Equiv.sumCongr finSumFinEquiv.symm (Equiv.sumEmpty (Fin Cr.d) (Fin 0))).trans
      (Equiv.sumAssoc (Fin Cr.c) (Fin Cr.s) (Fin Cr.d))).trans (Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _)))
  let w : Cr.CoordIndex → K := Sum.elim (fun _ => 1) (Sum.elim (fun _ => 1) (Sum.elim (fun _ => 1) Cr.x'))
  have hb' := DirectionConclusionOfNotBallInvariant.RenameVariables.isTranslationBall_renameVariables e hb₂
  have hq : q = rescaleComp w (DirectionConclusionOfNotBallInvariant.RenameVariables.renameVariables e q₂) := by
    refine hPowerSeriesExtension.uniq Cr.coord q _ hb.2.1 (fun g => ?_) ?_
    · rw [hb.1 g, rescaleComp_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale, coeff_zero_eq_constantCoeff_apply, hb'.1 g]
      simp
    · rintro (a | a | a | a)
      · have h1 : DirectionConclusionOfNotBallInvariant.RenameVariables.renameVariables e q₂ (Cr.x a) = C (Cr.x a) * (1 + C 1 * X (Sum.inl a)) :=
          (hb'.2.2.2.1 (Sum.inl a)).trans (if_pos rfl)
        refine ((hb.2.2.2.1 (Sum.inl a)).trans (if_pos rfl)).trans ?_
        show _ = rescale w (DirectionConclusionOfNotBallInvariant.RenameVariables.renameVariables e q₂ (Cr.x a))
        rw [h1]
        simp only [map_mul, map_add, map_one, rescale_C, rescale_X, one_mul]
        show C (Cr.x a) * (1 + X (Sum.inl a)) = C (Cr.x a) * (1 + C 1 * X (Sum.inl a))
        rw [map_one, one_mul]
      · have h1 : DirectionConclusionOfNotBallInvariant.RenameVariables.renameVariables e q₂ (Fin.append Cr.y Cr.x' (Fin.castAdd Cr.s a)) =
            C (Fin.append Cr.y Cr.x' (Fin.castAdd Cr.s a)) + C 1 * X (Sum.inr (Sum.inl a)) :=
          (hb'.2.2.2.1 (Sum.inr (Sum.inl a))).trans (if_neg (by exact Bool.false_ne_true))
        rw [Fin.append_left] at h1
        refine ((hb.2.2.2.1 (Sum.inr (Sum.inl a))).trans (if_neg (by exact Bool.false_ne_true))).trans ?_
        show _ = rescale w (DirectionConclusionOfNotBallInvariant.RenameVariables.renameVariables e q₂ (Cr.y a))
        rw [h1]
        simp only [map_mul, map_add, map_one, rescale_C, rescale_X, one_mul]
        show C (Cr.y a) + X (Sum.inr (Sum.inl a)) = C (Cr.y a) + C 1 * X (Sum.inr (Sum.inl a))
        rw [map_one, one_mul]
      · have h1 : DirectionConclusionOfNotBallInvariant.RenameVariables.renameVariables e q₂ (Cr.W a) = C (Cr.W a) + C 1 * X (Sum.inr (Sum.inr (Sum.inl a))) :=
          (hb'.2.2.2.1 (Sum.inr (Sum.inr (Sum.inl a)))).trans (if_neg (by exact Bool.false_ne_true))
        refine ((hb.2.2.2.1 (Sum.inr (Sum.inr (Sum.inl a)))).trans (if_neg (by exact Bool.false_ne_true))).trans ?_
        show _ = rescale w (DirectionConclusionOfNotBallInvariant.RenameVariables.renameVariables e q₂ (Cr.W a))
        rw [h1]
        simp only [map_mul, map_add, map_one, rescale_C, rescale_X, one_mul]
        show C (Cr.W a) + X (Sum.inr (Sum.inr (Sum.inl a))) = C (Cr.W a) + C 1 * X (Sum.inr (Sum.inr (Sum.inl a)))
        rw [map_one, one_mul]
      · have h1 : DirectionConclusionOfNotBallInvariant.RenameVariables.renameVariables e q₂ (Fin.append Cr.y Cr.x' (Fin.natAdd Cr.c a)) =
            C (Fin.append Cr.y Cr.x' (Fin.natAdd Cr.c a)) + C 1 * X (Sum.inr (Sum.inr (Sum.inr a))) :=
          (hb'.2.2.2.1 (Sum.inr (Sum.inr (Sum.inr a)))).trans (if_neg (by exact Bool.false_ne_true))
        rw [Fin.append_right] at h1
        refine ((hb.2.2.2.1 (Sum.inr (Sum.inr (Sum.inr a)))).trans (if_pos rfl)).trans ?_
        show _ = rescale w (DirectionConclusionOfNotBallInvariant.RenameVariables.renameVariables e q₂ (Cr.x' a))
        rw [h1]
        simp only [map_mul, map_add, map_one, rescale_C, rescale_X, one_mul]
        show C (Cr.x' a) * (1 + X (Sum.inr (Sum.inr (Sum.inr a)))) =
          C (Cr.x' a) + C (Cr.x' a) * X (Sum.inr (Sum.inr (Sum.inr a)))
        rw [mul_add, mul_one]
  have hcU : IsUnitIn η.R (coeff d (q₂ f)) := by
    by_contra hn
    rw [(η.supp _ (Cr.cen.1 (hk₂.1 f hf d))).2 hn] at hd
    exact lt_irrefl _ hd
  have hwU : ∀ i, IsUnitIn η.R (w i) := by
    rintro (a | a | a | a)
    exacts [isUnitIn_one _, isUnitIn_one _, isUnitIn_one _, Cr.x'unit a]
  refine ⟨Finsupp.equivMapDomain e d, ?_⟩
  rw [hq, rescaleComp_apply, coeff_rescale, DirectionConclusionOfNotBallInvariant.RenameVariables.coeff_renameVariables]
  have hpU : IsUnitIn η.R ((Finsupp.equivMapDomain e d).prod fun s m => w s ^ m) :=
    isUnitIn_prod _ _ fun i _ => isUnitIn_pow (hwU i) _
  have hU := isUnitIn_mul hpU hcU
  exact lt_of_le_of_ne (η.nonneg _) (fun h0 => (η.supp _ hU.1).1 h0.symm hU)

theorem support_eq_top_of_isInvariantUnderPolydisc (hB : SpecLocalizationProperties vk) (hRS : SemistableChartLogCoordinates vk) (hSA : CoeffSpanProperties vk) (hPowerSeriesExtension : PowerSeriesExtensionProperties vk) (hK : CoeffPreservationProperties vk) (hML : LogCharts.TaylorStableIdealEqSpanTerms vk)
    {η : SeminormPoint vk K} (Cr : FramedSemistableRing η) (q : PowerSeriesHom vk K Cr.CoordIndex) (r : ℝ) (hb : IsTranslationBall vk q Cr.coord Cr.isMultiplicative)
    (hx : ∀ i, IsUnitIn η.R (Cr.x i)) (hr : 0 < r) (hfix : IsInvariantUnderPolydisc η (fun _ => r) q) : η.R = ⊤ := by
  obtain ⟨-, -, hfrac, -⟩ := hB.pt Cr.pt
  refine eq_top_iff.2 fun z _ => ?_
  obtain ⟨a, ha, b, hb', hb0, rfl⟩ := hfrac z
  have hbR : b ∈ η.R := Cr.cen.1 hb'
  have hbU : IsUnitIn η.R b := by
    obtain ⟨d, hd⟩ := exists_coeff_pos_of_ne_zero hRS hSA hPowerSeriesExtension hK hML Cr q hb hx hb' hb0
    have h1 := (hfix b hbR).2 d
    by_contra hn
    have h0 := (η.supp b hbR).2 hn
    rw [h0] at h1
    have := mul_pos hd (radiusPow_pos hr d)
    linarith
  rw [div_eq_mul_inv]
  exact η.R.mul_mem (Cr.cen.1 ha) hbU.2.2

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.BallGaussPointProperties
