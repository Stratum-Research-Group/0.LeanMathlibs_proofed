import Foliation.AllRanks.Local.Slicing.PowerSeriesInclusionFibre
import Foliation.AllRanks.Local.Slicing.NewChartGGDescent
import Foliation.AllRanks.Local.Slicing.VectorFieldTransportFormula
import Foliation.AllRanks.Local.Slicing.EnlargementDerivationChartLayer
import Foliation.AllRanks.Local.GoodLocus.StronglyGoodFlatBaseChange
import Foliation.AllRanks.Local.GoodLocus.TransversalField

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing MvPowerSeries Statement.RationalCharts Slicing CodimOne.Local GoodLocus

section Inv

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem isInvolutive_logFoliationOn (K : IntermediateField k E) (F : Submodule K (Derivation k K K))
    (hF : ∀ θ ∈ extendedFoliation K F, ∀ η ∈ extendedFoliation K F, ⁅θ, η⁆ ∈ extendedFoliation K F) (O : Subalgebra k E) {ι : Type*} (x : ι → O) :
    IsInvolutive (logFoliationOn K F O x) := by
  intro X hX Y hY
  rw [logFoliationOn, Submodule.mem_inf] at hX hY ⊢
  refine ⟨fun i => ?_, ?_⟩
  · obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp (hX.1 i)
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp (hY.1 i)
    rw [Derivation.commutator_apply, ← ha, ← hb, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, ← ha, ← hb]
    exact Ideal.mem_span_singleton'.mpr ⟨X b + b * a - (Y a + a * b), by ring⟩
  · obtain ⟨θ, hθ, hθX⟩ := hX.2
    obtain ⟨η, hη, hηY⟩ := hY.2
    refine ⟨⁅θ, η⁆, hF θ hθ η hη, fun s => ?_⟩
    rw [Derivation.commutator_apply, Derivation.commutator_apply, hηY s, hθX s, hθX (Y s), hηY (X s)]
    simp

end Inv

section Q

variable {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E] {D : UniformizationData k Ω E} {P : SliceChoices D} (Q : SliceLiftChoices P)

noncomputable def sliceToCompletionHom : Q.sliceChart.R →+* SliceCompletionWithVariable Q.sliceChart := Q.completionInclusion.comp Q.sliceCompletionMap

variable {Q}

theorem derivation_ext_on_slice_and_adjoinedVar (hk : ∀ c ∈ Q.sliceChart.κ, c ∈ Q.sliceChart.R) (hc : IsCompletionMap Q.sliceChart Q.sliceCompletionMap) (hincl : IsSliceCompletionInclusion Q.sliceChart Q.completionInclusion)
    (T T' : Derivation k (SliceCompletionWithVariable Q.sliceChart) (SliceCompletionWithVariable Q.sliceChart)) (h1 : ∀ z, T (sliceToCompletionHom Q z) = T' (sliceToCompletionHom Q z))
    (h2 : T (X none) = T' (X none)) : T = T' := by
  apply Foliation.AllRanks.Local.Slicing.mvPowerSeries_derivation_ext
  · intro c
    have e : (MvPowerSeries.C c : SliceCompletionWithVariable Q.sliceChart) = sliceToCompletionHom Q ⟨c, hk c c.2⟩ := by
      rw [sliceToCompletionHom, RingHom.comp_apply, hc.1 c (hk c c.2), hincl.2.1]
    rw [e, h1]
  · rintro (_ | v)
    · exact h2
    · have e : (X (some v) : SliceCompletionWithVariable Q.sliceChart) = sliceToCompletionHom Q (Q.sliceChart.vars v) := by
        rw [sliceToCompletionHom, RingHom.comp_apply, hc.2 v, hincl.1]
      rw [e, h1]

noncomputable def sliceDerivationExtend (hk : ∀ c ∈ Q.sliceChart.κ, c ∈ Q.sliceChart.R) (hH : IsHenselizationAtOrigin Q.sliceChart.κ Q.sliceChart.R Q.sliceChart.vars)
    (hc : IsCompletionMap Q.sliceChart Q.sliceCompletionMap) (th : Derivation k Q.sliceChart.R Q.sliceChart.R) : Derivation k (SliceCompletionWithVariable Q.sliceChart) (SliceCompletionWithVariable Q.sliceChart) :=
  optionVarDerivation (completionDerivation Q.sliceChart hk hH hc th) 0

variable (hk : ∀ c ∈ Q.sliceChart.κ, c ∈ Q.sliceChart.R) (hH : IsHenselizationAtOrigin Q.sliceChart.κ Q.sliceChart.R Q.sliceChart.vars) (hc : IsCompletionMap Q.sliceChart Q.sliceCompletionMap)
  (hincl : IsSliceCompletionInclusion Q.sliceChart Q.completionInclusion)

include hincl in
theorem sliceDerivationExtend_map (th : Derivation k Q.sliceChart.R Q.sliceChart.R) (z : Q.sliceChart.R) :
    sliceDerivationExtend hk hH hc th (sliceToCompletionHom Q z) = sliceToCompletionHom Q (th z) := by
  rw [sliceToCompletionHom, RingHom.comp_apply, RingHom.comp_apply, incl_eq_optionEquivLeft_symm_C Q hincl, incl_eq_optionEquivLeft_symm_C Q hincl, sliceDerivationExtend, optionVarDerivation_apply, optionVarDerivationFun_C,
    chartCompletionDerivation_cmp]

theorem sliceDerivationExtend_adjoinedVar (th : Derivation k Q.sliceChart.R Q.sliceChart.R) : sliceDerivationExtend hk hH hc th (X none) = 0 := by
  rw [sliceDerivationExtend, optionVarDerivation_apply, optionVarDerivationFun_X_none, map_zero]

include hincl in
theorem eq_sliceDerivationExtend (th : Derivation k Q.sliceChart.R Q.sliceChart.R) (T : Derivation k (SliceCompletionWithVariable Q.sliceChart) (SliceCompletionWithVariable Q.sliceChart))
    (h1 : ∀ z, T (sliceToCompletionHom Q z) = sliceToCompletionHom Q (th z)) (h2 : T (X none) = 0) : T = sliceDerivationExtend hk hH hc th :=
  derivation_ext_on_slice_and_adjoinedVar hk hc hincl T _ (fun z => by rw [h1, sliceDerivationExtend_map hk hH hc hincl]) (by rw [h2, sliceDerivationExtend_adjoinedVar])

include hincl in

theorem sliceDerivationExtend_mem_baseMaximalIdealExtended (th : Derivation k Q.sliceChart.R Q.sliceChart.R) (hth : ∀ a, th a ∈ Ideal.span (Set.range Q.sliceChart.vars)) (g : SliceCompletionWithVariable Q.sliceChart) :
    sliceDerivationExtend hk hH hc th g ∈ Foliation.AllRanks.Local.Slicing.idealOfSomeVars (W := ChartVars Q.sliceChart) (κ := Q.sliceChart.κ) := by
  apply Foliation.AllRanks.Local.Slicing.mem_idealOfSomeVars
  intro n
  rw [sliceDerivationExtend, optionVarDerivation_apply, optionVarDerivationFun, AlgEquiv.apply_symm_apply, MulZeroClass.zero_mul, add_zero, coeff_powerSeriesCoeffDerivation]
  set a := PowerSeries.coeff n (optionEquivLeft (ChartVars Q.sliceChart) Q.sliceChart.κ g)
  have hmem : completionDerivation Q.sliceChart hk hH hc th a ∈ varsIdeal (ChartVars Q.sliceChart) Q.sliceChart.κ := by
    set z := truncationEval Q.sliceChart hk 2 a
    have hz := truncationEval_sub_mem_pow hk hc 2 a
    have e : completionDerivation Q.sliceChart hk hH hc th a = Q.sliceCompletionMap (th z) - completionDerivation Q.sliceChart hk hH hc th (Q.sliceCompletionMap z - a) := by
      rw [map_sub, chartCompletionDerivation_cmp]; ring
    rw [e]
    refine sub_mem ?_ ?_
    · have h : Q.sliceCompletionMap (th z) ∈ varsIdeal (ChartVars Q.sliceChart) Q.sliceChart.κ ^ 1 :=
        chartMaximalIdeal_pow_le_comap_isCompletionMap hc 1 (by rw [pow_one, chartMaximalIdeal]; exact hth z)
      rwa [pow_one] at h
    · have := derivation_apply_mem_pow_of_mem_pow_succ (completionDerivation Q.sliceChart hk hH hc th) _ 1 _ hz
      rwa [pow_one] at this
  have h1 : completionDerivation Q.sliceChart hk hH hc th a ∈ varsIdeal (ChartVars Q.sliceChart) Q.sliceChart.κ ^ 1 := by rw [pow_one]; exact hmem
  have := (mem_varsIdeal_pow_iff 1 _).1 h1 0 (by simp)
  simpa using this

include hincl in

theorem adjoinedVarDerivation_map_completion_eq_zero (dU : Derivation k (SliceCompletionWithVariable Q.sliceChart) (SliceCompletionWithVariable Q.sliceChart)) (hdU : Q.IsSliceVariableDerivative dU) (w : ChartCompletion Q.sliceChart) :
    dU (Q.completionInclusion w) = 0 := by
  have e : dU = optionVarDerivation (0 : Derivation k (ChartCompletion Q.sliceChart) (ChartCompletion Q.sliceChart)) 1 := by
    apply Foliation.AllRanks.Local.Slicing.mvPowerSeries_derivation_ext
    · intro c
      rw [hdU.2.2.1, optionVarDerivation_apply, ← optionEquivLeft_symm_C_C, optionVarDerivationFun_C]
      simp
    · rintro (_ | v)
      · rw [hdU.1, optionVarDerivation_apply, optionVarDerivationFun_X_none, map_one]
      · rw [hdU.2.1, optionVarDerivation_apply, ← optionEquivLeft_symm_C_X, optionVarDerivationFun_C]
        simp
  rw [e, incl_eq_optionEquivLeft_symm_C Q hincl, optionVarDerivation_apply, optionVarDerivationFun_C]
  simp

include hk hc hincl in
theorem sliceToCompletionHom_algebraMap (c : k) : sliceToCompletionHom Q (algebraMap k Q.sliceChart.R c) = algebraMap k (SliceCompletionWithVariable Q.sliceChart) c := by
  have e : algebraMap k Q.sliceChart.R c = ⟨((algebraMap k Q.sliceChart.κ c : Q.sliceChart.κ) : Q.sliceAmbient), hk _ (algebraMap k Q.sliceChart.κ c).2⟩ :=
    Subtype.ext rfl
  rw [e, sliceToCompletionHom, RingHom.comp_apply, hc.1 _ _, hincl.2.1, MvPowerSeries.algebraMap_apply]

include hk hH hc hincl in
theorem flat_sliceToCompletionHom : (sliceToCompletionHom Q).Flat := by
  haveI hreg : IsRegularLocalRing Q.sliceChart.R := isRegularLocalRing_hensOrigin hH
  obtain ⟨-, hHL, -, hspan, -⟩ := id hH
  have h1 : ∀ (z : Q.sliceChart.R) (n : ℕ), Q.sliceCompletionMap z ∈ varsIdeal (ChartVars Q.sliceChart) Q.sliceChart.κ ^ n ↔ z ∈ maximalIdeal Q.sliceChart.R ^ n := by
    intro z n
    constructor
    · intro h
      have := (isCompletionMap_reflects_mem_of_isHenselizationAtOrigin hH hc).1 z n h
      rwa [chartMaximalIdeal, hspan] at this
    · intro h
      exact chartMaximalIdeal_pow_le_comap_isCompletionMap hc n (by rw [chartMaximalIdeal, hspan]; exact h)
  have h2 : ∀ (f : ChartCompletion Q.sliceChart) (n : ℕ), ∃ z, f - Q.sliceCompletionMap z ∈ varsIdeal (ChartVars Q.sliceChart) Q.sliceChart.κ ^ n := fun f n =>
    ⟨truncationEval Q.sliceChart hk n f, by rw [← neg_sub]; exact neg_mem (truncationEval_sub_mem_pow hk hc n f)⟩
  have hf1 : Q.sliceCompletionMap.Flat := powerSeries_flat_of_dense Q.sliceCompletionMap h1 h2
  have he : Q.completionInclusion = Foliation.AllRanks.Local.Slicing.mvPowerSeriesOptionInclusion := RingHom.ext fun w => incl_eq_optionEquivLeft_symm_C Q hincl w
  rw [sliceToCompletionHom, he]
  exact hf1.comp Foliation.AllRanks.Local.Slicing.mvPowerSeriesOptionInclusion_flat

set_option maxHeartbeats 4000000 in

theorem free_span_adjoinedVarDerivation_sup_sliceExtensions {n ρ : ℕ} (hQ : Q.IsAdmissible n ρ) (dU : Derivation k (SliceCompletionWithVariable Q.sliceChart) (SliceCompletionWithVariable Q.sliceChart)) (hdU : Q.IsSliceVariableDerivative dU) :
    Module.Free (SliceCompletionWithVariable Q.sliceChart) ↥(Submodule.span (SliceCompletionWithVariable Q.sliceChart) {dU} ⊔ Submodule.span (SliceCompletionWithVariable Q.sliceChart)
      {T : Derivation k (SliceCompletionWithVariable Q.sliceChart) (SliceCompletionWithVariable Q.sliceChart) | ∃ th ∈ logFoliationOn (P.sliceField Q.sliceMap) (P.sliceFoliation Q.sliceMap) Q.sliceChart.R Q.sliceChart.boundary,
        (∀ z, T (sliceToCompletionHom Q z) = sliceToCompletionHom Q (th z)) ∧ T (X none) = 0}) ∧
    Module.Finite (SliceCompletionWithVariable Q.sliceChart) ↥(Submodule.span (SliceCompletionWithVariable Q.sliceChart) {dU} ⊔ Submodule.span (SliceCompletionWithVariable Q.sliceChart)
      {T : Derivation k (SliceCompletionWithVariable Q.sliceChart) (SliceCompletionWithVariable Q.sliceChart) | ∃ th ∈ logFoliationOn (P.sliceField Q.sliceMap) (P.sliceFoliation Q.sliceMap) Q.sliceChart.R Q.sliceChart.boundary,
        (∀ z, T (sliceToCompletionHom Q z) = sliceToCompletionHom Q (th z)) ∧ T (X none) = 0}) ∧
    IsStronglyGood (Submodule.span (SliceCompletionWithVariable Q.sliceChart) {dU} ⊔ Submodule.span (SliceCompletionWithVariable Q.sliceChart)
      {T : Derivation k (SliceCompletionWithVariable Q.sliceChart) (SliceCompletionWithVariable Q.sliceChart) | ∃ th ∈ logFoliationOn (P.sliceField Q.sliceMap) (P.sliceFoliation Q.sliceMap) Q.sliceChart.R Q.sliceChart.boundary,
        (∀ z, T (sliceToCompletionHom Q z) = sliceToCompletionHom Q (th z)) ∧ T (X none) = 0}) := by
  obtain ⟨-, -, -, -, -, -, -, hc, hincl, -⟩ := postHolds_components Q hQ
  have hRat : Q.sliceChart.IsOfRationalType := hQ.2.2.2.2.2.2.2.2.2.2.2.1
  have hGG : Q.sliceChart.IsFreeStronglyGood := hQ.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hVC : Q.sliceUniformizationData.IsValidWithoutDensity (n - 1) (ρ - 1) := hQ.2.2.2.2.2.2.2.2.2.1
  have hH := hRat.1.isHenselizationAtOrigin
  have hk := hH.1
  obtain ⟨-, hHL, -, hspan, -⟩ := id hH
  set TTH := logFoliationOn (P.sliceField Q.sliceMap) (P.sliceFoliation Q.sliceMap) Q.sliceChart.R Q.sliceChart.boundary with hTTH
  haveI hreg : IsRegularLocalRing Q.sliceChart.R := isRegularLocalRing_hensOrigin hH
  haveI : IsRegularLocalRing (SliceCompletionWithVariable Q.sliceChart) := (CodimOne.PowerSeries.mvPowerSeriesIsRegularLocal Q.sliceChart.κ (Option (ChartVars Q.sliceChart))).1
  letI : Algebra Q.sliceChart.R (SliceCompletionWithVariable Q.sliceChart) := (sliceToCompletionHom Q).toAlgebra
  haveI : IsScalarTower k Q.sliceChart.R (SliceCompletionWithVariable Q.sliceChart) :=
    IsScalarTower.of_algebraMap_eq fun c => (sliceToCompletionHom_algebraMap hk hc hincl c).symm
  haveI : Module.Flat Q.sliceChart.R (SliceCompletionWithVariable Q.sliceChart) := flat_sliceToCompletionHom hk hH hc hincl
  have hJmax : Foliation.AllRanks.Local.Slicing.idealOfSomeVars (W := ChartVars Q.sliceChart) (κ := Q.sliceChart.κ) ≤ maximalIdeal (SliceCompletionWithVariable Q.sliceChart) := by
    rw [Foliation.AllRanks.Local.Slicing.idealOfSomeVars, Ideal.span_le]
    rintro _ ⟨v, rfl⟩
    rw [SetLike.mem_coe, Curves.Local.Derivations.mvPowerSeries_maximalIdeal_eq_span_X]
    exact Ideal.subset_span ⟨_, rfl⟩
  have hmJ : (maximalIdeal Q.sliceChart.R).map (algebraMap Q.sliceChart.R (SliceCompletionWithVariable Q.sliceChart)) = Foliation.AllRanks.Local.Slicing.idealOfSomeVars := by
    rw [← hspan, Ideal.map_span, Foliation.AllRanks.Local.Slicing.idealOfSomeVars, ← Set.range_comp]
    congr 1
    ext f; constructor
    · rintro ⟨v, rfl⟩
      refine ⟨v, ?_⟩
      show X (some v) = sliceToCompletionHom Q (Q.sliceChart.vars v)
      rw [sliceToCompletionHom, RingHom.comp_apply, hc.2 v, hincl.1]
    · rintro ⟨v, rfl⟩
      refine ⟨v, ?_⟩
      show sliceToCompletionHom Q (Q.sliceChart.vars v) = X (some v)
      rw [sliceToCompletionHom, RingHom.comp_apply, hc.2 v, hincl.1]
  haveI : IsLocalHom (algebraMap Q.sliceChart.R (SliceCompletionWithVariable Q.sliceChart)) := by
    refine ⟨fun z hz => ?_⟩
    by_contra hnu
    have hzm : z ∈ maximalIdeal Q.sliceChart.R := (mem_maximalIdeal _).2 hnu
    have h1 : algebraMap Q.sliceChart.R (SliceCompletionWithVariable Q.sliceChart) z ∈ (maximalIdeal Q.sliceChart.R).map (algebraMap Q.sliceChart.R (SliceCompletionWithVariable Q.sliceChart)) :=
      Ideal.mem_map_of_mem _ hzm
    rw [hmJ] at h1
    exact (mem_maximalIdeal _).1 (hJmax h1) hz
  have hfib : IsRegularLocalRing (SliceCompletionWithVariable Q.sliceChart ⧸ (maximalIdeal Q.sliceChart.R).map (algebraMap Q.sliceChart.R (SliceCompletionWithVariable Q.sliceChart))) := by
    rw [hmJ]; exact Foliation.AllRanks.Local.Slicing.isRegularLocalRing_quotient_idealOfSomeVars
  obtain ⟨hLR, hfree, hfin, hsg⟩ := hGG
  haveI hfree' : Module.Free Q.sliceChart.R TTH := hfree
  haveI hfin' : Module.Finite Q.sliceChart.R TTH := hfin
  have hsg' : IsStronglyGood TTH := hsg
  have hinv : IsInvolutive TTH :=
    isInvolutive_logFoliationOn _ _ (lie_mem_extendedFoliation_of_isAlgebraic _ hVC.isAlgebraic _ hVC.F_lie_closed) _ _
  let ext := sliceDerivationExtend hk hH hc
  have hext : IsDerivationExtension TTH ext :=
    { map_add := fun X _ Y _ => (eq_sliceDerivationExtend hk hH hc hincl (X + Y) (ext X + ext Y)
        (fun z => by simp only [Derivation.add_apply, ext, sliceDerivationExtend_map hk hH hc hincl, map_add])
        (by simp only [Derivation.add_apply, ext, sliceDerivationExtend_adjoinedVar, add_zero])).symm
      map_smul := fun a X _ => (eq_sliceDerivationExtend hk hH hc hincl (a • X) (algebraMap Q.sliceChart.R (SliceCompletionWithVariable Q.sliceChart) a • ext X)
        (fun z => by
          simp only [Derivation.smul_apply, ext, sliceDerivationExtend_map hk hH hc hincl, smul_eq_mul, map_mul]; rfl)
        (by simp only [Derivation.smul_apply, ext, sliceDerivationExtend_adjoinedVar, smul_zero])).symm
      apply_algebraMap := fun X _ f => sliceDerivationExtend_map hk hH hc hincl X f
      map_lie := fun X _ Y _ => (eq_sliceDerivationExtend hk hH hc hincl ⁅X, Y⁆ ⁅ext X, ext Y⁆
        (fun z => by simp only [Derivation.commutator_apply, ext, sliceDerivationExtend_map hk hH hc hincl, map_sub])
        (by simp only [Derivation.commutator_apply, ext, sliceDerivationExtend_adjoinedVar, map_zero, sub_zero])).symm }
  have hCH : ExtensionMapsIntoMaximalIdeal TTH ext := by
    intro X _ hX g
    rw [hmJ]
    exact sliceDerivationExtend_mem_baseMaximalIdealExtended hk hH hc hincl X (fun a => by rw [hspan]; exact hX a) g
  have hS : {T : Derivation k (SliceCompletionWithVariable Q.sliceChart) (SliceCompletionWithVariable Q.sliceChart) | ∃ th ∈ TTH,
      (∀ z, T (sliceToCompletionHom Q z) = sliceToCompletionHom Q (th z)) ∧ T (X none) = 0} = ext '' TTH := by
    ext T; constructor
    · rintro ⟨th, hth, h1, h2⟩
      exact ⟨th, hth, (eq_sliceDerivationExtend hk hH hc hincl th T h1 h2).symm⟩
    · rintro ⟨th, hth, rfl⟩
      exact ⟨th, hth, sliceDerivationExtend_map hk hH hc hincl th, sliceDerivationExtend_adjoinedVar hk hH hc th⟩
  rw [hS]
  have hsgE : IsStronglyGood (extendedDerivations TTH ext) :=
    (isStronglyGood_extendedDerivations_iff_of_flat_regularFibre k Q.sliceChart.R (SliceCompletionWithVariable Q.sliceChart) hfib TTH hfree' hfin' hinv ext hext hCH).2 hsg'
  let Z := Module.finBasis Q.sliceChart.R TTH
  obtain ⟨hli, hspanZ, hinv'⟩ := extendedDerivations_free_involutive k Q.sliceChart.R (SliceCompletionWithVariable Q.sliceChart) TTH _ Z ext hext hinv
  let Y : Module.Basis (Fin (Module.finrank Q.sliceChart.R TTH)) (SliceCompletionWithVariable Q.sliceChart) (extendedDerivations TTH ext) :=
    (Module.Basis.span hli).map (LinearEquiv.ofEq _ _ hspanZ)
  have hY : ∀ j, (Y j : Derivation k (SliceCompletionWithVariable Q.sliceChart) (SliceCompletionWithVariable Q.sliceChart)) = ext (Z j) := fun j => by
    simp [Y, Module.Basis.span_apply]
  have hcomm : ∀ j, ⁅dU, (Y j : Derivation k (SliceCompletionWithVariable Q.sliceChart) (SliceCompletionWithVariable Q.sliceChart))⁆ = 0 := by
    intro j
    rw [hY j]
    apply derivation_ext_on_slice_and_adjoinedVar hk hc hincl
    · intro z
      rw [Derivation.commutator_apply, sliceDerivationExtend_map hk hH hc hincl, Derivation.zero_apply]
      simp only [sliceToCompletionHom, RingHom.comp_apply]
      rw [adjoinedVarDerivation_map_completion_eq_zero hincl dU hdU, adjoinedVarDerivation_map_completion_eq_zero hincl dU hdU, map_zero, sub_zero]
    · rw [Derivation.commutator_apply, sliceDerivationExtend_adjoinedVar, hdU.1, Derivation.map_one_eq_zero, map_zero, sub_zero,
        Derivation.zero_apply]
  have h6 := isStronglyGood_transversalSup_iff k (SliceCompletionWithVariable Q.sliceChart) (X none) dU (extendedDerivations TTH ext) Y hdU.1 hinv'
    (fun j => by rw [hY j]; exact sliceDerivationExtend_adjoinedVar hk hH hc _) hcomm
  obtain ⟨hF6, hFin6, -, -, -, -, -, -, -, hSG6⟩ := h6
  exact ⟨hF6, hFin6, hSG6.2 hsgE⟩

end Q

end Foliation.AllRanks.Local.Slicing
