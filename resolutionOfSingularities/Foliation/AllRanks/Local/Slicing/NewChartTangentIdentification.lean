import Foliation.AllRanks.Local.Slicing.NewChartGGFromIdentification
import Foliation.AllRanks.Local.Slicing.SaturatedLatticeFlatBaseChange
import Foliation.AllRanks.Local.Slicing.ExtensionSpanSaturated
import Foliation.AllRanks.Local.Slicing.ExtensionSpanFromTransport
import Foliation.AllRanks.Local.Slicing.ExtensionInTransportedSpan
import Foliation.AllRanks.Local.Slicing.DerivationClearDenominators
import Foliation.AllRanks.Local.Slicing.NewChartBoundaryUnits

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing MvPowerSeries Statement.RationalCharts CodimOne.Local GoodLocus Slicing

variable {k Ω : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

set_option maxHeartbeats 8000000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem liftedChartExtensionSpanEq_holds (h11 : LiftedParametersExist k Ω) (h12a : VectorFieldTransportToCompletion k Ω) : LiftedChartExtensionSpanEq k Ω := by
  intro n ρ E _ _ D P Q hQ xf xg tf tg al' yf yg fl gl hL
  obtain ⟨-, h11'⟩ := h11 n ρ E D P Q hQ
  obtain ⟨D1, -, h11''⟩ := h11' xf xg tf tg al' yf yg fl gl hL
  obtain ⟨D2, h12'⟩ := h12a n ρ E D P Q hQ xf xg tf tg al' yf yg fl gl hL
  refine ⟨max (max D1 D2) 1, fun N m hm hmN xt xtt ttF yt atF newF hNP C' hrat hext κ' ι yv tE hNC hκ hvars hbdy
    heps ext hextι dU hdU => ?_⟩
  have hm1 : D1 ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hm
  have hm2 : D2 ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hm
  have hm3 : 1 ≤ m := le_trans (le_max_right _ _) hm
  obtain ⟨⟨hσ, -, -, -⟩, ⟨-, hgen0, -⟩, -⟩ := h11'' N m hm1 hmN xt xtt ttF yt atF newF hNP
  obtain ⟨hA, -, hC⟩ := h12' N m hm2 hmN xt xtt ttF yt atF newF hNP κ' C'.R ι yv tE hNC dU hdU
  obtain ⟨-, hιinj, -, hιy, -⟩ := id hNC
  have hgen : Ideal.span (Set.range fun v => ι (yv v)) = varsIdeal (Option (ChartVars Q.sliceChart)) Q.sliceChart.κ := by
    have e : {r : SliceCompletionWithVariable Q.sliceChart | ∃ v, algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField r = newF v} = Set.range fun v => ι (yv v) := by
      ext r; constructor
      · rintro ⟨v, hv⟩
        refine ⟨v, IsFractionRing.injective (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField ?_⟩
        rw [hv, hιy v]
      · rintro ⟨v, rfl⟩; exact ⟨v, hιy v⟩
    rw [← e]; exact hgen0
  set TTA := logFoliationOn D.K D.F C'.R C'.boundary with hTTA
  set S := {T : Derivation k (SliceCompletionWithVariable Q.sliceChart) (SliceCompletionWithVariable Q.sliceChart) | ∃ th ∈ logFoliationOn (P.sliceField Q.sliceMap) (P.sliceFoliation Q.sliceMap) Q.sliceChart.R Q.sliceChart.boundary,
    (∀ z, T (sliceToCompletionHom Q z) = sliceToCompletionHom Q (th z)) ∧ T (X none) = 0} with hS
  set LHS := {θb : Derivation k (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField | Q.IsMeromorphicContinuous θb ∧
    ∃ θ ∈ P.chartFoliationLogDerivations, ∀ z : C'.R, Q.IsLiftedChartFractionImage ι (θ z) (θb (ι z))} with hLHS
  have hspanS := span_newChartExtensions_eq_adjoinedVar_sup_sliceExtensions Q hQ (A := C'.R) (ι := ι) dU hdU (fun m th h1 h2 => (hC m th h1 h2).2)

  let el : Fin Q.sliceChart.r ⊕ Fin D.numBoundary → Q.LiftedChartVars := Sum.elim (fun i => .inl i) (fun i => .inr (.inl i))
  have hbdA : ∀ b, ∃ b', C'.boundary b = yv (el b') := by
    intro b
    have : ((C'.boundary b : C'.R) : E) ∈ Set.range (chartBoundary C') := ⟨b, rfl⟩
    rw [hbdy] at this
    obtain ⟨b', hb'⟩ := this
    exact ⟨b', Subtype.ext hb'.symm⟩
  have hbdH : ∀ b', ∃ b, C'.boundary b = yv (el b') := by
    intro b'
    have : ((yv (el b') : C'.R) : E) ∈ Set.range (chartBoundary C') := by rw [hbdy]; exact ⟨b', rfl⟩
    obtain ⟨b, hb⟩ := this
    exact ⟨b, Subtype.ext hb⟩
  have hunits : ∀ b', ∃ u : SliceCompletionWithVariable Q.sliceChart, IsUnit u ∧ ι (yv (el b')) = u * sliceToCompletionHom Q (Q.sliceChart.boundary b') :=
    newChartBoundary_eq_unit_mul Q hQ hm3 hNP (fun i => hσ i) hNC
  have hbdyv : ∀ b, ∃ v, C'.boundary b = yv v := fun b => by obtain ⟨b', h⟩ := hbdA b; exact ⟨_, h⟩

  have logA : ∀ T : Derivation k (SliceCompletionWithVariable Q.sliceChart) (SliceCompletionWithVariable Q.sliceChart),
      (∀ b', T (sliceToCompletionHom Q (Q.sliceChart.boundary b')) ∈ Ideal.span {sliceToCompletionHom Q (Q.sliceChart.boundary b')}) →
      ∀ b, T (ι (C'.boundary b)) ∈ Ideal.span {ι (C'.boundary b)} := by
    intro T hT b
    obtain ⟨b', hb'⟩ := hbdA b
    obtain ⟨u, hu, hue⟩ := hunits b'
    rw [hb']
    exact logarithmic_of_unit_mul T hu hue (hT b')
  have logH : ∀ T : Derivation k (SliceCompletionWithVariable Q.sliceChart) (SliceCompletionWithVariable Q.sliceChart),
      (∀ b, T (ι (C'.boundary b)) ∈ Ideal.span {ι (C'.boundary b)}) →
      ∀ b', T (sliceToCompletionHom Q (Q.sliceChart.boundary b')) ∈ Ideal.span {sliceToCompletionHom Q (Q.sliceChart.boundary b')} := by
    intro T hT b'
    obtain ⟨b, hb⟩ := hbdH b'
    obtain ⟨u, hu, hue⟩ := hunits b'
    have hu' : IsUnit (hu.unit⁻¹ : (SliceCompletionWithVariable Q.sliceChart)ˣ).1 := Units.isUnit _
    have e : sliceToCompletionHom Q (Q.sliceChart.boundary b') = (hu.unit⁻¹ : (SliceCompletionWithVariable Q.sliceChart)ˣ).1 * ι (C'.boundary b) := by
      rw [hb, hue, ← _root_.mul_assoc]
      simp
    exact logarithmic_of_unit_mul T hu' e (hT b)

  obtain ⟨-, -, -, -, -, -, -, hc, hincl, -⟩ := postHolds_components Q hQ
  have hdUφ : ∀ z, dU (sliceToCompletionHom Q z) = 0 := fun z => adjoinedVarDerivation_map_completion_eq_zero hincl dU hdU _

  have hLHS_le : Submodule.span Q.ExtendedFractionField LHS ≤ Submodule.span Q.ExtendedFractionField
      (derivationToFractionField '' (ext '' (TTA : Set (Derivation k C'.R C'.R)))) := by
    rw [Submodule.span_le]
    rintro θb ⟨hθb, θ, hθ, hI⟩
    have hbd0 : ∀ b, ((C'.boundary b : C'.R) : E) ≠ 0 := chartBoundary_ne_zero C' hrat.1
    obtain ⟨a, ha0, X, hX, -, he⟩ := transportedField_eq_inv_smul_extension Q hQ hNC C'.boundary hbd0 ext hextι θ hθ θb hθb hI
    rw [he]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨ext X, ⟨X, hX, rfl⟩, rfl⟩)
  have hFM2 : ∀ T ∈ insert dU S, derivationToFractionField (F := Q.ExtendedFractionField) T ∈ Submodule.span Q.ExtendedFractionField LHS := by
    intro T hT
    rw [hspanS]
    rcases hT with rfl | hT
    · exact Submodule.subset_span (Set.mem_insert _ _)
    · exact Submodule.subset_span (Set.mem_insert_of_mem _ ⟨T, hT, rfl⟩)
  have hSnone : ∀ T ∈ Submodule.span (SliceCompletionWithVariable Q.sliceChart) S, T (X none) = 0 := by
    intro T hT
    induction hT using Submodule.span_induction with
    | mem x hx => obtain ⟨_, _, _, h⟩ := hx; exact h
    | zero => rfl
    | add x y _ _ hx hy => rw [Derivation.add_apply, hx, hy, add_zero]
    | smul a x _ hx => rw [Derivation.smul_apply, hx, smul_zero]
  apply le_antisymm
  ·
    rw [Submodule.span_le]
    rintro _ ⟨Xd, hX, rfl⟩
    set T := ext Xd with hT
    have hXlog : ∀ b, Xd (C'.boundary b) ∈ Ideal.span {C'.boundary b} := (Submodule.mem_inf.1 hX).1
    have hTlog : ∀ b, T (ι (C'.boundary b)) ∈ Ideal.span {ι (C'.boundary b)} := by
      intro b
      obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 (hXlog b)
      refine Ideal.mem_span_singleton'.2 ⟨ι w, ?_⟩
      rw [hT, hextι, ← hw, map_mul]
    set c := T (X none)
    set T' := T - c • dU with hT'
    have hT'log : ∀ b', T' (sliceToCompletionHom Q (Q.sliceChart.boundary b')) ∈ Ideal.span {sliceToCompletionHom Q (Q.sliceChart.boundary b')} := by
      intro b'
      rw [hT', Derivation.sub_apply, Derivation.smul_apply, hdUφ, smul_zero, sub_zero]
      exact logH T hTlog b'
    have hT'none : T' (X none) = 0 := by
      rw [hT', Derivation.sub_apply, Derivation.smul_apply, hdU.1, smul_eq_mul, _root_.mul_one, sub_self]
    have hTF : derivationToFractionField (F := Q.ExtendedFractionField) T ∈ Submodule.span Q.ExtendedFractionField (derivationToFractionField '' insert dU S) := by
      have h1 := extension_mem_span_transportedFields Q hQ hNC hA C'.boundary (chartBoundary_ne_zero C' hrat.1) ext hextι Xd hX
      rw [hspanS] at h1
      rw [Set.image_insert_eq]
      exact h1
    obtain ⟨h, h0, hh⟩ := exists_smul_mem_span_of_mem_fractionField_span (insert dU S) T hTF
    rw [Submodule.span_insert] at hh
    have hhT' : h • T' ∈ Submodule.span (SliceCompletionWithVariable Q.sliceChart) {dU} ⊔ Submodule.span (SliceCompletionWithVariable Q.sliceChart) S := by
      rw [hT', smul_sub, smul_smul]
      exact sub_mem hh (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self dU)))
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 hhT'
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hy
    have hb0 : b = 0 := by
      have := congrArg (fun D : Derivation k (SliceCompletionWithVariable Q.sliceChart) (SliceCompletionWithVariable Q.sliceChart) => D (X none)) hyz
      simp only [Derivation.add_apply, Derivation.smul_apply, hdU.1, smul_eq_mul, _root_.mul_one, hSnone z hz,
        add_zero, hT'none, MulZeroClass.mul_zero] at this
      exact this
    rw [hb0, zero_smul, zero_add] at hyz
    have hT'S : T' ∈ Submodule.span (SliceCompletionWithVariable Q.sliceChart) S :=
      mem_span_sliceExtensions_of_smul_mem Q hQ T' hT'log hT'none h h0 (by rw [← hyz]; exact hz)
    have eT : T = c • dU + T' := by rw [hT']; abel
    rw [eT]
    exact add_mem (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self dU)))
      (Submodule.mem_sup_right hT'S)
  ·
    have key : ∀ T ∈ insert dU S, T ∈ Submodule.span (SliceCompletionWithVariable Q.sliceChart) (ext '' (TTA : Set (Derivation k C'.R C'.R))) := by
      intro T hTm
      have hlogH : ∀ b', T (sliceToCompletionHom Q (Q.sliceChart.boundary b')) ∈ Ideal.span {sliceToCompletionHom Q (Q.sliceChart.boundary b')} := by
        intro b'
        rcases hTm with rfl | ⟨th, hth, h1, -⟩
        · rw [hdUφ]; exact Ideal.zero_mem _
        · rw [h1]
          obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 ((Submodule.mem_inf.1 hth).1 b')
          exact Ideal.mem_span_singleton'.2 ⟨sliceToCompletionHom Q w, by rw [← hw, map_mul]⟩
      obtain ⟨h, h0, hh⟩ := exists_smul_mem_span_of_mem_fractionField_span (ext '' (TTA : Set (Derivation k C'.R C'.R))) T
        (hLHS_le (hFM2 T hTm))
      exact mem_span_newChartExtensions_of_smul_mem Q hQ hNC hgen C'.boundary hbdyv ext hextι T (logA T hlogH) h h0 hh
    rw [← Submodule.span_insert]
    rw [Submodule.span_le]
    exact key

end Foliation.AllRanks.Local.Slicing
