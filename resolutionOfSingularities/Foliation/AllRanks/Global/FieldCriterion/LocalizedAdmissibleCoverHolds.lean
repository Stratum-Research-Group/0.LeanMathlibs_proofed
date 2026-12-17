import Foliation.AllRanks.Global.FieldCriterion.ResolutionCoverLocalized
import Foliation.Curves.GlobalStep.SeeingFunctionsBasics
import Foliation.AllRanks.Global.InvariantIdeals.BlowupEtaleNeighbourhood
import Foliation.AllRanks.Global.InvariantIdeals.PreGoodOpenSubsets

noncomputable section

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra LocalGoodness Classical

section

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem isIntegral_fracE {A : Subalgebra k E} {x : E} (hx : IsIntegral A x) :
    IsIntegral (InvariantIdeals.fractionFieldIn A) x := by
  obtain ⟨p, hpm, hp⟩ := hx
  let φ : A →+* InvariantIdeals.fractionFieldIn A :=
    { toFun := fun a => ⟨a.1, InvariantIdeals.mem_fractionFieldIn_of_mem A a.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  refine ⟨p.map φ, hpm.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  exact hp

theorem eq_normalizationIn_fracE_of_isNormalDomE {A B : Subalgebra k E} (hAB : A ≤ B) (hN : Stages.IsNormalDomE B)
    (hint : ∀ x ∈ B, IsIntegral A x) : B = InvariantIdeals.normalizationIn A (InvariantIdeals.fractionFieldIn B) := by
  apply le_antisymm
  · intro x hx
    exact Algebra.mem_inf.2 ⟨hint x hx, InvariantIdeals.mem_fractionFieldIn_of_mem B hx⟩
  · intro x hx
    exact Stages.mem_of_isIntegral_of_isNormalDomE hN x (InvariantIdeals.mem_field_of_mem_normalizationIn hx)
      (InvariantIdeals.isIntegral_of_le_subalgebra hAB (InvariantIdeals.isIntegral_of_mem_normalizationIn hx))

theorem finiteDimensional_fracE_of_fg_isIntegral {A B : Subalgebra k E} (hfg : B.FG) (hint : ∀ x ∈ B, IsIntegral A x)
    (h : InvariantIdeals.fractionFieldIn A ≤ InvariantIdeals.fractionFieldIn B) :
    FiniteDimensional (InvariantIdeals.fractionFieldIn A) (IntermediateField.extendScalars h) := by
  obtain ⟨t, ht⟩ := hfg
  let M : IntermediateField (InvariantIdeals.fractionFieldIn A) E := IntermediateField.adjoin (InvariantIdeals.fractionFieldIn A) (t : Set E)
  have htB : ∀ y ∈ (t : Set E), y ∈ B := fun y hy => by rw [← ht]; exact Algebra.subset_adjoin hy
  haveI : Finite (t : Set E) := t.finite_toSet
  haveI : FiniteDimensional (InvariantIdeals.fractionFieldIn A) M :=
    IntermediateField.finiteDimensional_adjoin (fun y hy => isIntegral_fracE (hint y (htB y hy)))
  have hBM : B ≤ (M.restrictScalars k).toSubalgebra := by
    rw [← ht, Algebra.adjoin_le_iff]
    intro z hz
    exact IntermediateField.subset_adjoin (InvariantIdeals.fractionFieldIn A) (t : Set E) hz
  have hFM : InvariantIdeals.fractionFieldIn B ≤ M.restrictScalars k :=
    IntermediateField.adjoin_le_iff.2 (fun z hz => hBM hz)
  have hle : IntermediateField.extendScalars h ≤ M := fun x hx => hFM hx
  exact FiniteDimensional.of_injective (IntermediateField.inclusion hle).toLinearMap
    (IntermediateField.inclusion_injective hle)

theorem isEtaleInclusion_of_span_eq_top {A B : Subalgebra k E} (hAB : A ≤ B) (s : Set B) (hs : Ideal.span s = ⊤)
    (hloc : ∀ r ∈ s, (r : E) ≠ 0 ∧ InvariantIdeals.IsEtaleOver A (InvariantIdeals.awayIn B (r : E))) : InvariantIdeals.IsEtaleInclusion hAB := by
  let φ : A →+* B := (Subalgebra.inclusion hAB).toRingHom
  have key : RingHom.Etale φ := by
    refine RingHom.Etale.ofLocalizationSpanTarget.ofIsLocalization RingHom.Etale.respectsIso φ s hs ?_
    rintro ⟨r, hr⟩
    obtain ⟨hr0, hle2, het2⟩ := hloc r hr
    letI iT : Algebra B (InvariantIdeals.awayIn B (r : E)) :=
      (Subalgebra.inclusion (KummerCharts.le_awayIn B (r : E))).toRingHom.toAlgebra
    haveI hloc' := KummerCharts.awayIn_isLocalization B (r : E) r.2 hr0
    refine ⟨InvariantIdeals.awayIn B (r : E), inferInstance, iT, hloc', ?_⟩
    have hcomp : (algebraMap B (InvariantIdeals.awayIn B (r : E))).comp φ = (Subalgebra.inclusion hle2).toRingHom :=
      RingHom.ext fun _ => rfl
    rw [hcomp]
    exact het2
  exact key

end

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem offZ_of_isUnit_section [Desingularization.PerfectBaseField k] (hX : IsNormalVariety X) (hπ : IsCoherentIdeal X π) {A₁ Bx : Subalgebra k E} (hA₁B : A₁ ≤ Bx)
    {A₀ : Subalgebra k K} {g : E} (hgA : g ∈ A₁) (hle : Statement.mapToExtension K A₀ ≤ InvariantIdeals.awayIn A₁ g)
    {Q : Ideal Bx} (hQ : Q.IsPrime) (hgQ : (⟨g, hA₁B hgA⟩ : Bx) ∉ Q) {f' : K} (hf'A : f' ∈ A₀)
    (hf'pull : ∀ R ∈ spec A₀, f' ∈ pullback X π R) (hfU : IsUnitIn (localizationAt Bx Q) ((f' : K) : E)) :
    Stages.PrimeOffZ K X π Bx Q := by
  have hgU : IsUnitIn (localizationAt Bx Q) g := (AwaySubalgebras.isUnitIn_localizationAt_iff hQ ⟨g, hA₁B hgA⟩).2 hgQ
  have hLl : IsLocalSubalgebra (localizationAt Bx Q) := Localizations.isLocalSubalgebra_localizationAt hQ
  have hBL : Bx ≤ localizationAt Bx Q := LogCharts.UnitParts.le_localization Bx Q
  have hAL : InvariantIdeals.awayIn A₁ g ≤ localizationAt Bx Q :=
    Algebra.adjoin_le (Set.union_subset (fun y hy => hBL (hA₁B hy)) (Set.singleton_subset_iff.2 hgU.2.2))
  have hTl : IsLocalSubalgebra (restrictK K (localizationAt Bx Q)) := isFrameLocalization_restrictK K hLl
  have hA₀T : A₀ ≤ restrictK K (localizationAt Bx Q) := fun a ha => hAL (hle ⟨a, ha, rfl⟩)
  obtain ⟨y, ⟨hyA, hdy⟩, -⟩ := (ChartProperties.subalgebraSpectrumProperties k).centre hTl hA₀T
  have hyloc : IsLocalSubalgebra y := ((ChartProperties.subalgebraSpectrumProperties k).spec_iff.1 hyA).1
  have hA₀y : A₀ ≤ y := ((ChartProperties.subalgebraSpectrumProperties k).spec_iff.1 hyA).2.1
  have hf'y : f' ∈ pullback X π y := hf'pull y hyA
  have hf'U : IsUnitIn y f' := by
    by_contra hn
    have hnn : f' ∈ nonUnits y := ⟨hA₀y hf'A, hn⟩
    exact (hdy.2 hnn).2 ((isUnitIn_restrictK_iff K f').2 hfU)
  have hex : ∃ s0 ∈ {f | ∃ R ∈ X, Dominates y R ∧ f ∈ π R}, s0 ∉ nonUnits y := by
    by_contra hall
    push_neg at hall
    have hsub : pullback X π y ⊆ nonUnits y := by
      intro z hz
      rw [← (ChartProperties.subalgebraSpectrumProperties k).nonU_add hyloc]
      exact Submodule.span_mono hall hz
    exact (hsub hf'y).2 hf'U
  obtain ⟨s0, ⟨R, hRX, hdR, hs0R⟩, hs0n⟩ := hex
  have hs0mem : s0 ∈ R := Curves.GlobalStep.Seeing.isCoherentIdeal_subset hX hπ hRX hs0R
  have hs0U : s0 ∈ R ∧ s0 ≠ 0 ∧ s0⁻¹ ∈ R := by
    by_contra hn
    exact hs0n (hdR.2 ⟨hs0mem, hn⟩)
  have h1R : (1 : K) ∈ π R := by
    rw [← Curves.GlobalStep.Seeing.spanIn_isCoherentIdeal_eq hX hπ hRX]
    have h1 : (⟨s0⁻¹, hs0U.2.2⟩ : R) • s0 ∈ Submodule.span R (π R) :=
      Submodule.smul_mem _ _ (Submodule.subset_span hs0R)
    rw [Subalgebra.smul_def, smul_eq_mul] at h1
    have e : ((⟨s0⁻¹, hs0U.2.2⟩ : R) : K) * s0 = 1 := inv_mul_cancel₀ hs0U.2.1
    rw [e] at h1
    exact h1
  refine ⟨R, hRX, ⟨fun e he => ?_, fun e he => ?_⟩, h1R⟩
  · obtain ⟨a, ha, rfl⟩ := he
    exact hdy.1 (hdR.1 ha)
  · obtain ⟨⟨a, ha, rfl⟩, hnU⟩ := he
    have haN : a ∈ nonUnits R := ⟨ha, fun hU => hnU ((isUnitIn_toE_iff K a).2 hU)⟩
    have haT := hdy.2 (hdR.2 haN)
    exact ⟨haT.1, fun hU => haT.2 ((isUnitIn_restrictK_iff K a).2 hU)⟩

theorem isEtaleAwayFrom_awayE_of_isEtaleOverAt [Desingularization.PerfectBaseField k] (hX : IsNormalVariety X) (hπ : IsCoherentIdeal X π) {A₁ Bx : Subalgebra k E}
    (hA₁B : A₁ ≤ Bx)
    (hEt : ∀ Q : Ideal Bx, Q.IsPrime → Stages.PrimeOffZ K X π Bx Q → Stages.IsEtaleOverAt A₁ Bx (Stages.idealSet Q))
    {A₀ : Subalgebra k K} {g : E} (hgA : g ∈ A₁) (hg0 : g ≠ 0) (hle : Statement.mapToExtension K A₀ ≤ InvariantIdeals.awayIn A₁ g) :
    InvariantIdeals.IsEtaleAwayFrom (InvariantIdeals.awayIn A₁ g) (InvariantIdeals.awayIn Bx g) (InvariantIdeals.sectionsOnPiece K (pullback X π) A₀) := by
  have hgB : g ∈ Bx := hA₁B hgA
  intro f hfP hf0
  obtain ⟨f', hf'A, hf'pull, rfl⟩ := hfP
  have hAgBg : InvariantIdeals.awayIn A₁ g ≤ InvariantIdeals.awayIn Bx g := awayIn_mono_left hA₁B g
  have hfAg : ((f' : K) : E) ∈ InvariantIdeals.awayIn A₁ g := hle ⟨f', hf'A, rfl⟩
  have hRS : InvariantIdeals.awayIn (InvariantIdeals.awayIn A₁ g) ((f' : K) : E) ≤
      InvariantIdeals.awayIn (InvariantIdeals.awayIn Bx g) ((f' : K) : E) := awayIn_mono_left hAgBg _
  refine ⟨hRS, ?_⟩
  let C := InvariantIdeals.awayIn (InvariantIdeals.awayIn Bx g) ((f' : K) : E)
  let s : Set C := {r | (r : E) ≠ 0 ∧
    InvariantIdeals.IsEtaleOver (InvariantIdeals.awayIn (InvariantIdeals.awayIn A₁ g) ((f' : K) : E)) (InvariantIdeals.awayIn C (r : E))}
  have hBC : Bx ≤ C := (KummerCharts.le_awayIn Bx g).trans (KummerCharts.le_awayIn _ _)
  have hs : Ideal.span s = ⊤ := by
    by_contra hne
    obtain ⟨M, hM, hsM⟩ := Ideal.exists_le_maximal _ hne
    haveI : M.IsPrime := hM.isPrime
    let Q : Ideal Bx := M.comap (Subalgebra.inclusion hBC)
    have hQ : Q.IsPrime := Ideal.IsPrime.comap _
    have hnotM : ∀ c : C, (c : E) ≠ 0 → (c : E)⁻¹ ∈ C → c ∉ M := by
      intro c hc0 hci hcM
      apply hM.ne_top
      rw [Ideal.eq_top_iff_one]
      have e : c * ⟨(c : E)⁻¹, hci⟩ = 1 := Subtype.ext (by
        show (c : E) * (c : E)⁻¹ = 1
        exact mul_inv_cancel₀ hc0)
      rw [← e]
      exact M.mul_mem_right _ hcM
    have hgQ : (⟨g, hgB⟩ : Bx) ∉ Q :=
      hnotM ⟨g, hBC hgB⟩ hg0 (KummerCharts.le_awayIn _ _ (KummerCharts.inv_mem_awayIn Bx g))
    have hfBg : ((f' : K) : E) ∈ InvariantIdeals.awayIn Bx g := hAgBg hfAg
    obtain ⟨b, hb, n, hfb⟩ := KummerCharts.exists_eq_div_pow_of_mem_awayIn Bx g hgB hg0 hfBg
    have hgn : g ^ n ≠ 0 := pow_ne_zero n hg0
    have hb0 : b ≠ 0 := by
      rintro rfl
      apply hf0
      rw [hfb, zero_div]
    have hbC : b⁻¹ ∈ C := by
      have e : b⁻¹ = ((f' : K) : E)⁻¹ * (g⁻¹) ^ n := by
        rw [hfb, inv_div, inv_pow, div_mul_eq_mul_div, mul_inv_cancel₀ hgn, one_div]
      rw [e]
      exact mul_mem (KummerCharts.inv_mem_awayIn _ _)
        (pow_mem (KummerCharts.le_awayIn _ _ (KummerCharts.inv_mem_awayIn Bx g)) n)
    have hbQ : (⟨b, hb⟩ : Bx) ∉ Q := hnotM ⟨b, hBC hb⟩ hb0 hbC
    have hgU : IsUnitIn (localizationAt Bx Q) g := (AwaySubalgebras.isUnitIn_localizationAt_iff hQ ⟨g, hgB⟩).2 hgQ
    have hbU : IsUnitIn (localizationAt Bx Q) b := (AwaySubalgebras.isUnitIn_localizationAt_iff hQ ⟨b, hb⟩).2 hbQ
    have hfU : IsUnitIn (localizationAt Bx Q) ((f' : K) : E) := by
      refine ⟨?_, hf0, ?_⟩
      · rw [hfb, div_eq_mul_inv, ← inv_pow]
        exact mul_mem hbU.1 (pow_mem hgU.2.2 n)
      · rw [hfb, inv_div, div_eq_mul_inv]
        exact mul_mem (pow_mem hgU.1 n) hbU.2.2
    have hoff : Stages.PrimeOffZ K X π Bx Q :=
      offZ_of_isUnit_section K X π hX hπ hA₁B hgA hle hQ hgQ hf'A hf'pull hfU
    obtain ⟨-, h, hhB, hhQ, hEth⟩ := hEt Q hQ hoff
    have hh0 : h ≠ 0 := by
      rintro rfl
      exact hhQ ⟨0, Q.zero_mem, rfl⟩
    have hhM : (⟨h, hBC hhB⟩ : C) ∉ M := fun hm => hhQ ⟨⟨h, hhB⟩, hm, rfl⟩
    have e0 : InvariantIdeals.IsEtaleOver A₁ (InvariantIdeals.awayIn Bx h) := hEth
    have e1 := isEtaleOver_awayIn e0 hgA hg0
    have e2 := isEtaleOver_awayIn e1 hfAg hf0
    rw [awayIn_awayIn_comm Bx h g, awayIn_awayIn_comm (InvariantIdeals.awayIn Bx g) h] at e2
    have hmem : (⟨h, hBC hhB⟩ : C) ∈ s := ⟨hh0, e2⟩
    exact hhM (hsM (Ideal.subset_span hmem))
  exact isEtaleInclusion_of_span_eq_top hRS s hs (fun r hr => hr)

theorem localizedAdmissibleCover : LocalizedAdmissibleCover K F X π := by
  intro h0 Y hY Bx Sx A₀ g hKB hEOC hAdmE hA₀ hA₀Y hgA hg0 hle hEtS
  haveI : CharZero k := h0.2.1
  haveI : Desingularization.PerfectBaseField k := Curves.GlobalStep.perfectBaseField_of_charZero k
  have hX : IsNormalVariety X := h0.2.2.2.2.1
  have hπ : IsCoherentIdeal X π := h0.2.2.2.2.2.2.1
  have hA₁B : Stages.fixedSubalgebra K Bx Sx ≤ Bx := hAdmE.1
  have hgB : g ∈ Bx := hA₁B hgA
  have hint : ∀ x ∈ Bx, IsIntegral (Stages.fixedSubalgebra K Bx Sx) x := hAdmE.2.2.1
  have hBeq : Bx = InvariantIdeals.normalizationIn (Stages.fixedSubalgebra K Bx Sx) (InvariantIdeals.fractionFieldIn Bx) :=
    eq_normalizationIn_fracE_of_isNormalDomE hA₁B hAdmE.2.1 hint
  have hfrA : InvariantIdeals.fractionFieldIn (Stages.fixedSubalgebra K Bx Sx) ≤ InvariantIdeals.fractionFieldIn Bx :=
    IntermediateField.adjoin.mono k _ _ (fun x hx => hA₁B hx)
  have hfrg : InvariantIdeals.fractionFieldIn (InvariantIdeals.awayIn (Stages.fixedSubalgebra K Bx Sx) g) = InvariantIdeals.fractionFieldIn (Stages.fixedSubalgebra K Bx Sx) :=
    InvariantIdeals.fractionFieldIn_awayIn hgA
  have hL' : InvariantIdeals.fractionFieldIn (InvariantIdeals.awayIn (Stages.fixedSubalgebra K Bx Sx) g) ≤ InvariantIdeals.fractionFieldIn Bx := by
    rw [hfrg]; exact hfrA
  have hle1 : Statement.mapToExtension K A₀ ≤ InvariantIdeals.awayIn (Stages.fixedSubalgebra K Bx Sx) g := hle
  obtain ⟨hle', het⟩ := hEtS
  have hnorm : IsIntegrallyClosed (InvariantIdeals.awayIn (Stages.fixedSubalgebra K Bx Sx) g) :=
    InvariantIdeals.isIntegrallyClosed_of_etale_over hle1 (isIntegrallyClosed_toE (K := K) hA₀) het
  have hfin : FiniteDimensional (InvariantIdeals.fractionFieldIn (InvariantIdeals.awayIn (Stages.fixedSubalgebra K Bx Sx) g))
      (IntermediateField.extendScalars hL') :=
    InvariantIdeals.finiteDimensional_extendScalars_congr hfrg.symm hfrA hL' (finiteDimensional_fracE_of_fg_isIntegral hAdmE.2.1.1 hint hfrA)
  have hnrm : InvariantIdeals.awayIn Bx g = InvariantIdeals.normalizationIn (InvariantIdeals.awayIn (Stages.fixedSubalgebra K Bx Sx) g) (InvariantIdeals.fractionFieldIn Bx) := by
    rw [InvariantIdeals.normalizationIn_awayIn hfrA hgA hg0, ← hBeq]
  exact ⟨hnorm, InvariantIdeals.fractionFieldIn Bx, hL', hfin, hnrm,
    isEtaleAwayFrom_awayE_of_isEtaleOverAt K X π hX hπ hA₁B hAdmE.2.2.2 hgA hg0 hle1⟩

theorem localizedGoodCoverBridgeOnOpenOfType : LocalizedGoodCoverBridgeOnOpenOfType K F X π := localizedGoodCoverBridgeOnOpenOfType_of_localizedAdmissibleCover K F X π (localizedAdmissibleCover K F X π)

theorem lastStepBlowupAndListed_of_isKummerChartSystem (h0 : FoliationSetting K F X π) (hKD : TrivializedAffineKummerData K F X π) (hL2 : KummerChartGoodOfHenselianCover K F X π)
    (hL0a : ListedPieceOfGoodStarCover K F X π) (hL1i : ChartFieldKummerForm K F X π) (hL6d : InvariantIdeals.EtaleBaseChangeGoodCoverStable.{u})
    (ff : FrameData K F X π) {V : Model k K}
    {La : DivisorList k K} {af : IdealSheaf k K} {Mb : DivisorList k K} (hD : ListedBlowupData K F X π ff V La af Mb)
    {CS : Stages.ChartSystem k E K} (hK : IsKummerChartSystem K F X π ff V La af Mb CS) {S : Stages.ResolutionSequence k E K}
    (hCP : Stages.IsCoveredPair K goodAdmissibleCoverFn F X π V (normalizedBlowup V af) CS) (hS : IsResolutionOutput K F X π (normalizedBlowup V af) CS S) :
    ResolutionIsNormalizedBlowup K F X π ff V af Mb S ∧ ResolvedListIsListedPiece K F X π ff V La af Mb S :=
  lastStepBlowupAndListed_of_localizedAdmissibleCover K F X π h0 hKD hL2 hL0a hL1i hL6d (localizedAdmissibleCover K F X π) ff hD hK hCP hS

end Foliation.AllRanks.Global.FieldCriterion
