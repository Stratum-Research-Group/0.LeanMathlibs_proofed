import Foliation.AllRanks.Global.Stages.QuotientChartAtClosedPointConstruction

noncomputable section

set_option linter.style.haveILetI false
set_option maxHeartbeats 8000000

universe u

namespace Foliation.AllRanks.Global.Stages.QuotientChart

open Desingularization.LogRegularModels Compat.Torification Stages FieldCriterion Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem quotientChartAtClosedPointOfChart_of_decompositionRingEtaleLocally (hD : DecompositionRingEtaleLocally k E) : QuotientChartAtClosedPointOfChart k E := by
  intro hk hk0 hE K hKE X π W Yl hWv hYW Cs a hBn hKB hs3 hs5 hoffZ x hxY hxcl A0 hA0 hA0Y hxA0 Q hQ hlo M hM hz
  haveI := hk
  haveI := hk0
  haveI := hE
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  haveI : Algebra.IsAlgebraic K E := hKE
  haveI : IsSepClosure K E := ⟨inferInstance, Algebra.IsAlgebraic.isSeparable_of_perfectField⟩
  haveI : IsGalois K E := inferInstance

  obtain ⟨sB, hsB⟩ := hBn.1
  let L : IntermediateField K E := IntermediateField.adjoin K (sB : Set E)
  haveI : FiniteDimensional K L :=
    IntermediateField.finiteDimensional_adjoin (fun y _ => (hKE.isAlgebraic y).isIntegral)
  let Ω : IntermediateField K E := IntermediateField.normalClosure K L E
  have hBΩ : ∀ b ∈ Cs.chart a, b ∈ Ω := by
    intro b hb
    apply IntermediateField.le_normalClosure L
    rw [← hsB] at hb
    exact (Algebra.adjoin_le (show (sB : Set E) ⊆ (L.restrictScalars k).toSubalgebra from
      IntermediateField.subset_adjoin K _)) hb

  obtain ⟨p, hp, hxp⟩ := hxA0
  set A : Subalgebra k E := Statement.mapToExtension K A0 with hAdef
  have hAK : A ≤ K.toSubalgebra := toE_le_toSubalgebra K A0
  have hA0x : A0 ≤ x := by rw [hxp]; exact InvariantIdeals.self_le_localizationAt A0 p
  have hAx : A ≤ Statement.mapToExtension K x := Subalgebra.map_mono hA0x
  obtain ⟨P, hP, hdomB, hdomx⟩ := exists_prime_integralClosureInField_dominating K Ω A0 p hp x hxp (Cs.chart a) Q hKB hBΩ hlo
    (integralClosureIn K x (IntermediateField.adjoin k (Cs.chart a : Set E))) (fun y => Iff.rfl) M hM hz
  have hAR : A ≤ integralClosureInField A Ω := le_integralClosureInField K Ω A hAK
  have hσR : ∀ σ : E ≃ₐ[K] E, ∀ y ∈ integralClosureInField A Ω, σ y ∈ integralClosureInField A Ω := aut_apply_mem_integralClosureInField K Ω A hAK
  have hRV : integralClosureInField A Ω ≤ localizationAt (integralClosureInField A Ω) P := InvariantIdeals.self_le_localizationAt _ P
  have hQV : locE (Cs.chart a) Q ≤ localizationAt (integralClosureInField A Ω) P := hdomB.1
  have hBV : Cs.chart a ≤ localizationAt (integralClosureInField A Ω) P := (InvariantIdeals.self_le_localizationAt (Cs.chart a) Q).trans hQV
  have hAQ : A ≤ locE (Cs.chart a) Q := hAx.trans hlo.1

  have hresA : ∀ y ∈ A, ∃ c : k, y - algebraMap k E c ∈ idealSet P := by
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨c, hc⟩ := exists_const_sub_mem_nonUnits_of_isClosedPointIn Yl x A0 ⟨hxY, hxcl⟩ hA0 hA0Y ⟨p, hp, hxp⟩ b hb
    refine ⟨c, ?_⟩
    have h1 := hdomx.2 (nonUnits_toE_of_nonUnits K hc)
    have e : ((b - algebraMap k K c : K) : E) = K.val b - algebraMap k E c := by
      show K.val (b - algebraMap k K c) = _
      rw [map_sub, AlgHom.commutes]
    rw [e] at h1
    exact (mem_nonUnits_locAt_iff_mem_idealSet hP ((integralClosureInField A Ω).sub_mem (hAR ⟨b, hb, rfl⟩) ((integralClosureInField A Ω).algebraMap_mem c))).1 h1
  have hres : ∀ y ∈ integralClosureInField A Ω, ∃ c : k, y - algebraMap k E c ∈ idealSet P :=
    fun y hy => exists_const_sub_mem_idealSet_of_isIntegral hAR hP hresA hy (mem_integralClosureInField.1 hy).1

  have hAnorm : IsNormalDomE A := isNormalDomE_of_fg_isIntegrallyClosed A (hA0.1.map K.val) (LocalGoodness.isIntegrallyClosed_toE hA0)
  have hKfrac : ∀ y ∈ K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ y = a / b := by
    intro y hy
    obtain ⟨a, ha, b, hb, hb0, e⟩ := hA0.2.1 ⟨y, hy⟩
    refine ⟨a, ⟨a, ha, rfl⟩, b, ⟨b, hb, rfl⟩, fun h => hb0 (Subtype.ext h), ?_⟩
    have := congrArg Subtype.val e
    simpa using this
  obtain ⟨h1, hh1D, hh1P, hEt1⟩ := hD hk hk0 hE K A hAnorm (fun a ha => hAK ha) (fun y hy => hKfrac y hy) Ω
    inferInstance inferInstance P hP hresA
  set Dr : Subalgebra k E := decompositionRing K (integralClosureInField A Ω) (idealSet P) with hDr
  have hDrR : Dr ≤ integralClosureInField A Ω := fun y hy => (mem_decompositionRing_iff.1 hy).1
  have hh10 : h1 ≠ 0 := FieldCriterion.ne_zero_of_not_mem_idealSet hh1P
  have hh1V : h1⁻¹ ∈ localizationAt (integralClosureInField A Ω) P :=
    InvariantIdeals.inv_mem_localizationAt_of_not_mem (⟨h1, hDrR hh1D⟩ : integralClosureInField A Ω) (fun h2 => hh1P ⟨_, h2, rfl⟩)
  set A1 : Subalgebra k E := awayE Dr h1 with hA1
  have hA1V : A1 ≤ localizationAt (integralClosureInField A Ω) P := CentreLocus.awayE_le_of_inv_mem (hDrR.trans hRV) hh1V
  have hAA1 : A ≤ A1 := hEt1.1

  let D : Subgroup (E ≃ₐ[K] E) := decompositionSubgroup K (integralClosureInField A Ω) (idealSet P) hσR
  have memD : ∀ σ, σ ∈ D ↔ σ ∈ decompositionSet K (integralClosureInField A Ω) (idealSet P) := fun σ => Iff.rfl
  let G' : Subgroup (E ≃ₐ[K] E) := D ⊓ pointwiseStabilizer K (Cs.chart a)
  have memG' : ∀ τ, τ ∈ G' ↔ τ ∈ decompositionSet K (integralClosureInField A Ω) (idealSet P) ∧ ∀ b ∈ Cs.chart a, τ b = b :=
    fun τ => Subgroup.mem_inf
  have hnorm : ∀ σ ∈ D, ∀ τ ∈ G', σ⁻¹ * τ * σ ∈ G' := by
    intro σ hσ τ hτ
    refine (memG' _).2 ⟨D.mul_mem (D.mul_mem (D.inv_mem hσ) ((memG' τ).1 hτ).1) hσ, fun b hb => ?_⟩
    have h2 := fixingSubgroup_normal_in_decomposition K Ω A hAK hP hres (Cs.chart a) hBV hBΩ hs5 hσ ((memG' τ).1 hτ).1 ((memG' τ).1 hτ).2 b hb
    show σ⁻¹ (τ (σ b)) = b
    rw [h2]
    show σ.symm (σ b) = b
    exact σ.symm_apply_apply b

  let Ωx : IntermediateField K E := Ω ⊓ IntermediateField.fixedField G'
  haveI : FiniteDimensional K Ωx :=
    FiniteDimensional.of_injective (IntermediateField.inclusion (inf_le_left : Ωx ≤ Ω)).toLinearMap
      (IntermediateField.inclusion (inf_le_left : Ωx ≤ Ω)).injective
  set Nx : Subalgebra k E := integralClosureInField A Ωx with hNx
  have memNx : ∀ y, y ∈ Nx ↔ IsIntegral A y ∧ y ∈ Ω ∧ ∀ τ ∈ G', τ y = y := by
    intro y
    rw [mem_integralClosureInField]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, (IntermediateField.mem_inf.1 h2).1,
        fun τ hτ => (IntermediateField.mem_fixedField_iff _ _).1 (IntermediateField.mem_inf.1 h2).2 τ hτ⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, IntermediateField.mem_inf.2 ⟨h2, (IntermediateField.mem_fixedField_iff _ _).2 h3⟩⟩
  have hNxfg : Nx.FG := integralClosureInField_fg K A (fun a ha => hAK ha) hKfrac hAnorm Ωx
  have hNxR : Nx ≤ integralClosureInField A Ω := fun y hy =>
    mem_integralClosureInField.2 ⟨((memNx y).1 hy).1, ((memNx y).1 hy).2.1⟩
  have hDrfix : ∀ y ∈ Dr, ∀ σ ∈ D, σ y = y := fun y hy σ hσ => (mem_decompositionRing_iff.1 hy).2 σ hσ
  have hDrNx : Dr ≤ Nx := fun y hy => (memNx y).2 ⟨(mem_integralClosureInField.1 (hDrR hy)).1,
    (mem_integralClosureInField.1 (hDrR hy)).2, fun τ hτ => hDrfix y hy τ ((memG' τ).1 hτ).1⟩
  set B0 : Subalgebra k E := awayE Nx h1 with hB0
  have hB0V : B0 ≤ localizationAt (integralClosureInField A Ω) P := CentreLocus.awayE_le_of_inv_mem (hNxR.trans hRV) hh1V
  have hB0fg : B0.FG := fg_awayE hNxfg h1
  have hA1B0 : A1 ≤ B0 := CentreLocus.awayE_mono hDrNx h1
  have hh1fix : ∀ σ ∈ D, σ h1 = h1 := fun σ hσ => hDrfix h1 hh1D σ hσ
  have hNxstab : ∀ σ ∈ D, ∀ y ∈ Nx, σ y ∈ Nx := by
    intro σ hσ y hy
    obtain ⟨hi, hyΩ, hyf⟩ := (memNx y).1 hy
    refine (memNx _).2 ⟨isIntegral_algEquiv_apply hAK σ hi, algEquiv_apply_mem_of_normal σ hyΩ, fun τ hτ => ?_⟩
    have h2 := hyf _ (hnorm σ hσ τ hτ)
    have e : (σ⁻¹ * τ * σ) y = σ.symm (τ (σ y)) := rfl
    rw [e] at h2
    have h3 := congrArg σ h2
    rwa [AlgEquiv.apply_symm_apply] at h3
  have hB0stab : ∀ σ ∈ D, ∀ y ∈ B0, σ y ∈ B0 := fun σ hσ =>
    aut_apply_mem_awayE_of_autStable K (hNxstab σ hσ) (hh1fix σ hσ)
  have hA1fix : ∀ y ∈ A1, ∀ σ ∈ D, σ y = y := fun y hy σ hσ =>
    aut_fixes_awayE (fun z hz => hDrfix z hz σ hσ) (hh1fix σ hσ) y hy
  have hinvB0 : ∀ y ∈ B0, (∀ σ ∈ D, σ y = y) → y ∈ A1 := by
    intro y hy hfix
    obtain ⟨b, hb, n, rfl⟩ := exists_mul_inv_pow_of_mem_awayE (hDrNx hh1D) hh10 hy
    have hbfix : ∀ σ ∈ D, σ b = b := by
      intro σ hσ
      have h2 := hfix σ hσ
      rw [map_mul, map_pow, map_inv₀, hh1fix σ hσ] at h2
      exact mul_right_cancel₀ (pow_ne_zero _ (inv_ne_zero hh10)) h2
    have hbDr : b ∈ Dr := mem_decompositionRing_iff.2 ⟨hNxR hb, fun σ hσ => hbfix σ hσ⟩
    exact A1.mul_mem (subalgebra_le_awayE Dr h1 hbDr) (A1.pow_mem (inv_mem_awayE_self Dr h1) n)
  have hintB0 : ∀ y ∈ B0, IsIntegral A1 y := by
    intro y hy
    obtain ⟨b, hb, n, rfl⟩ := exists_mul_inv_pow_of_mem_awayE (hDrNx hh1D) hh10 hy
    refine IsIntegral.mul (FieldCriterion.isIntegral_of_subalgebra_le hAA1 ((memNx b).1 hb).1) (IsIntegral.pow ?_ n)
    exact isIntegral_algebraMap (R := A1) (A := E) (x := ⟨h1⁻¹, inv_mem_awayE_self Dr h1⟩)
  have hnonUB0 : ∀ σ ∈ D, ∀ y ∈ B0,
      (σ y ∈ nonUnits (localizationAt (integralClosureInField A Ω) P) ↔ y ∈ nonUnits (localizationAt (integralClosureInField A Ω) P)) :=
    fun σ hσ y hy => aut_apply_mem_nonUnits_of_mem_decompositionSet hP hσR hσ (hB0V hy)

  obtain ⟨U', hU'Et, hU'n, hU'V, hU'fix, hU'loc⟩ :=
    exists_secondDecompositionRing hD K hKE Ω A hAK hP hres (Cs.chart a) hBn hKB hBV hBΩ Q hQ hAQ hQV

  have hB0fixG : ∀ t ∈ B0, ∀ σ ∈ (G' : Set (E ≃ₐ[K] E)), σ t = t := fun t ht σ hσ =>
    aut_fixes_awayE (fun z hz => ((memNx z).1 hz).2.2 σ hσ) (hDrfix h1 hh1D σ ((memG' σ).1 hσ).1) t ht
  have heqloc : localizationAt B0 (maximalIdealComapOfLocAt P hP B0 hB0V) = localizationAt U' (maximalIdealComapOfLocAt P hP U' hU'V) := by
    apply le_antisymm
    · intro z hz
      obtain ⟨hzV, hzfix⟩ := locAt_traceIdeal_le (F0 := K) hP B0 hB0V (G' : Set (E ≃ₐ[K] E)) hB0fixG hz
      exact hU'loc z hzV (fun τ hτ hτB => hzfix τ ((memG' τ).2 ⟨hτ, hτB⟩))
    · intro z hz
      obtain ⟨hzV, hzfix⟩ := locAt_traceIdeal_le (F0 := K) hP U' hU'V
        {τ | τ ∈ decompositionSet K (integralClosureInField A Ω) (idealSet P) ∧ ∀ b ∈ Cs.chart a, τ b = b}
        (fun t ht τ hτ => hU'fix t ht τ hτ.1 hτ.2) hz
      have hloc := mem_locAt_fixedSubalgebra_of_fixed K hKE G' hP (fun τ _ y hy => hσR τ y hy)
        (fun τ hτ y hy => ((memG' τ).1 hτ).1 y hy) hzV (fun τ hτ => hzfix τ ((memG' τ).1 hτ))
      refine locAt_le_locAt_traceIdeal hP B0 hB0V (fixedSubalgebra K (integralClosureInField A Ω) G') ?_ _ (Ideal.comap_isPrime _ _) ?_ hloc
      · intro y hy
        have hy' := (mem_fixedSubalgebra_iff K (integralClosureInField A Ω) G' y).1 hy
        exact subalgebra_le_awayE Nx h1 ((memNx y).2 ⟨(mem_integralClosureInField.1 hy'.1).1,
          (mem_integralClosureInField.1 hy'.1).2, hy'.2⟩)
      · intro y hy hyn hyN
        apply hyn
        rw [idealSet_comap_inclusion_eq_inter]
        exact ⟨(mem_nonUnits_locAt_iff_mem_idealSet hP (fixedSubalgebra_le K _ G' hy)).1 hyN, hy⟩
  obtain ⟨v, hvB0, hvq, w, hwU', hwq, hvw⟩ :=
    exists_common_basicOpen_of_locAt_eq hB0fg hU'n.1 (traceIdeal_isPrime P hP B0 hB0V) (traceIdeal_isPrime P hP U' hU'V) heqloc
  have hvN : v ∉ nonUnits (localizationAt (integralClosureInField A Ω) P) := fun h2 => hvq ((mem_idealSet_traceIdeal_iff P hP B0 hB0V v).2 ⟨hvB0, h2⟩)
  have hv0 : v ≠ 0 := FieldCriterion.ne_zero_of_not_mem_idealSet hvq
  have hw0 : w ≠ 0 := FieldCriterion.ne_zero_of_not_mem_idealSet hwq

  obtain ⟨s0, hs0m, hs0⟩ : ∃ s0 : A1, s0 ∉ maximalIdealComapOfLocAt P hP A1 hA1V ∧ ∀ q' : Ideal A1, q'.IsPrime →
      q'.comap (Subalgebra.inclusion hAA1) = (maximalIdealComapOfLocAt P hP A1 hA1V).comap (Subalgebra.inclusion hAA1) →
      q' ≠ maximalIdealComapOfLocAt P hP A1 hA1V → s0 ∈ q' := by
    obtain ⟨hle, het⟩ := hEt1
    letI : Algebra A A1 := (Subalgebra.inclusion hle).toRingHom.toAlgebra
    haveI : Algebra.Etale A A1 := het
    haveI : (maximalIdealComapOfLocAt P hP A1 hA1V).IsPrime := traceIdeal_isPrime P hP A1 hA1V
    obtain ⟨s0, hs0m, hs0⟩ := exists_isolating_of_etale (R := A) (maximalIdealComapOfLocAt P hP A1 hA1V)
    exact ⟨s0, hs0m, fun q' hq' hc hne => hs0 q' hq' hc hne⟩
  have hs0N : (s0 : E) ∉ nonUnits (localizationAt (integralClosureInField A Ω) P) :=
    fun h2 => hs0m ((mem_traceIdeal_iff P hP A1 hA1V s0 s0.2).2 h2)

  set vt : E := galoisOrbitProd K hKE D v with hvt
  have hvtB0 : vt ∈ B0 := galoisOrbitProd_induction K hKE D v (· ∈ B0) B0.one_mem
    (fun _ _ ha hb => B0.mul_mem ha hb) (fun σ hσ => hB0stab σ hσ v hvB0)
  have hvtfix : ∀ σ ∈ D, σ vt = vt := fun σ hσ => apply_galoisOrbitProd K hKE D v hσ
  have hvtU : vt ∈ localizationAt (integralClosureInField A Ω) P ∧ vt ∉ nonUnits (localizationAt (integralClosureInField A Ω) P) :=
    galoisOrbitProd_induction K hKE D v
      (fun z => z ∈ localizationAt (integralClosureInField A Ω) P ∧ z ∉ nonUnits (localizationAt (integralClosureInField A Ω) P))
      ⟨(localizationAt (integralClosureInField A Ω) P).one_mem,
        not_mem_nonUnits_of_inv_mem one_ne_zero (by rw [inv_one]; exact (localizationAt (integralClosureInField A Ω) P).one_mem)⟩
      (fun a b ha hb => by
        obtain ⟨ha0, hai⟩ := inv_mem_of_not_mem_nonUnits ha.1 ha.2
        obtain ⟨hb0, hbi⟩ := inv_mem_of_not_mem_nonUnits hb.1 hb.2
        refine ⟨(localizationAt (integralClosureInField A Ω) P).mul_mem ha.1 hb.1, not_mem_nonUnits_of_inv_mem (mul_ne_zero ha0 hb0) ?_⟩
        rw [mul_inv]; exact (localizationAt (integralClosureInField A Ω) P).mul_mem hai hbi)
      (fun σ hσ => ⟨hB0V (hB0stab σ hσ v hvB0), fun h2 => hvN ((hnonUB0 σ hσ v hvB0).1 h2)⟩)
  obtain ⟨rest, hvte, hrest⟩ : ∃ rest, vt = v * rest ∧ rest ∈ B0 := by
    refine ⟨_, galoisOrbitProd_eq_mul_prod_erase K hKE D v, ?_⟩
    apply Subalgebra.prod_mem
    intro z hz
    have hz' := Finset.mem_of_mem_erase hz
    rw [Set.Finite.mem_toFinset] at hz'
    obtain ⟨σ, hσ, rfl⟩ := hz'
    exact hB0stab σ hσ v hvB0
  have hvtA1 : vt ∈ A1 := hinvB0 vt hvtB0 hvtfix
  set h : E := (s0 : E) * vt with hhdef
  have hhA1 : h ∈ A1 := A1.mul_mem s0.2 hvtA1
  have hhB0 : h ∈ B0 := hA1B0 hhA1
  have hhfix : ∀ σ ∈ D, σ h = h := fun σ hσ => by
    rw [hhdef, map_mul, hA1fix _ s0.2 σ hσ, hvtfix σ hσ]
  have hhN : h ∉ nonUnits (localizationAt (integralClosureInField A Ω) P) := by
    obtain ⟨hs00, hs0i⟩ := inv_mem_of_not_mem_nonUnits (hA1V s0.2) hs0N
    obtain ⟨hvt0, hvti⟩ := inv_mem_of_not_mem_nonUnits hvtU.1 hvtU.2
    refine not_mem_nonUnits_of_inv_mem (mul_ne_zero hs00 hvt0) ?_
    rw [hhdef, mul_inv]; exact (localizationAt (integralClosureInField A Ω) P).mul_mem hs0i hvti
  have hh0 : h ≠ 0 := (inv_mem_of_not_mem_nonUnits (hB0V hhB0) hhN).1
  have hhV : h⁻¹ ∈ localizationAt (integralClosureInField A Ω) P := (inv_mem_of_not_mem_nonUnits (hB0V hhB0) hhN).2
  set Bx : Subalgebra k E := awayE B0 h with hBx
  have hBxV : Bx ≤ localizationAt (integralClosureInField A Ω) P := CentreLocus.awayE_le_of_inv_mem hB0V hhV
  have hB0Bx : B0 ≤ Bx := subalgebra_le_awayE B0 h
  have hhi : h⁻¹ ∈ Bx := inv_mem_awayE_self B0 h

  set t : E := (s0 : E) * rest with htdef
  have htB0 : t ∈ B0 := B0.mul_mem (hA1B0 s0.2) hrest
  have hht : h = v * t := by rw [hhdef, hvte, htdef]; ring
  have ht0 : t ≠ 0 := by intro h0; apply hh0; rw [hht, h0, mul_zero]
  have hBxeq : Bx = awayE (awayE U' w) t := by
    rw [hBx, hht, awayE_mul B0 hvB0 htB0 hv0 ht0, hvw]
  have htU : t ∈ awayE U' w := by rw [← hvw]; exact subalgebra_le_awayE B0 v htB0
  have hEtBBx : IsEtaleOver (Cs.chart a) Bx := by
    rw [hBxeq]
    exact CentreLocus.isEtaleOver_trans (CentreLocus.isEtaleOver_trans hU'Et (isEtaleOver_awayE U' w hwU' hw0))
      (isEtaleOver_awayE _ t htU ht0)
  have hBxn : IsNormalDomE Bx := by
    rw [hBxeq]
    exact CentreLocus.isNormalDomE_awayE (CentreLocus.isNormalDomE_awayE hU'n hwU' hw0) htU ht0
  have hBBx : Cs.chart a ≤ Bx := hEtBBx.1
  have hKBx : ∀ y : K, (y : E) ∈ fracE Bx := fun y => CentreLocus.fracE_mono hBBx (hKB y)

  have hinvB0eq : fixedSubalgebra K B0 D = A1 := by
    ext y
    rw [mem_fixedSubalgebra_iff]
    exact ⟨fun h2 => hinvB0 y h2.1 h2.2, fun h2 => ⟨hA1B0 h2, fun σ hσ => hA1fix y h2 σ hσ⟩⟩
  have hinvBx : fixedSubalgebra K Bx D = awayE A1 h := by
    rw [hBx, fixedSubalgebra_awayE K B0 D hhB0 hh0 hhfix, hinvB0eq]
  have hAxEt : IsEtaleOver A (awayE A1 h) :=
    CentreLocus.isEtaleOver_trans hEt1 (isEtaleOver_awayE A1 h hhA1 hh0)
  have hAxBx : awayE A1 h ≤ Bx := CentreLocus.awayE_mono hA1B0 h
  refine ⟨Bx, D, ?_, ?_, ?_, ?_, ?_⟩

  · refine CentreLocus.isEtaleChart_of_isEtaleOver K Cs a 1 hBxn hKBx ?_
    rw [autImage_one_eq_self K]; exact hEtBBx

  · intro σ hσ
    exact autImage_eq_of_autStable K (aut_apply_mem_awayE_of_autStable K (hB0stab σ hσ) (hhfix σ hσ))
      (aut_apply_mem_awayE_of_autStable K (hB0stab σ⁻¹ (D.inv_mem hσ)) (hhfix σ⁻¹ (D.inv_mem hσ)))

  · have hQx : (maximalIdealComapOfLocAt P hP Bx hBxV).IsPrime := traceIdeal_isPrime P hP Bx hBxV
    have memQx : ∀ y, y ∈ idealSet (maximalIdealComapOfLocAt P hP Bx hBxV) ↔ y ∈ Bx ∧ y ∈ nonUnits (localizationAt (integralClosureInField A Ω) P) :=
      mem_idealSet_traceIdeal_iff P hP Bx hBxV
    have hABx : A ≤ Bx := hAA1.trans (hA1B0.trans hB0Bx)
    have hle : Statement.mapToExtension K x ≤ locE Bx (maximalIdealComapOfLocAt P hP Bx hBxV) := by
      intro y hy
      rw [hxp] at hy
      obtain ⟨a', s', ha', hs', hs'0, hs'i, rfl⟩ := exists_div_of_mem_toE_locAt K hp hy
      have hs'x : s' ∈ Statement.mapToExtension K x := hAx hs'
      have hs'N : s' ∉ nonUnits (localizationAt (integralClosureInField A Ω) P) := by
        rw [mem_nonUnits_iff_of_dominates hdomx hs'x]
        exact fun h2 => h2.2 ⟨hs'x, hs'0, by rw [hxp]; exact hs'i⟩
      have hs'Q : (⟨s', hABx hs'⟩ : Bx) ∉ maximalIdealComapOfLocAt P hP Bx hBxV := fun h2 => hs'N ((mem_traceIdeal_iff P hP Bx hBxV _ _).1 h2)
      exact (InvariantIdeals.mem_localizationAt_iff_div hQx).2 ⟨⟨a', hABx ha'⟩, ⟨s', hABx hs'⟩, hs'Q, rfl⟩
    have hloQx : LiesOverPoint K Bx (maximalIdealComapOfLocAt P hP Bx hBxV) x :=
      ⟨hle, fun z hz => (mem_nonUnits_iff_mem_nonUnits_traceIdeal hP Bx hBxV (hle hz.1)).1 (hdomx.2 hz)⟩
    refine ⟨maximalIdealComapOfLocAt P hP Bx hBxV, ⟨hQx, hloQx⟩, ?_⟩
    rintro Q' ⟨hQ', hloQ'⟩
    have htrA : ∀ y ∈ A, (y ∈ idealSet Q' ↔ y ∈ nonUnits (Statement.mapToExtension K x)) := fun y hy =>
      (mem_nonUnits_locAt_iff_mem_idealSet hQ' (hABx hy)).symm.trans (mem_nonUnits_iff_of_dominates hloQ' (hAx hy))
    have htrm1 : ∀ y ∈ A, (y ∈ nonUnits (localizationAt (integralClosureInField A Ω) P) ↔ y ∈ nonUnits (Statement.mapToExtension K x)) :=
      fun y hy => mem_nonUnits_iff_of_dominates hdomx (hAx hy)
    have hA1Bx : A1 ≤ Bx := hA1B0.trans hB0Bx
    have hq1 : (Q'.comap (Subalgebra.inclusion hA1Bx)).IsPrime := Ideal.comap_isPrime _ _
    have hq1eq : Q'.comap (Subalgebra.inclusion hA1Bx) = maximalIdealComapOfLocAt P hP A1 hA1V := by
      by_contra hne
      have hc : (Q'.comap (Subalgebra.inclusion hA1Bx)).comap (Subalgebra.inclusion hAA1) =
          (maximalIdealComapOfLocAt P hP A1 hA1V).comap (Subalgebra.inclusion hAA1) := by
        ext y
        rw [Ideal.mem_comap, Ideal.mem_comap, Ideal.mem_comap]
        constructor
        · intro h2
          have h3 : (y : E) ∈ idealSet Q' := ⟨_, h2, rfl⟩
          exact (mem_traceIdeal_iff P hP A1 hA1V _ (hAA1 y.2)).2 ((htrm1 y y.2).2 ((htrA y y.2).1 h3))
        · intro h2
          have h3 : (y : E) ∈ nonUnits (localizationAt (integralClosureInField A Ω) P) := (mem_traceIdeal_iff P hP A1 hA1V _ (hAA1 y.2)).1 h2
          obtain ⟨z, hz, hze⟩ := (htrA y y.2).2 ((htrm1 y y.2).1 h3)
          have : z = Subalgebra.inclusion hA1Bx (Subalgebra.inclusion hAA1 y) := Subtype.ext hze
          rw [← this]; exact hz
      have hsq := hs0 _ hq1 hc hne
      have hs0Q : (s0 : E) ∈ idealSet Q' := ⟨_, hsq, rfl⟩
      have hhQ : h ∈ idealSet Q' := by
        rw [hhdef, mul_comm]; exact CentreLocus.mul_mem_idealSet (hB0Bx hvtB0) hs0Q
      have h1Q : h⁻¹ * h ∈ idealSet Q' := CentreLocus.mul_mem_idealSet hhi hhQ
      rw [inv_mul_cancel₀ hh0] at h1Q
      exact CentreLocus.one_not_mem_idealSet hQ' h1Q
    have hpsetA1 : ∀ y ∈ A1, (y ∈ idealSet Q' ↔ y ∈ nonUnits (localizationAt (integralClosureInField A Ω) P)) := by
      intro y hy
      constructor
      · intro h2
        obtain ⟨z, hz, hze⟩ := h2
        have h3 : (⟨y, hy⟩ : A1) ∈ Q'.comap (Subalgebra.inclusion hA1Bx) := by
          rw [Ideal.mem_comap]
          have : z = Subalgebra.inclusion hA1Bx ⟨y, hy⟩ := Subtype.ext hze
          rw [← this]; exact hz
        rw [hq1eq] at h3
        exact (mem_traceIdeal_iff P hP A1 hA1V y hy).1 h3
      · intro h2
        have h3 : (⟨y, hy⟩ : A1) ∈ maximalIdealComapOfLocAt P hP A1 hA1V := (mem_traceIdeal_iff P hP A1 hA1V y hy).2 h2
        rw [← hq1eq, Ideal.mem_comap] at h3
        exact ⟨_, h3, rfl⟩
    have htr : ∀ y ∈ A1, (y ∈ idealSet (Q'.comap (Subalgebra.inclusion hB0Bx)) ↔
        y ∈ nonUnits (localizationAt (integralClosureInField A Ω) P)) := by
      intro y hy
      rw [CentreLocus.idealSet_comap]
      exact ⟨fun h2 => (hpsetA1 y hy).1 h2.1, fun h2 => ⟨(hpsetA1 y hy).2 h2, hA1B0 hy⟩⟩
    have hq := prime_eq_trace_of_orbit hKE D hP B0 A1 hA1B0 hB0V hB0stab hnonUB0 hinvB0 hintB0
      (Q'.comap (Subalgebra.inclusion hB0Bx)) (Ideal.comap_isPrime _ _) htr
    apply prime_awayE_ext_of_contraction hhB0 hh0 hQ' hQx
    ext y
    constructor
    · rintro ⟨h2, h3⟩
      have h4 : y ∈ idealSet (Q'.comap (Subalgebra.inclusion hB0Bx)) := by
        rw [CentreLocus.idealSet_comap]; exact ⟨h2, h3⟩
      exact ⟨(memQx y).2 ⟨hB0Bx h3, ((hq y).1 h4).2⟩, h3⟩
    · rintro ⟨h2, h3⟩
      have h4 := (hq y).2 ⟨h3, ((memQx y).1 h2).2⟩
      rw [CentreLocus.idealSet_comap] at h4
      exact h4

  · rw [hinvBx]
    intro P2 hP2
    refine ⟨A0, hA0, hA0Y, 1, (awayE A1 h).one_mem, CentreLocus.one_not_mem_idealSet hP2, ?_, ?_⟩
    · rw [awayE_one]; exact hAxEt.1
    · rw [awayE_one]; exact hAxEt

  · rw [hinvBx]
    refine ⟨hAxBx, hBxn, ?_, ?_⟩
    · intro y hy
      obtain ⟨b, hb, n, rfl⟩ := exists_mul_inv_pow_of_mem_awayE hhB0 hh0 hy
      refine IsIntegral.mul (FieldCriterion.isIntegral_of_subalgebra_le (subalgebra_le_awayE A1 h) (hintB0 b hb)) (IsIntegral.pow ?_ n)
      exact isIntegral_algebraMap (R := awayE A1 h) (A := E) (x := ⟨h⁻¹, inv_mem_awayE_self A1 h⟩)
    · intro Q' hQ' hoff
      exact isEtaleOverAt_of_two_zariskiCharts K W Yl hWv hYW A0 hA0 hA0Y hAxBx (hAA1.trans (subalgebra_le_awayE A1 h))
        hBBx hAxEt hEtBBx Q' hQ' (hs3 _ (Ideal.comap_isPrime _ _) (hoffZ Bx hBBx Q' hQ' hoff))

end Foliation.AllRanks.Global.Stages.QuotientChart
