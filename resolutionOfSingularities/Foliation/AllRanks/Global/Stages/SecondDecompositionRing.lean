import Foliation.AllRanks.Global.Stages.IntegralClosureLocalRingDecomposition

noncomputable section

set_option linter.style.haveILetI false

universe u

namespace Foliation.AllRanks.Global.Stages.QuotientChart

open Desingularization.LogRegularModels Compat.Torification Stages FieldCriterion Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem aut_apply_mem_nonUnits_of_mem_decompositionSet {K : IntermediateField k E} {R : Subalgebra k E} {P : Ideal R} (hP : P.IsPrime)
    (hσR : ∀ σ : E ≃ₐ[K] E, ∀ y ∈ R, σ y ∈ R) {σ : E ≃ₐ[K] E} (hσ : σ ∈ decompositionSet K R (idealSet P)) {y : E}
    (hy : y ∈ localizationAt R P) : σ y ∈ nonUnits (localizationAt R P) ↔ y ∈ nonUnits (localizationAt R P) := by
  let D := decompositionSubgroup K R (idealSet P) hσR
  have hσD : σ ∈ D := hσ
  have hσi : σ⁻¹ ∈ D := D.inv_mem hσD
  have hVσ : ∀ τ ∈ D, ∀ z ∈ localizationAt R P, τ z ∈ localizationAt R P :=
    fun τ hτ z hz => algEquiv_mem_localizationAt_of_stable hP τ (hσR τ) hτ hz
  have hinv : σ⁻¹ (σ y) = y := by
    show (σ⁻¹ * σ) y = y
    rw [inv_mul_cancel]; rfl
  constructor
  · intro hN
    refine ⟨hy, fun hU => hN.2 ⟨hN.1, ?_, ?_⟩⟩
    · intro h0; apply hU.2.1; rw [← hinv, h0, map_zero]
    · have := hVσ σ hσD _ hU.2.2
      rwa [map_inv₀] at this
  · intro hN
    refine ⟨hVσ σ hσD y hy, fun hU => hN.2 ⟨hy, hU.2.1 ∘ (fun h0 => by rw [h0, map_zero]), ?_⟩⟩
    have := hVσ _ hσi _ hU.2.2
    rwa [map_inv₀, hinv] at this

theorem mem_nonUnits_iff_mem_nonUnits_traceIdeal {R : Subalgebra k E} {P : Ideal R} (hP : P.IsPrime) (T : Subalgebra k E)
    (hT : T ≤ localizationAt R P) {y : E} (hy : y ∈ localizationAt T (maximalIdealComapOfLocAt P hP T hT)) :
    y ∈ nonUnits (localizationAt R P) ↔ y ∈ nonUnits (localizationAt T (maximalIdealComapOfLocAt P hP T hT)) := by
  have hle : localizationAt T (maximalIdealComapOfLocAt P hP T hT) ≤ localizationAt R P :=
    fun z hz => (locAt_traceIdeal_le (F0 := ⊥) hP T hT ∅ (fun _ _ _ h => absurd h (Set.notMem_empty _)) hz).1
  constructor
  · intro hN
    refine ⟨hy, fun hU => hN.2 ⟨hN.1, hU.2.1, hle hU.2.2⟩⟩
  · intro hN
    obtain ⟨a, b, hb, rfl⟩ := (InvariantIdeals.mem_localizationAt_iff_div (traceIdeal_isPrime P hP T hT)).1 hy
    have hbN : (b : E) ∉ nonUnits (localizationAt R P) := fun h2 => hb ((mem_traceIdeal_iff P hP T hT b b.2).2 h2)
    have hbi := (inv_mem_of_not_mem_nonUnits (hT b.2) hbN).2
    by_cases ha : a ∈ maximalIdealComapOfLocAt P hP T hT
    · have haN := (mem_traceIdeal_iff P hP T hT a a.2).1 ha
      rw [div_eq_mul_inv, mul_comm]
      exact mul_mem_nonUnits hP hbi haN
    · exfalso
      have ha0 : (a : E) ≠ 0 := InvariantIdeals.coe_ne_zero_of_not_mem ha
      apply hN.2
      refine ⟨hy, div_ne_zero ha0 (InvariantIdeals.coe_ne_zero_of_not_mem hb), ?_⟩
      rw [inv_div]
      exact (InvariantIdeals.mem_localizationAt_iff_div (traceIdeal_isPrime P hP T hT)).2 ⟨b, a, ha, rfl⟩

theorem exists_secondDecompositionRing (hD : DecompositionRingEtaleLocally k E) [hk : IsAlgClosed k] [hk0 : CharZero k] [hE : IsAlgClosed E]
    (K : IntermediateField k E) (hKE : Algebra.IsAlgebraic K E)
    (Ω : IntermediateField K E) [FiniteDimensional K Ω] [Normal K Ω] (A : Subalgebra k E)
    (hAK : A ≤ K.toSubalgebra) {P : Ideal (integralClosureInField A Ω)} (hP : P.IsPrime)
    (hres : ∀ y ∈ integralClosureInField A Ω, ∃ c : k, y - algebraMap k E c ∈ idealSet P)
    (B : Subalgebra k E) (hB : IsNormalDomE B) (hKB : ∀ a : K, (a : E) ∈ fracE B)
    (hBV : B ≤ localizationAt (integralClosureInField A Ω) P) (hBΩ : ∀ b ∈ B, b ∈ Ω)
    (Q : Ideal B) (hQ : Q.IsPrime) (hAQ : A ≤ localizationAt B Q) (hQV : localizationAt B Q ≤ localizationAt (integralClosureInField A Ω) P) :
    ∃ U' : Subalgebra k E, IsEtaleOver B U' ∧ IsNormalDomE U' ∧ ∃ hU'V : U' ≤ localizationAt (integralClosureInField A Ω) P,
      (∀ u ∈ U', ∀ τ ∈ decompositionSet K (integralClosureInField A Ω) (idealSet P), (∀ b ∈ B, τ b = b) → τ u = u) ∧
      ∀ y ∈ localizationAt (integralClosureInField A Ω) P,
        (∀ τ ∈ decompositionSet K (integralClosureInField A Ω) (idealSet P), (∀ b ∈ B, τ b = b) → τ y = y) →
        y ∈ localizationAt U' (maximalIdealComapOfLocAt P hP U' hU'V) := by
  have hσR : ∀ σ : E ≃ₐ[K] E, ∀ y ∈ (integralClosureInField A Ω), σ y ∈ (integralClosureInField A Ω) := aut_apply_mem_integralClosureInField K Ω A hAK
  let F : IntermediateField k E := InvariantIdeals.fractionFieldIn B
  have hBF : B ≤ F.toSubalgebra := fun b hb => IntermediateField.subset_adjoin k _ hb
  have hFfrac : ∀ y ∈ F, y ∈ fracE B := fun y hy => by
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := InvariantIdeals.exists_div_ne_zero_of_mem_fractionFieldIn y hy
    exact ⟨a, ha, b, hb, hb0, rfl⟩
  have hKF : K ≤ F := le_fracE_of_forall_mem_fracE K hKB
  have hFΩ : F ≤ Ω.restrictScalars k := IntermediateField.adjoin_le_iff.2 (fun b hb => hBΩ b hb)
  let Ω' : IntermediateField F E := IntermediateField.extendScalars hFΩ
  letI : Algebra K F := (IntermediateField.inclusion hKF).toRingHom.toAlgebra
  haveI : IsScalarTower K F E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hfinΩ' : FiniteDimensional F Ω' := by
    obtain ⟨S, hS⟩ := (Module.finite_def.1 (inferInstance : Module.Finite K Ω))
    let T : Set E := Subtype.val '' (S : Set Ω)
    haveI : Finite T := Set.Finite.to_subtype (S.finite_toSet.image _)
    have hTint : ∀ t ∈ T, IsIntegral F t := fun t _ => ((hKE.isAlgebraic t).isIntegral).tower_top
    haveI := IntermediateField.finiteDimensional_adjoin hTint
    have heq : IntermediateField.adjoin F T = Ω' := by
      apply le_antisymm
      · exact IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨y, -, rfl⟩; exact y.2)
      · intro y hy
        have hyS : (⟨y, hy⟩ : Ω) ∈ Submodule.span K (S : Set Ω) := by rw [hS]; trivial
        have key : ∀ z : Ω, z ∈ Submodule.span K (S : Set Ω) → (z : E) ∈ IntermediateField.adjoin F T := by
          intro z hz
          induction hz using Submodule.span_induction with
          | mem z hz => exact IntermediateField.subset_adjoin F T ⟨z, hz, rfl⟩
          | zero => exact (IntermediateField.adjoin F T).zero_mem
          | add z w _ _ hz hw => exact (IntermediateField.adjoin F T).add_mem hz hw
          | smul c z _ hz =>
            show (c : E) * z ∈ _
            exact (IntermediateField.adjoin F T).mul_mem
              ((IntermediateField.adjoin F T).algebraMap_mem (⟨c, hKF c.2⟩ : F)) hz
        exact key _ hyS
    rw [← heq]; infer_instance
  haveI : Algebra.IsAlgebraic K E := hKE
  haveI : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.tower_top (K := K) (L := F) (A := E)
  haveI : IsAlgClosure F E := ⟨hE, inferInstance⟩
  let toK : (E ≃ₐ[F] E) → (E ≃ₐ[K] E) := fun τ =>
    AlgEquiv.ofRingEquiv (f := τ.toRingEquiv) (fun c => τ.commutes (⟨c, hKF c.2⟩ : F))
  have htoK : ∀ τ : E ≃ₐ[F] E, ∀ y, toK τ y = τ y := fun _ _ => rfl
  have hσΩ : ∀ σ : E ≃ₐ[K] E, ∀ y ∈ Ω, σ y ∈ Ω := fun σ y hy => algEquiv_apply_mem_of_normal σ hy
  haveI hnormΩ' : Normal F Ω' := by
    refine (IntermediateField.normal_iff_forall_map_le' (K := Ω')).2 (fun τ => ?_)
    rintro _ ⟨y, hy, rfl⟩
    exact hσΩ (toK τ) y hy

  let R' : Subalgebra k E := integralClosureInField B Ω'
  have memR' : ∀ y, y ∈ R' ↔ IsIntegral B y ∧ y ∈ Ω := fun y => Iff.rfl
  have hBR' : B ≤ R' := fun b hb => (memR' b).2 ⟨isIntegral_algebraMap (R := B) (A := E) (x := ⟨b, hb⟩), hBΩ b hb⟩
  have hR'V : R' ≤ (localizationAt (integralClosureInField A Ω) P) := fun y hy => mem_locAt_integralClosureInField_of_isIntegral K Ω A hAK hP ((memR' y).1 hy).2 (FieldCriterion.isIntegral_of_subalgebra_le hBV ((memR' y).1 hy).1)
  set P' : Ideal R' := maximalIdealComapOfLocAt P hP R' hR'V with hP'def
  have hP' : P'.IsPrime := traceIdeal_isPrime P hP R' hR'V
  have memP' : ∀ y, y ∈ idealSet P' ↔ y ∈ R' ∧ y ∈ nonUnits (localizationAt (integralClosureInField A Ω) P) := fun y => mem_idealSet_traceIdeal_iff P hP R' hR'V y
  have hresV := exists_const_sub_mem_nonUnits_locAt hP hres
  have hresB : ∀ b ∈ B, ∃ c : k, b - algebraMap k E c ∈ idealSet P' := by
    intro b hb
    obtain ⟨c, hc⟩ := hresV b (hBV hb)
    exact ⟨c, (memP' _).2 ⟨R'.sub_mem (hBR' hb) (R'.algebraMap_mem c), hc⟩⟩
  have hRloc : ∀ r ∈ integralClosureInField A Ω, r ∈ localizationAt R' P' := by
    intro r hr
    have hrint : IsIntegral (localizationAt B Q) r := FieldCriterion.isIntegral_of_subalgebra_le hAQ (mem_integralClosureInField.1 hr).1
    letI : Algebra B (localizationAt B Q) := (Subalgebra.inclusion (InvariantIdeals.self_le_localizationAt B Q)).toRingHom.toAlgebra
    haveI := locAt_isLocalization B Q hQ
    haveI : IsScalarTower B (localizationAt B Q) E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    obtain ⟨⟨s0, hs0⟩, hsx⟩ := IsIntegral.exists_multiple_integral_of_isLocalization Q.primeCompl r hrint
    rw [Submonoid.smul_def, Algebra.smul_def] at hsx
    have hsx' : IsIntegral B ((s0 : E) * r) := hsx
    have hs0Q : s0 ∉ Q := hs0
    have hsr : (s0 : E) * r ∈ R' := (memR' _).2 ⟨hsx', Ω.mul_mem (hBΩ _ s0.2) (mem_integralClosureInField.1 hr).2⟩
    have hs0V : (s0 : E) ∉ nonUnits (localizationAt (integralClosureInField A Ω) P) :=
      not_mem_nonUnits_of_inv_mem (InvariantIdeals.coe_ne_zero_of_not_mem hs0Q) (hQV (InvariantIdeals.inv_mem_localizationAt_of_not_mem s0 hs0Q))
    have hs0P' : (⟨s0, hBR' s0.2⟩ : R') ∉ P' := fun h1 => hs0V ((mem_traceIdeal_iff P hP R' hR'V _ _).1 h1)
    have e : r = ((⟨(s0 : E) * r, hsr⟩ : R') : E) / ((⟨s0, hBR' s0.2⟩ : R') : E) := by
      have := InvariantIdeals.coe_ne_zero_of_not_mem hs0Q
      show r = (s0 : E) * r / (s0 : E)
      field_simp
    rw [e]
    exact (InvariantIdeals.mem_localizationAt_iff_div hP').2 ⟨_, _, hs0P', rfl⟩
  have hVloc : localizationAt (integralClosureInField A Ω) P ≤ localizationAt R' P' := by
    intro y hy
    obtain ⟨a, s0, hs0, rfl⟩ := (InvariantIdeals.mem_localizationAt_iff_div hP).1 hy
    have hsV : (s0 : E) ∉ nonUnits (localizationAt (integralClosureInField A Ω) P) := fun h1 =>
      hs0 (mem_idealSet_iff_exists_mem_ideal.1 ((mem_nonUnits_locAt_iff_mem_idealSet hP s0.2).1 h1)).2
    have hsW : (s0 : E) ∉ nonUnits (localizationAt R' P') := fun h1 =>
      hsV ((mem_nonUnits_iff_mem_nonUnits_traceIdeal hP R' hR'V (hRloc _ s0.2)).2 h1)
    have hsi := (inv_mem_of_not_mem_nonUnits (hRloc _ s0.2) hsW).2
    rw [div_eq_mul_inv]
    exact (localizationAt R' P').mul_mem (hRloc _ a.2) hsi
  obtain ⟨h', hh'D, hh'P, hEt'⟩ := hD hk hk0 hE F B hB hBF hFfrac Ω' hfinΩ' hnormΩ' P' hP' hresB
  set Dr' : Subalgebra k E := decompositionRing F R' (idealSet P') with hDr'
  have hDr'R' : Dr' ≤ R' := fun y hy => (mem_decompositionRing_iff.1 hy).1
  have hh'0 : h' ≠ 0 := FieldCriterion.ne_zero_of_not_mem_idealSet hh'P
  have hh'N : h' ∉ nonUnits (localizationAt (integralClosureInField A Ω) P) := fun h1 => hh'P ((memP' h').2 ⟨hDr'R' hh'D, h1⟩)
  set U' : Subalgebra k E := awayE Dr' h' with hU'
  have hU'V : U' ≤ (localizationAt (integralClosureInField A Ω) P) := CentreLocus.awayE_le_of_inv_mem (hDr'R'.trans hR'V) (inv_mem_of_not_mem_nonUnits (hR'V (hDr'R' hh'D)) hh'N).2
  have hiceDr' : IsIntClosedInFracE Dr' := by
    rintro z ⟨a, ha, b, hb, hb0, rfl⟩ hint
    have hBDr' : B ≤ Dr' := fun b hb => mem_decompositionRing_iff.2
      ⟨hBR' hb, fun τ _ => τ.commutes (⟨b, hBF hb⟩ : F)⟩
    have hzB : IsIntegral B (a / b) :=
      FieldCriterion.isIntegral_trans_subalgebra hBDr' (fun y hy => ((memR' y).1 (hDr'R' hy)).1) hint
    refine mem_decompositionRing_iff.2 ⟨(memR' _).2 ⟨hzB, Ω.div_mem ((memR' a).1 (hDr'R' ha)).2
      ((memR' b).1 (hDr'R' hb)).2⟩, fun σ hσ => ?_⟩
    rw [map_div₀, (mem_decompositionRing_iff.1 ha).2 σ hσ, (mem_decompositionRing_iff.1 hb).2 σ hσ]

  have hfixF : ∀ τ : E ≃ₐ[K] E, (∀ b ∈ B, τ b = b) → ∀ c : F, τ (c : E) = c := by
    intro τ hτ c
    obtain ⟨a, ha, b, hb, -, he⟩ := InvariantIdeals.exists_div_ne_zero_of_mem_fractionFieldIn (c : E) c.2
    rw [he, map_div₀, hτ a ha, hτ b hb]
  have hσR' : ∀ τ : E ≃ₐ[F] E, ∀ y ∈ R', τ y ∈ R' := fun τ y hy => algEquiv_apply_mem_integralClosureInField hBF τ hy
  have hGdec : ∀ τ : E ≃ₐ[K] E, ∀ (_ : τ ∈ decompositionSet K (integralClosureInField A Ω) (idealSet P)) (hτB : ∀ b ∈ B, τ b = b),
      (AlgEquiv.ofRingEquiv (f := τ.toRingEquiv) (hfixF τ hτB) : E ≃ₐ[F] E) ∈ decompositionSet F R' (idealSet P') := by
    intro τ hτ hτB y hy
    show τ y ∈ idealSet P' ↔ y ∈ idealSet P'
    rw [memP', memP']
    have hτy : τ y ∈ R' := hσR' (AlgEquiv.ofRingEquiv (f := τ.toRingEquiv) (hfixF τ hτB)) y hy
    rw [aut_apply_mem_nonUnits_of_mem_decompositionSet hP hσR hτ (hR'V hy)]
    exact ⟨fun h => ⟨hy, h.2⟩, fun h => ⟨hτy, h.2⟩⟩
  have hfixU : ∀ u ∈ U', ∀ τ ∈ decompositionSet K (integralClosureInField A Ω) (idealSet P), (∀ b ∈ B, τ b = b) → τ u = u := by
    intro u hu τ hτ hτB
    have hle : U' ≤ AlgHom.equalizer ((τ : E →ₐ[K] E).restrictScalars k) (AlgHom.id k E) := by
      refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
      · intro c hc
        rw [SetLike.mem_coe, AlgHom.mem_equalizer]
        exact (mem_decompositionRing_iff.1 hc).2 _ (hGdec τ hτ hτB)
      · rintro _ rfl
        rw [SetLike.mem_coe, AlgHom.mem_equalizer]
        show τ h'⁻¹ = h'⁻¹
        have hfx : τ h' = h' := (mem_decompositionRing_iff.1 hh'D).2 _ (hGdec τ hτ hτB)
        rw [map_inv₀, hfx]
    exact (AlgHom.mem_equalizer _ _ _).1 (hle hu)
  refine ⟨U', ?_, ⟨fg_of_isEtaleOver hB.1 ?_, isIntClosedInFracE_awayE hiceDr' hh'D hh'0⟩, hU'V, hfixU, ?_⟩
  · exact hEt'
  · exact hEt'
  intro y hy hyfix

  have hyR' : y ∈ localizationAt R' P' := hVloc hy
  let G0 : Subgroup (E ≃ₐ[F] E) := decompositionSubgroup F R' (idealSet P') hσR'
  have hFE : Algebra.IsAlgebraic F E := inferInstance
  have hloc := mem_locAt_fixedSubalgebra_of_fixed F hFE G0 hP' (fun τ _ y hy => hσR' τ y hy) (fun τ hτ y hy => hτ y hy) hyR'
    (fun τ hτ => by
      have hτK : toK τ ∈ decompositionSet K (integralClosureInField A Ω) (idealSet P) := by
        intro z hz
        rw [← (mem_nonUnits_locAt_iff_mem_idealSet hP hz), ← (mem_nonUnits_locAt_iff_mem_idealSet hP (hσR (toK τ) z hz)), htoK]
        have hzW := hRloc z hz
        have hτzW : τ z ∈ localizationAt R' P' := algEquiv_mem_localizationAt_of_stable hP' τ (hσR' τ) hτ hzW
        rw [mem_nonUnits_iff_mem_nonUnits_traceIdeal hP R' hR'V hzW, mem_nonUnits_iff_mem_nonUnits_traceIdeal hP R' hR'V hτzW]
        exact aut_apply_mem_nonUnits_of_mem_decompositionSet hP' hσR' hτ hzW
      have := hyfix (toK τ) hτK (fun b hb => τ.commutes (⟨b, hBF hb⟩ : F))
      rwa [htoK] at this)
  refine locAt_le_locAt_traceIdeal hP U' hU'V (fixedSubalgebra F R' G0) ?_ _ (Ideal.comap_isPrime _ _) ?_ hloc
  · intro z hz
    have hz' := (mem_fixedSubalgebra_iff F R' G0 z).1 hz
    exact subalgebra_le_awayE Dr' h' (mem_decompositionRing_iff.2 ⟨hz'.1, fun τ hτ => hz'.2 τ hτ⟩)
  · intro z hz hzn hzN
    apply hzn
    rw [idealSet_comap_inclusion_eq_inter]
    exact ⟨(memP' z).2 ⟨fixedSubalgebra_le F R' G0 hz, hzN⟩, hz⟩

end Foliation.AllRanks.Global.Stages.QuotientChart
