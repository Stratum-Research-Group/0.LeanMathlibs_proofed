import Foliation.AllRanks.Global.InvariantIdeals.DerivationStableAway

universe u

set_option synthInstance.maxHeartbeats 400000
set_option linter.style.haveILetI false

namespace Foliation.AllRanks.Global.InvariantIdeals

open Desingularization.LogRegularModels Compat.Torification
open Statement.CompleteModels
open Statement.RationalCharts

section Main

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

set_option maxHeartbeats 4000000 in

theorem normalizedBlowupChart_normalization_isGoodAdmissibleCover [CharZero k] [IsAlgClosed k] [IsAlgClosed E] (K : IntermediateField k E)
    (hK : Algebra.IsAlgebraic K E) (F : Submodule K (Derivation k K K)) (A A₁ : Subalgebra k E) (P I : Set E)
    (hA : A.FG) (hAic : IsIntegrallyClosed A) (hKA : K ≤ fractionFieldIn A) (hPA : P ⊆ A) (hP0 : ∃ f ∈ P, f ≠ 0)
    (hgood : IsGoodAdmissibleCover K F A A₁ P) (hI : I ⊆ A) (hcos : ∀ f ∈ P, ∃ n : ℕ, f ^ n ∈ spanIn A I)
    (hS : IsIntegralClosureStable K F A₁ P I) (a : E) (ha : a ∈ spanIn A I) (ha0 : a ≠ 0) (g : E) (hg : g ∈ normalizedBlowupChart A I a)
    (hg0 : g ≠ 0) :
    IsGoodAdmissibleCover K F (awayIn (normalizedBlowupChart A I a) g) (normalizationIn (awayIn (normalizedBlowupChart A I a) g) (fractionFieldIn A₁)) P ∧
      foliationLogDerivationExtensions K F (normalizationIn (awayIn (normalizedBlowupChart A I a) g) (fractionFieldIn A₁)) P =
        derivationSpan (normalizationIn (awayIn (normalizedBlowupChart A I a) g) (fractionFieldIn A₁) : Set E) (foliationLogDerivationExtensions K F A₁ P) := by
  classical
  obtain ⟨hfg₁, hnorm₁⟩ := admissibleCover_fg_integrallyClosed hA hgood.1
  have hAA₁ : A ≤ A₁ := isAdmissibleCover_base_le hgood.1
  have hint : ∀ x ∈ A₁, IsIntegral A x := isIntegral_of_mem_isAdmissibleCover hgood.1
  have hA₁ic : IsIntegrallyClosed A₁ := isIntegrallyClosed_of_forall_isIntegral A₁ hnorm₁
  have hI₁ : I ⊆ A₁ := fun x hx => hAA₁ (hI hx)
  have ha₁ : a ∈ spanIn A₁ I := spanIn_mono_ring hAA₁ ha
  have hg₁ : g ∈ normalizedBlowupChart A₁ I a := normalizedBlowupChart_mono hAA₁ hint I hI a ha hg
  have hPA₁ : P ⊆ A₁ := fun x hx => hAA₁ (hPA hx)
  have hKA₁ : K ≤ fractionFieldIn A₁ := hKA.trans (fractionFieldIn_le_of_le' hAA₁)
  have hC : normalizationIn (awayIn (normalizedBlowupChart A I a) g) (fractionFieldIn A₁) = awayIn (normalizedBlowupChart A₁ I a) g :=
    normalizationIn_awayIn_normalizedBlowupChart hAA₁ hint I hI a ha g hg hg0

  have hNic : IsIntegrallyClosed (normalizedBlowupChart A I a) := isIntegrallyClosed_of_forall_isIntegral _ (normalizationIn_integrallyClosed (blowupChart A I a) (fractionFieldIn A))
  have hA'ic : IsIntegrallyClosed (awayIn (normalizedBlowupChart A I a) g) :=
    isIntegrallyClosed_awayIn hNic hg hg0
  have hfrA' : fractionFieldIn (awayIn (normalizedBlowupChart A I a) g) = fractionFieldIn A := by
    rw [fractionFieldIn_awayIn hg, fractionFieldIn_normalizedBlowupChart A I hI a ha]
  have hleA' : fractionFieldIn (awayIn (normalizedBlowupChart A I a) g) ≤ fractionFieldIn A₁ := by rw [hfrA']; exact fractionFieldIn_le_of_le' hAA₁
  obtain ⟨-, L₁, hL₁, hfin₁, hA₁eq, het₁⟩ := hgood.1
  have hA₁L₁ : fractionFieldIn A₁ ≤ L₁ := by rw [hA₁eq]; exact fractionFieldIn_normalizationIn_le A L₁
  have hfinA : FiniteDimensional (fractionFieldIn A) (IntermediateField.extendScalars (fractionFieldIn_le_of_le' hAA₁)) :=
    finiteDimensional_extendScalars_of_le_of_le (fractionFieldIn_le_of_le' hAA₁) hA₁L₁ hL₁ hfin₁
  have hfinA' : FiniteDimensional (fractionFieldIn (awayIn (normalizedBlowupChart A I a) g)) (IntermediateField.extendScalars hleA') :=
    finiteDimensional_extendScalars_congr' hfrA'.symm (fractionFieldIn_le_of_le' hAA₁) hleA' hfinA
  have hadm : IsAdmissibleCover (awayIn (normalizedBlowupChart A I a) g) (normalizationIn (awayIn (normalizedBlowupChart A I a) g) (fractionFieldIn A₁)) P := by
    refine ⟨hA'ic, fractionFieldIn A₁, hleA', hfinA', rfl, ?_⟩
    rw [hC]
    exact isEtaleAwayFrom_awayIn_normalizedBlowupChart hAic hA₁ic hAA₁ P I hPA hI a ha ha0 g hg hg0 hcos het₁
  rw [hC] at hadm ⊢
  set C := awayIn (normalizedBlowupChart A₁ I a) g with hCdef
  have hA₁C : A₁ ≤ C := (le_normalizedBlowupChart A₁ I hI₁ a ha₁).trans (le_awayIn _ g)
  have hPC : P ⊆ C := fun x hx => hA₁C (hPA₁ hx)
  have hfrC : fractionFieldIn C = fractionFieldIn A₁ := by
    rw [hCdef, fractionFieldIn_awayIn hg₁, fractionFieldIn_normalizedBlowupChart A₁ I hI₁ a ha₁]
  have hKC : K ≤ fractionFieldIn C := by rw [hfrC]; exact hKA₁
  have hCfg : C.FG := awayIn_fg _ (normalizedBlowupChart_fg_of_mem_spanIn A₁ hfg₁ I hI₁ a ha₁) g
  have hCic : IsIntegrallyClosed C := by
    have hN₁ic : IsIntegrallyClosed (normalizedBlowupChart A₁ I a) := isIntegrallyClosed_of_forall_isIntegral _ (normalizationIn_integrallyClosed (blowupChart A₁ I a) (fractionFieldIn A₁))
    exact isIntegrallyClosed_awayIn hN₁ic hg₁ hg0

  have hup : ∀ θ ∈ foliationLogDerivationExtensions K F A₁ P, θ ∈ foliationLogDerivationExtensions K F C P := by
    intro θ hθ
    obtain ⟨-, hθA₁, -⟩ := (mem_foliationLogDerivationExtensions_iff K F A₁ P θ).1 hθ
    have ha' : a ∈ spanIn A₁ (integralClosureIdeal A₁ I) := Submodule.span_mono (subset_integralClosureIdeal hI₁) ha₁
    have hθN : ∀ y ∈ normalizedBlowupChart A₁ I a, θ y ∈ normalizedBlowupChart A₁ I a := by
      have h := derivation_mem_normalizedBlowupChart A₁ hfg₁ (integralClosureIdeal A₁ I) (integralClosureIdeal_subset A₁ I) a ha' ha0 θ hθA₁
        (isIdealSpanStable_integralClosureIdeal K F A₁ P I hS θ hθ)
      rwa [normalizedBlowupChart_integralClosureIdeal A₁ I hI₁ a ha₁] at h
    exact mem_foliationLogDerivationExtensions_of_le_of_mapsTo K F hA₁C hPA₁ θ hθ (derivation_mapsTo_awayE hθN hg₁ hg0)

  obtain ⟨hfree, hfinT, hrank⟩ := hgood.2.1
  haveI := hfree
  haveI := hfinT
  let b : Module.Basis (Fin (Module.finrank K F)) A₁ (foliationLogDerivations K F A₁ P) :=
    Module.finBasisOfFinrankEq A₁ (foliationLogDerivations K F A₁ P) hrank
  obtain ⟨θ, hθ⟩ := exists_extensions_of_basis K hK F A₁ P hKA₁ b
  have hli : LinearIndependent E θ := linearIndependent_basis_extensions K F A₁ P b θ hθ
  have hθC : ∀ i, ∀ c ∈ C, θ i c ∈ C := fun i => ((mem_foliationLogDerivationExtensions_iff K F C P (θ i)).1 (hup _ (hθ i).1)).2.1
  set T₁ : Submodule C (Derivation k C C) :=
    Submodule.span C (Set.range fun i => restrictDerivationSubalgebra C (θ i) (hθC i)) with hT₁def
  have hliC := linearIndependent_restrictDerivationSubalgebra K hK hKC θ hli hθC
  let bT : Module.Basis (Fin (Module.finrank K F)) C T₁ := Module.Basis.span hliC
  have hT₁free : Module.Free C T₁ := Module.Free.of_basis bT
  have hT₁fin : Module.Finite C T₁ := Module.Finite.of_basis bT
  have hT₁rank : Module.finrank C T₁ = Module.finrank K F := by
    rw [Module.finrank_eq_card_basis bT, Fintype.card_fin]
  have hT₁le : T₁ ≤ foliationLogDerivations K F C P := by
    rw [hT₁def, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact restrictDerivationSubalgebra_mem_foliationLogDerivations K F C P (θ i) (hup _ (hθ i).1) (hθC i)
  have hext : ∀ η ∈ foliationLogDerivationExtensions K F A₁ P, η ∈ derivationExtensions K F C T₁ := by
    intro η hη
    obtain ⟨cc, hcc⟩ := eq_sum_smul_of_basis_extensions K hK F A₁ P hKA₁ b θ hθ η hη
    refine ⟨((mem_foliationLogDerivationExtensions_iff K F A₁ P η).1 hη).1, ?_⟩
    have hos : η ∈ derivationSpan (C : Set E) (Set.range θ) :=
      ⟨_, fun i => (cc i : E), θ, fun i => hA₁C (cc i).2, fun i => ⟨i, rfl⟩, hcc⟩
    obtain ⟨δ, hδ, hδη⟩ := exists_mem_span_restrictDerivationSubalgebra_of_mem_derivationSpan θ hθC η hos
    exact ⟨δ, hδ, hδη⟩

  have hoff : ∀ δ ∈ foliationLogDerivations K F C P, ∀ f (hf : f ∈ C), f ∈ P → ∃ N : ℕ, (⟨f, hf⟩ : C) ^ N • δ ∈ T₁ := by
    intro δ hδ f hfC hfP
    by_cases hf0 : f = 0
    · refine ⟨1, ?_⟩
      have : (⟨f, hfC⟩ : C) = 0 := Subtype.ext hf0
      rw [this, pow_one, zero_smul]; exact T₁.zero_mem
    obtain ⟨η, ⟨hηT, hηδ⟩, -⟩ := tsharp_existsUnique_ext K hK F C P hKC δ hδ
    have hη1 := foliationLogDerivationExtensions_subset_awayIn K F C P hfP hfC hf0 η hηT
    obtain ⟨m, hm⟩ := hcos f hfP
    have hm₁ : f ^ m ∈ spanIn A₁ I := spanIn_mono_ring hAA₁ hm
    have het : IsEtaleOver (awayIn A₁ f) (awayIn C f) :=
      isEtaleOver_awayIn_normalizedBlowupChart hA₁ic I hI₁ a ha₁ ha0 g hg₁ hg0 (hPA₁ hfP) hf0 hm₁
    have hKAf : K ≤ fractionFieldIn (awayIn A₁ f) := by rw [fractionFieldIn_awayIn (hPA₁ hfP)]; exact hKA₁
    have hPAf : P ⊆ awayIn A₁ f := fun x hx => le_awayIn A₁ f (hPA₁ hx)
    have h10a := foliationLogDerivationExtensions_etale_eq_span K hK F (awayIn A₁ f) (awayIn C f) P (awayIn_fg A₁ hfg₁ f) hKAf hPAf het
    have h10b := foliationLogDerivationExtensions_etale_eq_span K hK F A₁ (awayIn A₁ f) P hfg₁ hKA₁ hPA₁
      (FieldCriterion.isEtaleOver_awayIn_self A₁ (hPA₁ hfP) hf0)
    rw [h10a, h10b] at hη1
    have hmulCf : ∀ x ∈ (awayIn C f : Set E), ∀ y ∈ (awayIn C f : Set E), x * y ∈ (awayIn C f : Set E) :=
      fun x hx y hy => (awayIn C f).mul_mem hx hy
    have hη2 : η ∈ derivationSpan (awayIn C f : Set E) (foliationLogDerivationExtensions K F A₁ P) :=
      derivationSpan_derivationSpan_subset _ _ _ _ (fun x hx => awayIn_mono' hA₁C f hx) hmulCf (subset_refl _) hη1
    obtain ⟨r, cc, ηs, hcc, hηs, hsum⟩ := hη2
    choose M hM using fun i => exists_pow_mul_mem_of_mem_awayIn C hfC (cc i) (hcc i)
    set Mx := ∑ i, M i with hMx
    have hMle : ∀ i, M i ≤ Mx := fun i =>
      Finset.single_le_sum (fun j _ => Nat.zero_le (M j)) (Finset.mem_univ i)
    have hcl : ∀ i, f ^ Mx * cc i ∈ C := by
      intro i
      have e : f ^ Mx * cc i = f ^ (Mx - M i) * (f ^ M i * cc i) := by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (hMle i)]
      rw [e]; exact C.mul_mem (C.pow_mem hfC _) (hM i)
    choose δs hδs hδsη using fun i => (hext (ηs i) (hηs i)).2
    refine ⟨Mx, ?_⟩
    have heq : (⟨f, hfC⟩ : C) ^ Mx • δ = ∑ i, (⟨f ^ Mx * cc i, hcl i⟩ : C) • δs i := by
      apply Derivation.ext
      intro x
      apply Subtype.ext
      rw [Derivation.smul_apply, smul_eq_mul, derivation_finsetSum_apply]
      push_cast
      rw [← hηδ x, hsum, derivation_finsetSum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [Derivation.smul_apply, Pi.smul_apply, smul_eq_mul, hδsη i x]
      push_cast
      ring
    rw [heq]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (hδs i))

  have hpg2 : ∀ μ : AddValuation (fractionFieldIn C) (WithTop ℤ), IsHeightOneBoundaryValuation C P μ →
      foliationValuationLattice K F (fractionFieldIn C) μ ⊆ derivationSpan (valuationRingIn (fractionFieldIn C) μ) (derivationExtensions K F C T₁) := by
    have hPG2 : LatticesInValuationSpans K F A₁ P := hgood.2.2
    unfold LatticesInValuationSpans at hPG2
    rw [← hfrC] at hPG2
    rintro μ ⟨hdiv, Q, hQ, -, hPQ, hO⟩
    rw [localizationAt_ideal_eq_localizationAt hQ] at hO
    have hcent : IsDivisorialCenteredOver (fractionFieldIn C) A₁ P μ := by
      refine ⟨hdiv, fun x hx => ?_, fun x hx => ?_⟩
      · rw [hO]; exact self_le_localizationAt C Q (hA₁C hx)
      · exact ⟨mem_fractionFieldIn_of_mem C (hPC hx), pos_of_mem_prime C Q hQ μ hO ⟨x, hPC hx⟩ (hPQ x (hPC hx) hx)⟩
    exact (hPG2 μ hcent).trans (derivationSpan_mono _ (fun η hη => hext η hη))

  have hT : T₁ = foliationLogDerivations K F C P :=
    freeSubmoduleEqLogDerivations k E K hK F C P hCfg hCic hKC hPC hP0 T₁ hT₁le hT₁free hT₁fin hT₁rank hoff hpg2
  have hEq : foliationLogDerivationExtensions K F C P = derivationSpan (C : Set E) (foliationLogDerivationExtensions K F A₁ P) := by
    apply Set.Subset.antisymm
    · rintro η ⟨-, δ, hδ, hηδ⟩
      rw [← hT] at hδ
      obtain ⟨cc, hcc⟩ := (Submodule.mem_span_range_iff_exists_fun C).1 hδ
      refine ⟨_, fun i => (cc i : E), θ, fun i => (cc i).2, fun i => (hθ i).1, ?_⟩
      apply derivation_ext_of_agree_on_chart K hK C hKC
      intro x hx
      rw [hηδ ⟨x, hx⟩, ← hcc, derivation_finsetSum_apply, derivation_finsetSum_apply]
      push_cast
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [Derivation.smul_apply, Pi.smul_apply, smul_eq_mul]
      rfl
    · rintro η ⟨r, cc, ηs, hcc, hηs, rfl⟩
      exact sum_smul_mem_foliationLogDerivationExtensions K F C P cc ηs hcc (fun i => hup _ (hηs i))
  have hPG1 : LogDerivationsFreeOfRank K F C P := by
    unfold LogDerivationsFreeOfRank
    rw [← hT]
    exact ⟨hT₁free, hT₁fin, hT₁rank⟩
  exact ⟨⟨hadm, hPG1, latticesInValuationSpans_of_le K hK F A₁ C P hA₁C hfg₁ hnorm₁ hKA₁ hPA₁ hgood.2.2 hup⟩, hEq⟩

end Main

section Glue

theorem le_fracE_etaleNeighborhood_ring {k E : Type u} [Field k] [Field E] [Algebra k E] {K : IntermediateField k E}
    {V : Model k K} (N : EtaleNeighborhood K V) : K ≤ fractionFieldIn N.etaleRing := by
  intro z hz
  obtain ⟨a', ha', b', hb', -, hzab⟩ := N.isChart_piece.2.1 ⟨z, hz⟩
  have e : z = ((a' / b' : K) : E) := congrArg Subtype.val hzab
  rw [e, IntermediateField.coe_div]
  exact div_mem (mem_fractionFieldIn_of_mem _ (coe_mem_etaleRing N ha')) (mem_fractionFieldIn_of_mem _ (coe_mem_etaleRing N hb'))

theorem nbl_isGoodAdmissibleCover_of_integralClosure_stable (h6e : InvariantIdealStableOnEveryCover.{u}) : NormalizedBlowupChartGoodCover.{u} := by
  intro k E _ _ _ _ _ _ K hK F W πW V c hset hpre hc hinv N A₁ hgood a ha ha0 g hg hg0
  have hS := h6e k E K hK F W πW V c hset hpre hc hinv N A₁ hgood
  have hVW : V ⊆ W := hset.2.2.2.1
  obtain ⟨Sπ, -, hSπB, ⟨f, hfS, hf0⟩, hSπ⟩ := hset.2.1 N.piece N.isChart_piece (N.spec_piece_subset.trans hVW)
  have hP0 : ∃ x ∈ sectionsOnPiece K πW N.piece, x ≠ 0 :=
    ⟨(f : E), mem_sectionsOnPiece_of_generators N πW Sπ hSπB hSπ f hfS, fun h => hf0 (Subtype.ext h)⟩
  exact normalizedBlowupChart_normalization_isGoodAdmissibleCover K hK F N.etaleRing A₁ (sectionsOnPiece K πW N.piece) (sectionsOnPiece K c N.piece) (etaleNeighborhood_fg N) N.isIntegrallyClosed
    (le_fracE_etaleNeighborhood_ring N) (sectionsOnPiece_subset_etaleRing N πW) hP0 hgood (sectionsOnPiece_subset_etaleRing N c) (pow_mem_spanIn_of_isCosupportedIn hc hinv.1 N) hS a ha ha0 g hg hg0

end Glue

end Foliation.AllRanks.Global.InvariantIdeals
