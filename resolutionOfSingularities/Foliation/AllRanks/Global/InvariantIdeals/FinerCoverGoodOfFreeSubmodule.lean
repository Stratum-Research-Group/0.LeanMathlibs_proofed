import Foliation.AllRanks.Global.InvariantIdeals.BasisExtensions

universe u

set_option synthInstance.maxHeartbeats 400000
set_option linter.style.haveILetI false

namespace Foliation.AllRanks.Global.InvariantIdeals

open Compat.Torification
open Statement.CompleteModels
open Statement.RationalCharts

section Assembly

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem latticesInValuationSpans_of_le_of_subset [CharZero k] [IsAlgClosed k] [IsAlgClosed E] (K : IntermediateField k E)
    (hK : Algebra.IsAlgebraic K E) (F : Submodule K (Derivation k K K)) (C C' : Subalgebra k E) (P : Set E)
    (hCC' : C ≤ C') (hfg : C.FG) (hnorm : ∀ x ∈ fractionFieldIn C, IsIntegral C x → x ∈ C) (hKC : K ≤ fractionFieldIn C)
    (hP : P ⊆ C) (hPG2 : LatticesInValuationSpans K F C P) (S' : Set (Derivation k E E)) (hT : foliationLogDerivationExtensions K F C P ⊆ S') :
    ∀ μ : AddValuation (fractionFieldIn C') (WithTop ℤ), IsDivisorialCenteredOver (fractionFieldIn C') C' P μ →
      foliationValuationLattice K F (fractionFieldIn C') μ ⊆ derivationSpan (valuationRingIn (fractionFieldIn C') μ) S' := by
  intro μ hμ
  have hfr : fractionFieldIn C ≤ fractionFieldIn C' := fractionFieldIn_le_of_le hCC'
  have hμdiv := hμ.1
  letI : Algebra (fractionFieldIn C) (fractionFieldIn C') := (IntermediateField.inclusion hfr).toRingHom.toAlgebra
  haveI : IsScalarTower k (fractionFieldIn C) (fractionFieldIn C') := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : FiniteDimensional (fractionFieldIn C) (fractionFieldIn C') := by
    obtain ⟨A'', ⟨t'', ht''⟩, _, hfr'', -⟩ := hμdiv.2.2
    let ι : fractionFieldIn C' →ₐ[fractionFieldIn C] E :=
      { toRingHom := ((fractionFieldIn C').val : fractionFieldIn C' →+* E)
        commutes' := fun _ => rfl }
    have hint : ∀ x ∈ (t'' : Set (fractionFieldIn C')), IsIntegral (fractionFieldIn C) x := by
      intro x _
      have h1 : IsIntegral (fractionFieldIn C) (ι x) := isIntegral_of_isAlgebraic_of_le K (fractionFieldIn C) hK hKC (x : E)
      exact (isIntegral_algHom_iff ι (fun u v huv => Subtype.ext huv)).1 h1
    haveI : FiniteDimensional (fractionFieldIn C) (IntermediateField.adjoin (fractionFieldIn C) (t'' : Set (fractionFieldIn C'))) :=
      IntermediateField.finiteDimensional_adjoin hint
    have htop : IntermediateField.adjoin (fractionFieldIn C) (t'' : Set (fractionFieldIn C')) = ⊤ := by
      refine eq_top_iff.2 (fun x _ => ?_)
      obtain ⟨p, hp, q, hq, _, rfl⟩ := hfr'' x
      have hle : A'' ≤ (IntermediateField.adjoin (fractionFieldIn C)
          (t'' : Set (fractionFieldIn C'))).toSubalgebra.restrictScalars k := by
        rw [← ht'', Algebra.adjoin_le_iff]
        intro z hz
        exact IntermediateField.subset_adjoin (fractionFieldIn C) _ hz
      exact (IntermediateField.adjoin (fractionFieldIn C) (t'' : Set (fractionFieldIn C'))).div_mem (hle hp) (hle hq)
    rw [htop] at this
    exact (IntermediateField.topEquiv (F := fractionFieldIn C) (E := fractionFieldIn C')).toLinearEquiv.finiteDimensional
  have hKfg := top_fg_fractionFieldIn C hfg hnorm
  obtain ⟨e, he, ν₀, hdiv₀, hspec⟩ := Curves.GaloisCharts.exists_divisorial_restrict_eq_nsmul hKfg μ hμdiv
  have hval : ∀ (w : E) (hw1 : w ∈ fractionFieldIn C) (hw2 : w ∈ fractionFieldIn C'), μ ⟨w, hw2⟩ = e • ν₀ ⟨w, hw1⟩ :=
    fun w hw1 _ => hspec ⟨w, hw1⟩
  have hO : valuationRingIn (fractionFieldIn C) ν₀ ⊆ valuationRingIn (fractionFieldIn C') μ := by
    rintro w ⟨hw, hv⟩
    refine ⟨hfr hw, ?_⟩
    rw [hval w hw (hfr hw)]
    exact nsmul_nonneg hv e
  have hcent : IsDivisorialCenteredOver (fractionFieldIn C) C P ν₀ := by
    refine ⟨hdiv₀, fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨h2, hv⟩ := hμ.2.1 x (hCC' hx)
      have h1 : x ∈ fractionFieldIn C := mem_fractionFieldIn_of_mem C hx
      refine ⟨h1, nonneg_of_nsmul_nonneg_withTop he ?_⟩
      rw [← hval x h1 h2]; exact hv
    · obtain ⟨h2, hv⟩ := hμ.2.2 x hx
      have h1 : x ∈ fractionFieldIn C := mem_fractionFieldIn_of_mem C (hP hx)
      refine ⟨h1, pos_of_nsmul_pos_withTop he ?_⟩
      rw [← hval x h1 h2]; exact hv
  have hL := (lmu_finiteExtension k E K hK F (fractionFieldIn C) (fractionFieldIn C') hKC hfr ν₀ μ hdiv₀ hμdiv
    ⟨e, he, fun x => hspec x⟩).1
  intro θ hθ
  rw [hL] at hθ
  exact derivationSpan_derivationSpan_subset _ _ _ _ hO (mul_mem_valuationRingIn (fractionFieldIn C') μ) hT
    (derivationSpan_mono _ (hPG2 ν₀ hcent) hθ)

set_option maxHeartbeats 1600000 in

theorem finerCoverGood_of_freeSubmoduleEqLogDerivations (h1b : FreeSubmoduleEqLogDerivations.{u}) : FinerCoverGood.{u} := by
  intro k E _ _ _ _ _ _ K hK F A A₁ P hA hKA hPA hP0 hgood A₂ h₂ hfr
  classical
  obtain ⟨h₁, hPG1, hPG2⟩ := hgood
  have hcl1 := foliationLogDerivationExtensions_mapsTo_finerCover K hK F A A₁ A₂ P hA hKA hPA hP0 h₁ h₂ hfr
  have hA₁₂ : A₁ ≤ A₂ := le_of_isAdmissibleCover_of_fractionFieldIn_le h₁ h₂ hfr
  have hAA₁ : A ≤ A₁ := isAdmissibleCover_base_le h₁
  have hPA₁ : P ⊆ A₁ := fun x hx => hAA₁ (hPA hx)
  have hPA₂ : P ⊆ A₂ := fun x hx => hA₁₂ (hPA₁ hx)
  obtain ⟨hfg₁, hnorm₁⟩ := admissibleCover_fg_integrallyClosed hA h₁
  obtain ⟨hfg₂, hnorm₂⟩ := admissibleCover_fg_integrallyClosed hA h₂
  have hK1 : K ≤ fractionFieldIn A₁ := le_trans hKA (fractionFieldIn_le_of_le hAA₁)
  have hK2 : K ≤ fractionFieldIn A₂ := le_trans hK1 hfr
  obtain ⟨hfree, hfin, hrank⟩ := hPG1
  haveI := hfree
  haveI := hfin
  set n := Module.finrank K F with hn
  let b : Module.Basis (Fin n) A₁ (foliationLogDerivations K F A₁ P) := Module.finBasisOfFinrankEq A₁ _ hrank
  obtain ⟨θ, hθ⟩ := exists_extensions_of_basis K hK F A₁ P hK1 b
  have hli := linearIndependent_basis_extensions K F A₁ P b θ hθ
  have hpres : ∀ i, ∀ c ∈ A₂, θ i c ∈ A₂ := fun i => hcl1 (θ i) (hθ i).1
  have hliT := linearIndependent_restrictDerivationSubalgebra K hK hK2 θ hli hpres
  set g : Fin n → Derivation k A₂ A₂ := fun i => restrictDerivationSubalgebra A₂ (θ i) (hpres i) with hgdef
  set T₁ : Submodule A₂ (Derivation k A₂ A₂) := Submodule.span A₂ (Set.range g) with hT₁
  have hup : ∀ η ∈ foliationLogDerivationExtensions K F A₁ P, η ∈ foliationLogDerivationExtensions K F A₂ P :=
    fun η hη => mem_foliationLogDerivationExtensions_of_le_of_mapsTo K F hA₁₂ hPA₁ η hη (hcl1 η hη)

  have hsub0 : ∀ η ∈ foliationLogDerivationExtensions K F A₁ P, η ∈ derivationSpan (A₂ : Set E) (Set.range θ) := by
    intro η hη
    obtain ⟨a, ha⟩ := eq_sum_smul_of_basis_extensions K hK F A₁ P hK1 b θ hθ η hη
    exact ⟨n, fun i => (a i : E), θ, fun i => hA₁₂ (a i).2, fun i => ⟨i, rfl⟩, ha⟩
  have hsub1 : foliationLogDerivationExtensions K F A₁ P ⊆ derivationExtensions K F A₂ T₁ := by
    intro η hη
    obtain ⟨δ, hδ, hδv⟩ := exists_mem_span_restrictDerivationSubalgebra_of_mem_derivationSpan θ hpres η (hsub0 η hη)
    exact ⟨((mem_foliationLogDerivationExtensions_iff K F A₁ P η).1 hη).1, δ, hδ, hδv⟩
  have hT1le : T₁ ≤ foliationLogDerivations K F A₂ P := by
    rw [hT₁, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact restrictDerivationSubalgebra_mem_foliationLogDerivations K F A₂ P (θ i) (hup _ (hθ i).1) (hpres i)
  let bT : Module.Basis (Fin n) A₂ T₁ := Module.Basis.span hliT
  have hfreeT : Module.Free A₂ T₁ := Module.Free.of_basis bT
  have hfinT : Module.Finite A₂ T₁ := Module.Finite.of_basis bT
  have hrankT : Module.finrank A₂ T₁ = Module.finrank K F := by
    rw [Module.finrank_eq_card_basis bT, Fintype.card_fin]

  have hoff : ∀ δ ∈ foliationLogDerivations K F A₂ P, ∀ f (hf : f ∈ A₂), f ∈ P → ∃ N : ℕ, (⟨f, hf⟩ : A₂) ^ N • δ ∈ T₁ := by
    intro δ hδ f hf hfP
    by_cases hf0 : f = 0
    · refine ⟨1, ?_⟩
      have : (⟨f, hf⟩ : A₂) ^ 1 • δ = 0 := by
        have h0 : (⟨f, hf⟩ : A₂) = 0 := Subtype.ext hf0
        rw [h0, pow_one, zero_smul]
      rw [this]
      exact T₁.zero_mem
    obtain ⟨θd, ⟨hθd, hθdv⟩, -⟩ := tsharp_existsUnique_ext K hK F A₂ P hK2 δ hδ
    have hθa := foliationLogDerivationExtensions_subset_awayIn K F A₂ P hfP hf hf0 θd hθd
    obtain ⟨-, L₁, hL₁, -, -, het₁⟩ := h₁
    obtain ⟨-, L₂, hL₂, -, -, het₂⟩ := h₂
    have het : IsEtaleOver (awayIn A₁ f) (awayIn A₂ f) :=
      isEtaleOver_cancel (het₁ f hfP hf0) (het₂ f hfP hf0) (awayIn_mono hA₁₂ f)
    have hPaw : P ⊆ awayIn A₁ f := fun x hx => Algebra.subset_adjoin (Or.inl (hPA₁ hx))
    have hKaw : K ≤ fractionFieldIn (awayIn A₁ f) :=
      le_trans hK1 (fractionFieldIn_le_of_le (fun x hx => Algebra.subset_adjoin (Or.inl hx)))
    have h10 := foliationLogDerivationExtensions_etale_eq_span K hK F (awayIn A₁ f) (awayIn A₂ f) P (awayIn_fg A₁ hfg₁ f) hKaw hPaw het
    rw [h10] at hθa
    have hmulA₂ := subalgebra_mul_mem A₂
    have hfN : ∀ N : ℕ, f ^ N ∈ (A₂ : Set E) := fun N => A₂.pow_mem hf N
    have hW : ∀ η ∈ derivationSpan (awayIn A₂ f : Set E) (foliationLogDerivationExtensions K F (awayIn A₁ f) P),
        ∃ N : ℕ, f ^ N • η ∈ derivationSpan (A₂ : Set E) (Set.range θ) := by
      rintro η ⟨m, c, η', hc, hη', rfl⟩
      refine Finset.sum_induction _ (fun x => ∃ N : ℕ, f ^ N • x ∈ derivationSpan (A₂ : Set E) (Set.range θ)) ?_ ?_ ?_
      · rintro x y ⟨N₁, h₁'⟩ ⟨N₂, h₂'⟩
        refine ⟨N₁ + N₂, ?_⟩
        have e : f ^ (N₁ + N₂) • (x + y) = f ^ N₂ • (f ^ N₁ • x) + f ^ N₁ • (f ^ N₂ • y) := by
          rw [smul_add, smul_smul, smul_smul, ← pow_add, ← pow_add, add_comm N₂ N₁]
        rw [e]
        exact add_mem_derivationSpan _ _ (smul_mem_derivationSpan _ _ hmulA₂ (hfN N₂) h₁') (smul_mem_derivationSpan _ _ hmulA₂ (hfN N₁) h₂')
      · exact ⟨0, by rw [smul_zero]; exact zero_mem_derivationSpan' _ _⟩
      · intro j _
        obtain ⟨m₁, hm₁⟩ := exists_pow_mul_mem_of_mem_awayIn A₂ hf (c j) (hc j)
        obtain ⟨M, hM⟩ := exists_pow_smul_mem_foliationLogDerivationExtensions K F A₁ hfg₁ P hfP (hPA₁ hfP) (η' j) (hη' j)
        refine ⟨m₁ + M, ?_⟩
        have e : f ^ (m₁ + M) • (c j • η' j) = (f ^ m₁ * c j) • (f ^ M • η' j) := by
          rw [smul_smul, smul_smul, pow_add]; ring_nf
        rw [e]
        exact smul_mem_derivationSpan _ _ hmulA₂ hm₁ (hsub0 _ hM)
    obtain ⟨N, hN⟩ := hW θd hθa
    obtain ⟨δ', hδ'T, hδ'v⟩ := exists_mem_span_restrictDerivationSubalgebra_of_mem_derivationSpan θ hpres (f ^ N • θd) hN
    refine ⟨N, ?_⟩
    have e : (⟨f, hf⟩ : A₂) ^ N • δ = δ' := by
      apply Derivation.ext
      intro x
      apply Subtype.ext
      rw [← hδ'v x, Derivation.smul_apply, Derivation.smul_apply, smul_eq_mul, smul_eq_mul, hθdv x]
      push_cast
      rfl
    rw [e]
    exact hδ'T

  have hμ : ∀ μ : AddValuation (fractionFieldIn A₂) (WithTop ℤ), IsHeightOneBoundaryValuation A₂ P μ →
      foliationValuationLattice K F (fractionFieldIn A₂) μ ⊆ derivationSpan (valuationRingIn (fractionFieldIn A₂) μ) (derivationExtensions K F A₂ T₁) := by
    intro μ hμ1
    obtain ⟨hdiv, Q, hQ, -, hPQ, hO⟩ := hμ1
    rw [localizationAt_ideal_eq_localizationAt hQ] at hO
    apply latticesInValuationSpans_of_le_of_subset K hK F A₁ A₂ P hA₁₂ hfg₁ hnorm₁ hK1 hPA₁ hPG2 _ hsub1 μ
    refine ⟨hdiv, fun x hx => ?_, fun x hx => ?_⟩
    · rw [hO]; exact self_le_localizationAt A₂ Q hx
    · exact ⟨mem_fractionFieldIn_of_mem A₂ (hPA₂ hx),
        pos_of_mem_prime A₂ Q hQ μ hO ⟨x, hPA₂ hx⟩ (hPQ x (hPA₂ hx) hx)⟩
  have hIC2 : IsIntegrallyClosed A₂ := isIntegrallyClosed_of_forall_isIntegral A₂ hnorm₂
  have hEq : T₁ = foliationLogDerivations K F A₂ P :=
    h1b k E K hK F A₂ P hfg₂ hIC2 hK2 hPA₂ hP0 T₁ hT1le hfreeT hfinT hrankT hoff hμ

  have hcl2 : foliationLogDerivationExtensions K F A₂ P = derivationSpan (A₂ : Set E) (foliationLogDerivationExtensions K F A₁ P) := by
    apply Set.Subset.antisymm
    · intro η hη
      obtain ⟨-, hηC, -⟩ := (mem_foliationLogDerivationExtensions_iff K F A₂ P η).1 hη
      have hδ : restrictDerivationSubalgebra A₂ η hηC ∈ T₁ := by
        rw [hEq]; exact restrictDerivationSubalgebra_mem_foliationLogDerivations K F A₂ P η hη hηC
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun A₂).1 hδ
      refine ⟨n, fun i => (c i : E), θ, fun i => (c i).2, fun i => (hθ i).1, ?_⟩
      apply derivation_ext_of_agree_on_chart K hK A₂ hK2
      intro x hx
      have h1 := congrArg (fun D : Derivation k A₂ A₂ => ((D ⟨x, hx⟩ : A₂) : E)) hc
      simp only [derivation_finsetSum_apply, Derivation.smul_apply, smul_eq_mul] at h1
      push_cast at h1
      rw [derivation_finsetSum_apply]
      simp only [Derivation.smul_apply, smul_eq_mul]
      exact h1.symm
    · rintro η ⟨m, c, η', hc, hη', rfl⟩
      exact sum_smul_mem_foliationLogDerivationExtensions K F A₂ P c η' hc (fun j => hup _ (hη' j))
  refine ⟨hcl1, hcl2, h₂, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [← hEq]; exact hfreeT
  · rw [← hEq]; exact hfinT
  · rw [← hEq]; exact hrankT
  · exact latticesInValuationSpans_of_le K hK F A₁ A₂ P hA₁₂ hfg₁ hnorm₁ hK1 hPA₁ hPG2 hup

end Assembly

end Foliation.AllRanks.Global.InvariantIdeals
