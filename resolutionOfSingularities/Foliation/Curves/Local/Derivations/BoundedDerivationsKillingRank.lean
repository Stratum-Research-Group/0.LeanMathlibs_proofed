import Foliation.Curves.Local.Derivations.BoundedDerivationBasis

universe u

namespace Foliation.Curves.Local.Derivations
open Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω] {K : IntermediateField k Ω}
  {F : MonomialFrame K}

theorem boundedBasis_apply_coord (h : IsStandardFramedSetup K F) (h10 : ChartDerivationLatticeBasis K F) {T : BlockTower Ω} (hT : T.IsBlockTower F)
    {c : TowerChart F T} (hc : c.IsTowerChart) (E : (Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) → Derivation k Ω Ω)
    (hEa : ∀ e (a : T.stageField F T.numBlocks), E e a = ((c.basisDerivation e a : T.stageField F T.numBlocks) : Ω))
    (e e' : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) :
    E e (c.coord e') = if e = e' then (if e.isLeft then c.coord e else 1) else 0 := by
  rw [← coe_coordInTopField (coord_mem_L_top h hT hc e'), hEa, basisDerivation_coordInTopField h h10 hT hc]
  split_ifs <;> simp [coe_coordInTopField (coord_mem_L_top h hT hc e)]

theorem coord_mem_field_of_lt (h : IsStandardFramedSetup K F) {T : BlockTower Ω} (hT : T.IsBlockTower F) {c : TowerChart F T}
    (hc : c.IsTowerChart) (j : ℕ) (e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index)
    (he : ∀ p : T.Index, e = .inr (.inr p) → p.1.val < j) : c.coord e ∈ T.stageField F j := by
  rcases e with i | t | p
  · exact T.L_mono F (Nat.zero_le j) (xpow_mem_frameFieldAlgClosure h.2 (hc.isBaseChart.exponent_mem i))
  · exact T.L_mono F (Nat.zero_le j) (le_relAlgClosure _ (t_mem_frameField t))
  · exact T.L_mono F (he p rfl) (u_mem_L_succ h hT hc p)

theorem card_index_lt_eq_sum_blockLen (T : BlockTower Ω) (j : ℕ) (hj : j ≤ T.numBlocks) :
    Fintype.card {p : T.Index // p.1.val < j} = ∑ i : Fin j, T.blockLen ⟨i, lt_of_lt_of_le i.2 hj⟩ := by
  rw [Fintype.card_congr (Equiv.subtypeSigmaEquiv (fun b => Fin (T.blockLen b)) (fun b => b.val < j)),
    Fintype.card_sigma]
  let e : {b : Fin T.numBlocks // b.val < j} ≃ Fin j :=
    { toFun := fun b => ⟨b.1.val, b.2⟩
      invFun := fun i => ⟨⟨i.val, lt_of_lt_of_le i.2 hj⟩, i.2⟩
      left_inv := fun b => rfl
      right_inv := fun i => rfl }
  exact Fintype.sum_equiv e _ _ (fun b => by simp [e])

theorem finrank_boundedDerivationsKilling_add_card (h : IsStandardFramedSetup K F) (hK5 : Algebra.KurschakCompletionAlgClosed.{u}) (h14 : ChartDerivationsMonomialAndBounded K F)
    (hD8 : ExistsChartSmallEtaWithRequirements K F) (h10 : ChartDerivationLatticeBasis K F) (T T' : BlockTower Ω) (hT : T.IsBlockTower F) (hth : T.IsThick F)
    (hT' : T'.IsMaximalThick F) (j : ℕ) (hj : j ≤ T.numBlocks) :
    FiniteDimensional Ω (boundedDerivationsKilling (T.stageField F j)) ∧
      Module.finrank Ω (boundedDerivationsKilling (T.stageField F j)) + Fintype.card {p : T.Index // p.1.val < j} = T'.numElems := by
  classical
  have := h.1.1
  obtain ⟨T2, hmax, hext⟩ := exists_maxThick_extendsBySingletons h T hT hth
  have hLj : T2.stageField F j = T.stageField F j := L_eq_of_extendsBySingletons F hext j hj
  have hj2 : j ≤ T2.numBlocks := hj.trans hext.1
  have hT2 := hmax.1
  obtain ⟨c, hc⟩ := exists_isTowerChart_of_isThick hD8 hmax.1 hmax.2.1
  obtain ⟨E, hED, hEa, hexp⟩ := exists_boundedBasisDerivations h hK5 h14 h10 hmax hc

  have hkill : ∀ p : T2.Index, j ≤ p.1.val → ∀ a ∈ T2.stageField F j, E (.inr (.inr p)) a = 0 := by
    intro p hp a ha
    let D := c.basisDerivation (.inr (.inr p))
    have hz : ∀ e', (e' ≠ .inr (.inr p)) → c.coord e' ∈ derivationKernelField D := by
      intro e' hne
      have h0 : D (coordInTopField c e') = 0 := by
        rw [basisDerivation_coordInTopField h h10 hT2 hc, if_neg (Ne.symm hne)]
      have := mem_derivationKernelField_of_apply_eq_zero (D := D) h0
      rwa [coe_coordInTopField (coord_mem_L_top h hT2 hc e')] at this
    have hle := L_le_derivationKernelField_of_charZero (M := T2.stageField F T2.numBlocks) h.2 hc D j (fun i => hz (.inl i) (by simp))
      (fun t => hz (.inr (.inl t)) (by simp))
      (fun p' hp' => hz (.inr (.inr p')) (fun heq => by
        simp only [Sum.inr.injEq] at heq; subst heq; omega)) j le_rfl
    have haJ : a ∈ T2.stageField F T2.numBlocks := L_le_L_top T2 F j ha
    have h1 := hEa (.inr (.inr p)) ⟨a, haJ⟩
    rw [apply_eq_zero_of_mem_derivationKernelField (D := D) (a := ⟨a, haJ⟩) (hle ha)] at h1
    simpa using h1
  let w : {p : T2.Index // j ≤ p.1.val} → boundedDerivationsKilling (T2.stageField F j) := fun p =>
    ⟨E (.inr (.inr p.1)), Submodule.mem_inf.2 ⟨hED _, fun a ha => hkill p.1 p.2 a ha⟩⟩
  have hli : LinearIndependent Ω w := by
    rw [Fintype.linearIndependent_iff]
    intro g hg q
    have h1 : (∑ p, g p • E (.inr (.inr p.1))) = 0 := by
      have := congrArg Subtype.val hg
      simpa [w, Submodule.coe_sum] using this
    have h2 := congrArg (fun θ : Derivation k Ω Ω => θ (c.coord (.inr (.inr q.1)))) h1
    simp only [derivation_finset_sum_apply, Derivation.smul_apply, smul_eq_mul, Derivation.zero_apply,
      boundedBasis_apply_coord h h10 hT2 hc E hEa] at h2
    rw [Fintype.sum_eq_single q (fun p hpq => by
      rw [if_neg (fun heq => hpq (Subtype.ext (by simpa using heq))), mul_zero])] at h2
    simpa using h2
  have hsp : ⊤ ≤ Submodule.span Ω (Set.range w) := by
    rintro x -
    have hxD : (x : Derivation k Ω Ω) ∈ boundedDerivations k Ω := (Submodule.mem_inf.1 x.2).1
    have hxK : ∀ a ∈ T2.stageField F j, (x : Derivation k Ω Ω) a = 0 := (Submodule.mem_inf.1 x.2).2
    let θL := (x : Derivation k Ω Ω).compAlgebraMap (T2.stageField F T2.numBlocks)
    have hcoef : ∀ e, (∀ p : T2.Index, e = .inr (.inr p) → p.1.val < j) → derivationCoeff c θL e = 0 := by
      intro e he
      have h0 : θL (coordInTopField c e) = 0 := by
        rw [Derivation.compAlgebraMap_apply]
        show (x : Derivation k Ω Ω) ((coordInTopField c e : T2.stageField F T2.numBlocks) : Ω) = 0
        rw [coe_coordInTopField (coord_mem_L_top h hT2 hc e)]
        exact hxK _ (coord_mem_field_of_lt h hT2 hc j e he)
      unfold derivationCoeff; rw [h0]; simp
    have hx : (x : Derivation k Ω Ω) =
        ∑ p : {p : T2.Index // j ≤ p.1.val}, derivationCoeff c θL (.inr (.inr p.1)) • E (.inr (.inr p.1)) := by
      rw [hexp _ hxD]
      symm
      refine Fintype.sum_of_injective (fun p : {p : T2.Index // j ≤ p.1.val} => .inr (.inr p.1))
        (fun p p' hpp => Subtype.ext (by simpa using hpp)) _ _ (fun e he => ?_) (fun p => rfl)
      rw [hcoef e, zero_smul]
      intro p hep
      by_contra hlt
      exact he ⟨⟨p, not_lt.1 hlt⟩, hep.symm⟩
    have hx' : x = ∑ p, derivationCoeff c θL (.inr (.inr p.1)) • w p := by
      apply Subtype.ext
      simp only [w, Submodule.coe_sum, Submodule.coe_smul]
      exact hx
    rw [hx']
    exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
  let b := Module.Basis.mk hli hsp
  rw [← hLj]
  refine ⟨Module.Finite.of_basis b, ?_⟩
  rw [Module.finrank_eq_card_basis b]

  have hc1 : T2.numElems = T'.numElems := by
    have a1 := (finrank_boundedDerivations_eq h hK5 h14 hD8 h10 hmax).2
    have a2 := (finrank_boundedDerivations_eq h hK5 h14 hD8 h10 hT').2
    omega
  have hcnt : Fintype.card {p : T.Index // p.1.val < j} = Fintype.card {p : T2.Index // p.1.val < j} := by
    rw [card_index_lt_eq_sum_blockLen T j hj, card_index_lt_eq_sum_blockLen T2 j hj2]
    refine Fintype.sum_congr _ _ fun i => ?_
    exact ((hext.2.1 ⟨i, lt_of_lt_of_le i.2 hj2⟩ (lt_of_lt_of_le i.2 hj)).1).symm
  have hcompl : Fintype.card {p : T2.Index // j ≤ p.1.val} =
      Fintype.card {p : T2.Index // ¬ (p.1.val < j)} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun p => not_lt.symm)
  rw [hcnt, hcompl, Fintype.card_subtype_compl, ← hc1]
  have := Fintype.card_subtype_le (fun p : T2.Index => p.1.val < j)
  unfold BlockTower.numElems
  omega

end Foliation.Curves.Local.Derivations
