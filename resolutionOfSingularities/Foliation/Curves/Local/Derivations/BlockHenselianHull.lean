import Foliation.Curves.Local.Derivations.FineBlockData

open Polynomial

universe u

namespace Foliation.Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

noncomputable def blockPrefixHensHull (F : MonomialFrame K) (L : IntermediateField k Ω) {q : ℕ} (y : Fin q → Ω)
    (d : BlockData Ω q) (m : ℕ) : Subalgebra k Ω :=
  henselizationIn k (normLeOneIn L ∪ d.normalizedCoord F y '' {s | s.val < m})

section
variable [IsUltrametricDist Ω] {L : IntermediateField k Ω} {q : ℕ} {y : Fin q → Ω} {d : BlockData Ω q}

theorem blockPrefixHensHull_mono {m m' : ℕ} (h : m ≤ m') : blockPrefixHensHull F L y d m ≤ blockPrefixHensHull F L y d m' :=
  henselizationIn_mono (Set.union_subset_union_right _
    (Set.image_mono fun s (hs : s.val < m) => show s.val < m' from lt_of_lt_of_le hs h))

theorem normLeOneIn_subset_blockPrefixHensHull (m : ℕ) : normLeOneIn L ⊆ blockPrefixHensHull F L y d m := fun _ hx => subset_henselizationIn' _ (Or.inl hx)

theorem u_mem_blockPrefixHensHull {m : ℕ} (t : Fin q) (ht : t.val < m) : d.normalizedCoord F y t ∈ blockPrefixHensHull F L y d m :=
  subset_henselizationIn' _ (Or.inr ⟨t, ht, rfl⟩)

theorem isDominatedHenselianSubring_blockPrefixHensHull [IsAlgClosed Ω] (hF : F.IsMonomialFrame)
    (hk : ∀ c : k, ‖algebraMap k Ω c‖ ≤ 1) (hL : IsBaseField F L) (hd : IsBlockData K L y d)
    (m : ℕ) : IsDominatedHenselianSubring (blockPrefixHensHull F L y d m) := by
  refine isDominatedHenselianSubring_henselizationIn (H := integerSubalgebra (relAlgClosureAdjoin L (Set.range y)) hk) ?_
    (isDominatedHenselianSubring_integerSubalgebra (relAlgClosure_relAlgClosure _) hk)
  rintro x (hx | ⟨t, -, rfl⟩)
  · exact ⟨le_relAlgClosureAdjoin _ _ hx.1, hx.2⟩
  · exact ⟨u_mem_relAlgClosureAdjoin hF hL.2.1 hd t, (norm_u_lt_one hF hd t).le⟩

end

theorem isBaseField_relAlgClosureAdjoin {L : IntermediateField k Ω} (hL : IsBaseField F L) {q : ℕ}
    {y : Fin q → Ω} (hyK : ∀ t, y t ∈ algClosureInCompletion K) (s : Set (Fin q)) :
    IsBaseField F (relAlgClosureAdjoin L (y '' s)) := by
  refine ⟨relAlgClosure_relAlgClosure _, hL.2.1.trans (le_relAlgClosureAdjoin _ _), ?_⟩
  apply relAlgClosure_le_relAlgClosure_of_le_relAlgClosure
  rw [IntermediateField.adjoin_le_iff]
  rintro x (hx | ⟨t, -, rfl⟩)
  · exact hL.2.2 hx
  · exact hyK t

theorem norm_sub_eq_right_of_norm_lt [IsUltrametricDist Ω] {x z : Ω} (h : ‖x‖ < ‖z‖) : ‖x - z‖ = ‖z‖ := by
  apply le_antisymm
  · rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (by rw [norm_neg]; exact max_le h.le le_rfl)
  · have e : z = x - (x - z) := by ring
    have h2 : ‖z‖ ≤ max ‖x‖ ‖x - z‖ := by
      conv_lhs => rw [e]
      rw [sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (by rw [norm_neg])
    rcases le_max_iff.mp h2 with h3 | h3
    · exact absurd h3 (not_le.mpr h)
    · exact h3

theorem eventuallyFine_mem_blockPrefixHensHull_succ (hF : F.IsMonomialFrame) (hStdK : IsStandardSetup K) (hD : ValueGroupAndRankBounds K F) (hL1 : MonomialExpansionFacts K F)
    (hL3 : BreadthNotAttainedAndApproximation K F) (hE2b : HenselizationInNormalForm K) (hE4 : IntegersOfAlgClosureEqHenselizationIn K)
    {L : IntermediateField k Ω} (hL : IsBaseField F L) {q : ℕ} {y : Fin q → Ω}
    (hy : IsBreadthBlock K L y) (m : ℕ) (hm : m < q)
    (IH : ∀ h ∈ normLeOneIn (relAlgClosureAdjoin L (y '' {s | s.val < m})),
      EventuallyFine K L y (fun d => h ∈ blockPrefixHensHull F L y d m)) :
    ∀ h ∈ normLeOneIn (relAlgClosureAdjoin L (y '' {s | s.val < m + 1})),
      EventuallyFine K L y (fun d => h ∈ blockPrefixHensHull F L y d (m + 1)) := by
  obtain ⟨hc, hU, hS⟩ := hStdK
  have := hU
  have := hS.isAlgClosed
  have hk := norm_algebraMap_le_one_of_isCompletedAlgClosureSetup hS
  set M := relAlgClosureAdjoin L (y '' {s | s.val < m}) with hMdef
  set tm : Fin q := ⟨m, hm⟩ with htm
  set Y := y tm with hYdef
  have hset : y '' {s | s < tm} = y '' {s | s.val < m} := by
    congr 1
  have hMb : IsBaseField F M := isBaseField_relAlgClosureAdjoin hL hy.2.1 _
  have hLM : L ≤ M := le_relAlgClosureAdjoin _ _
  have hL0M : frameFieldAlgClosure F ≤ M := hL.2.1.trans hLM
  have hbr : breadth L Y = breadth M Y := by
    have := hy.2.2.2 tm
    rwa [hset] at this
  have htr : ∀ P : Polynomial Ω, P ≠ 0 → (∀ i, P.coeff i ∈ M) → P.eval Y ≠ 0 :=
    fun P hP hPc => eval_ne_zero_of_algebraicIndependent hy.2.2.1 tm hP (by rw [hset]; exact hPc)
  have hYM : Y ∉ M := by
    intro hY
    have hco : ∀ i, (X - C Y : Polynomial Ω).coeff i ∈ M := by
      intro i
      rw [coeff_sub]
      refine M.sub_mem ?_ ?_
      · rw [coeff_X]
        split_ifs
        · exact M.one_mem
        · exact M.zero_mem
      · rw [coeff_C]
        split_ifs
        · exact hY
        · exact M.zero_mem
    exact htr (X - C Y) (X_sub_C_ne_zero Y) hco (by simp)

  have stepA : ∀ α ∈ M, EventuallyFine K L y
      (fun d => F.valuePow (-addValReal (Y - α)) * (Y - α) ∈ blockPrefixHensHull F L y d (m + 1)) := by
    intro α hα
    have hne : Y - α ≠ 0 := sub_ne_zero.mpr (fun h => hYM (h ▸ hα))
    set τ := addValReal (Y - α) with hτ
    have hτΓ : τ ∈ divisibleValueGroup K := hD.1 _ hne
    have hlt : addVal (Y - α) < breadth M Y := hL3.1 M hMb Y hYM α hα
    rw [nu_of_ne hne, ← hbr] at hlt
    have hlt' := hlt
    unfold breadth at hlt'
    obtain ⟨a0, ha0⟩ := lt_iSup_iff.mp hlt'
    have ha0L : (a0 : Ω) ∈ L := a0.2
    have hYa0 : ‖Y - a0‖ < Real.exp (-τ) := (coe_lt_nu_iff' _ _).mp ha0
    have hYα : ‖Y - α‖ = Real.exp (-τ) := norm_eq_exp_addValReal hne
    have hαa0 : ‖α - (a0 : Ω)‖ = Real.exp (-τ) := by
      have e : α - (a0 : Ω) = (Y - a0) - (Y - α) := by ring
      rw [e, norm_sub_eq_right_of_norm_lt (by rw [hYα]; exact hYa0), hYα]
    have hxτ : ‖F.valuePow (-τ)‖ = Real.exp τ := by rw [norm_xpow hF (neg_mem hτΓ), neg_neg]
    set e := F.valuePow (-τ) * (α - a0) with he
    have heM : e ∈ normLeOneIn M := by
      refine ⟨M.mul_mem (hL0M (xpow_mem_frameFieldAlgClosure hF (neg_mem hτΓ))) (M.sub_mem hα (hLM ha0L)), ?_⟩
      rw [he, norm_mul, hxτ, hαa0, ← Real.exp_add]
      simp
    have E1 := IH e heM
    have E2 := eventuallyFine_lt_rho (K := K) (y := y) tm (τ := τ) hlt
    refine (E1.and E2).mono fun d hd hde => ?_
    obtain ⟨he', hρ⟩ := hde
    obtain ⟨haL, hρΓ, hρlt⟩ := hd tm
    have hYa : ‖Y - d.center tm‖ < Real.exp (-(d.radius tm)) := (coe_lt_nu_iff' _ _).mp hρlt
    have hxρ := hF.valuePow_ne_zero _ hρΓ
    have key : F.valuePow (-τ) * (Y - α) =
        F.valuePow (d.radius tm - τ) * d.normalizedCoord F y tm + F.valuePow (-τ) * (d.center tm - a0) - e := by
      rw [show d.radius tm - τ = d.radius tm + -τ by ring, hF.valuePow_add _ hρΓ _ (neg_mem hτΓ), he]
      unfold BlockData.normalizedCoord
      field_simp
      ring
    rw [key]
    refine Subalgebra.sub_mem _ (Subalgebra.add_mem _ (Subalgebra.mul_mem _ ?_
      (u_mem_blockPrefixHensHull tm (by simp [tm]))) ?_) (blockPrefixHensHull_mono (Nat.le_succ m) he')
    · apply normLeOneIn_subset_blockPrefixHensHull
      refine ⟨hL.2.1 (xpow_mem_frameFieldAlgClosure hF (sub_mem hρΓ hτΓ)), ?_⟩
      rw [norm_xpow hF (sub_mem hρΓ hτΓ)]
      exact Real.exp_le_one_iff.mpr (by linarith)
    · apply normLeOneIn_subset_blockPrefixHensHull
      refine ⟨L.mul_mem (hL.2.1 (xpow_mem_frameFieldAlgClosure hF (neg_mem hτΓ))) (L.sub_mem haL ha0L), ?_⟩
      rw [norm_mul, hxτ]
      have h3 : ‖d.center tm - (a0 : Ω)‖ < Real.exp (-τ) := by
        have e2 : d.center tm - (a0 : Ω) = (Y - a0) + -(Y - d.center tm) := by ring
        rw [e2]
        refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hYa0 ?_)
        rw [norm_neg]
        exact hYa.trans (Real.exp_lt_exp.mpr (by linarith))
      calc Real.exp τ * ‖d.center tm - (a0 : Ω)‖ ≤ Real.exp τ * Real.exp (-τ) :=
            mul_le_mul_of_nonneg_left h3.le (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; simp

  have stepMU_const : ∀ c ∈ M, c ≠ 0 → EventuallyFine K L y (fun d => IsMonomialTimesUnit F (blockPrefixHensHull F L y d (m + 1)) c) := by
    intro c hcM hc0
    exact (IH _ (xpow_neg_addValReal_mul_mem_normLeOneIn hF hD hL0M hcM hc0)).mono
      fun d _ h => ⟨hc0, blockPrefixHensHull_mono (Nat.le_succ m) h⟩
  have hprod : ∀ s : Multiset Ω, (∀ a ∈ s, a ∈ M) → EventuallyFine K L y
      (fun d => IsMonomialTimesUnit F (blockPrefixHensHull F L y d (m + 1)) (s.map (fun a => Y - a)).prod) := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; exact EventuallyFine.of_forall fun d _ => by simpa using IsMonomialTimesUnit.one hF _
    | cons a s ih =>
      intro hs
      have haM : a ∈ M := hs a (Multiset.mem_cons_self a s)
      have h1 := stepA a haM
      have h2 := ih (fun b hb => hs b (Multiset.mem_cons_of_mem hb))
      refine (h1.and h2).mono fun d _ hh => ?_
      rw [Multiset.map_cons, Multiset.prod_cons]
      exact IsMonomialTimesUnit.mul hF hD ⟨sub_ne_zero.mpr (fun h => hYM (h ▸ haM)), hh.1⟩ hh.2
  have stepB : ∀ P : Polynomial Ω, P ≠ 0 → (∀ i, P.coeff i ∈ M) →
      EventuallyFine K L y (fun d => IsMonomialTimesUnit F (blockPrefixHensHull F L y d (m + 1)) (P.eval Y)) := by
    intro P hP hPc
    have hsplit := (IsAlgClosed.splits P).eq_prod_roots
    have hroots : ∀ a ∈ P.roots, a ∈ M := fun a ha => by
      have := root_mem_relAlgClosure hP hPc ((mem_roots hP).mp ha)
      rwa [hMb.1] at this
    have hlc := stepMU_const _ (hPc _) (leadingCoeff_ne_zero.mpr hP)
    refine (hlc.and (hprod _ hroots)).mono fun d _ hh => ?_
    have hev : P.eval Y = P.leadingCoeff * (P.roots.map (fun a => Y - a)).prod := by
      conv_lhs => rw [hsplit]
      simp [eval_multiset_prod, Multiset.map_map]
    rw [hev]
    exact IsMonomialTimesUnit.mul hF hD hh.1 hh.2

  set F' := IntermediateField.adjoin k ((M : Set Ω) ∪ {Y}) with hF'def
  have stepC : ∀ z ∈ normLeOneIn F', EventuallyFine K L y (fun d => z ∈ blockPrefixHensHull F L y d (m + 1)) := by
    rintro z ⟨hzF, hz1⟩
    by_cases hz0 : z = 0
    · exact EventuallyFine.of_forall fun d _ => hz0 ▸ (blockPrefixHensHull F L y d (m + 1)).zero_mem
    obtain ⟨P, Q, hP, hQ, hzPQ⟩ := exists_eq_div_eval_of_mem_adjoin_insert hzF
    have hQ0 : Q.eval Y ≠ 0 := fun h => hz0 (by rw [hzPQ, h, div_zero])
    have hP0 : P.eval Y ≠ 0 := fun h => hz0 (by rw [hzPQ, h, zero_div])
    have hPn : P ≠ 0 := fun h => hP0 (by rw [h, eval_zero])
    have hQn : Q ≠ 0 := fun h => hQ0 (by rw [h, eval_zero])
    refine ((stepB P hPn hP).and (stepB Q hQn hQ)).mono fun d hd hh => ?_
    have hA := isDominatedHenselianSubring_blockPrefixHensHull hF hk hL hd (m + 1)
    have hMU := IsMonomialTimesUnit.mul hF hD hh.1 (IsMonomialTimesUnit.inv hF hD hA.1 hh.2)
    rw [← div_eq_mul_inv, ← hzPQ] at hMU
    exact IsMonomialTimesUnit.mem_of_norm_le_one hF hD hL.2.1 (normLeOneIn_subset_blockPrefixHensHull _) hMU hz1

  have hcl : relAlgClosure F' = relAlgClosureAdjoin L (y '' {s | s.val < m + 1}) := by
    apply le_antisymm
    · apply relAlgClosure_le_relAlgClosure_of_le_relAlgClosure
      rw [IntermediateField.adjoin_le_iff]
      rintro x (hx | hx)
      · have hMle : M ≤ relAlgClosureAdjoin L (y '' {s | s.val < m + 1}) := by
          apply relAlgClosure_mono
          apply IntermediateField.adjoin.mono
          exact Set.union_subset_union_right _
            (Set.image_mono fun s (hs : s.val < m) => show s.val < m + 1 by omega)
        exact hMle hx
      · rw [Set.mem_singleton_iff.mp hx]
        exact subset_relAlgClosureAdjoin _ _ ⟨tm, show tm.val < m + 1 by simp [tm], rfl⟩
    · apply relAlgClosure_mono
      rw [IntermediateField.adjoin_le_iff]
      rintro x (hx | ⟨s, hs, rfl⟩)
      · exact IntermediateField.subset_adjoin _ _ (Or.inl (hLM hx))
      · have hs' : s.val < m + 1 := hs
        rcases Nat.lt_succ_iff_lt_or_eq.mp hs' with hs2 | hs2
        · exact IntermediateField.subset_adjoin _ _ (Or.inl (subset_relAlgClosureAdjoin _ _ ⟨s, hs2, rfl⟩))
        · have : s = tm := Fin.ext hs2
          subst this
          exact IntermediateField.subset_adjoin _ _ (Or.inr rfl)
  have hL0F' : frameFieldAlgClosure F ≤ F' := fun x hx => IntermediateField.subset_adjoin _ _ (Or.inl (hL0M hx))
  have hkF' : residueCoordAlgClosure F ≤ F' := residueCoordAlgClosure_le_frameFieldAlgClosure.trans hL0F'
  have hE := hE4 ⟨hc, hU, hS⟩ F' (exists_nsmul_addValReal_eq_of_frameFieldAlgClosure_le hF hD hL0F') (exists_norm_eval_lt_one_of_residueCoordAlgClosure_le hL1 hkF')
  rw [hcl] at hE

  intro h hh
  have hh' : h ∈ henselizationIn k ((integerSubalgebra F' hk : Subalgebra k Ω) : Set Ω) := by
    have : h ∈ (henselizationIn k (normLeOneIn F') : Set Ω) := by rw [← hE]; exact hh
    exact this
  have hnormS : ∀ s ∈ integerSubalgebra F' hk, ‖s‖ ≤ 1 := fun s hs => (show s ∈ normLeOneIn F' from hs).2
  have hIC := isIntegrallyClosed_integerSubalgebra F' hk
  obtain ⟨P, Q, G, η, hcoef, hGm, hG0, hG1, hGη, hη, hQη, hPQ⟩ :=
    hE2b ⟨hc, hU, hS⟩ (integerSubalgebra F' hk) hnormS hIC h hh'
  have hmemOL : ∀ x, (∃ a ∈ integerSubalgebra F' hk, ∃ s ∈ integerSubalgebra F' hk, ‖s‖ = 1 ∧ x = a / s) →
      x ∈ normLeOneIn F' := by
    rintro x ⟨a, ha, s, hs, hs1, rfl⟩
    have ha' : a ∈ normLeOneIn F' := ha
    have hs' : s ∈ normLeOneIn F' := hs
    refine ⟨F'.div_mem ha'.1 hs'.1, ?_⟩
    rw [norm_div, hs1, div_one]
    exact ha'.2
  have hall : EventuallyFine K L y (fun d => ∀ i ∈ Finset.range (P.natDegree + Q.natDegree + G.natDegree + 1),
      P.coeff i ∈ blockPrefixHensHull F L y d (m + 1) ∧ Q.coeff i ∈ blockPrefixHensHull F L y d (m + 1) ∧
        G.coeff i ∈ blockPrefixHensHull F L y d (m + 1)) := by
    apply EventuallyFine.finset_forall
    intro i _
    exact (stepC _ (hmemOL _ (hcoef i).1)).and
      ((stepC _ (hmemOL _ (hcoef i).2.1)).and (stepC _ (hmemOL _ (hcoef i).2.2)))
  refine hall.mono fun d hd hcd => ?_
  have hA := isDominatedHenselianSubring_blockPrefixHensHull hF hk hL hd (m + 1)
  have hc' : ∀ i, P.coeff i ∈ blockPrefixHensHull F L y d (m + 1) ∧ Q.coeff i ∈ blockPrefixHensHull F L y d (m + 1) ∧
      G.coeff i ∈ blockPrefixHensHull F L y d (m + 1) := by
    intro i
    by_cases hi : i < P.natDegree + Q.natDegree + G.natDegree + 1
    · exact hcd i (Finset.mem_range.mpr hi)
    · push Not at hi
      rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega),
        coeff_eq_zero_of_natDegree_lt (by omega)]
      exact ⟨Subalgebra.zero_mem _, Subalgebra.zero_mem _, Subalgebra.zero_mem _⟩
  obtain ⟨η', hη'A, hη'r, hη'1⟩ := hA.2 G hGm (fun i => (hc' i).2.2) hG0 hG1
  have heq : η' = η :=
    eq_of_isRoot_of_norm_lt_one G (fun i => hA.1.1 _ (hc' i).2.2) hG1 hη'r hGη hη'1 hη
  have hηA : η ∈ blockPrefixHensHull F L y d (m + 1) := heq ▸ hη'A
  have hPη := polynomial_eval_mem_of_coeff_mem (fun i => (hc' i).1) hηA
  have hQη' := polynomial_eval_mem_of_coeff_mem (fun i => (hc' i).2.1) hηA
  have hQinv := hA.1.2 _ hQη' hQη
  rw [hPQ, div_eq_mul_inv]
  exact Subalgebra.mul_mem _ hPη hQinv

theorem finiteSetInBlockRingOfFine (K : IntermediateField k Ω) (F : MonomialFrame K) (h : IsStandardFramedSetup K F) (hE2b : HenselizationInNormalForm K)
    (hE4E6 : IntegersOfAlgClosureEqHenselizationIn K) (hD : ValueGroupAndRankBounds K F) (hL1 : MonomialExpansionFacts K F) (hL3 : BreadthNotAttainedAndApproximation K F) : FiniteSetInBlockRingOfFine K F := by
  obtain ⟨hStdK, hF⟩ := h
  have := hStdK.2.1
  intro L hL q y hy S hS
  have key : ∀ m ≤ q, ∀ h ∈ normLeOneIn (relAlgClosureAdjoin L (y '' {s | s.val < m})),
      EventuallyFine K L y (fun d => h ∈ blockPrefixHensHull F L y d m) := by
    intro m
    induction m with
    | zero =>
      intro _ h hh
      have h0 : relAlgClosureAdjoin L (y '' {s : Fin q | s.val < 0}) = L := by
        simp only [Nat.not_lt_zero, Set.ofPred_false, Set.image_empty, Set.union_empty, relAlgClosureAdjoin,
          IntermediateField.adjoin_self]
        exact hL.1
      rw [h0] at hh
      exact EventuallyFine.of_forall fun d _ => normLeOneIn_subset_blockPrefixHensHull 0 hh
    | succ m ih =>
      intro hm
      exact eventuallyFine_mem_blockPrefixHensHull_succ hF hStdK hD hL1 hL3 hE2b hE4E6 hL hy m (by omega) (ih (by omega))
  have hq := key q le_rfl
  have hset : y '' {s : Fin q | s.val < q} = Set.range y := by
    ext x
    simp [Fin.is_lt]
  have hsetu : ∀ d : BlockData Ω q, blockPrefixHensHull F L y d q = blockHenselization F L y d := fun d => by
    unfold blockPrefixHensHull blockHenselization
    congr 2
    ext x
    simp [Fin.is_lt]
  rw [hset] at hq
  obtain ⟨g0, hg0, rho0, H⟩ := EventuallyFine.finset_forall S (fun x hx => hq x (hS hx))
  exact ⟨g0, hg0, rho0, fun d hd hf x hx => by rw [← hsetu]; exact H d hd hf x hx⟩

end Foliation.Curves.Local.Derivations
