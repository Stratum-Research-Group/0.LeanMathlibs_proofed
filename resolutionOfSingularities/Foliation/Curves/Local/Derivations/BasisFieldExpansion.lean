import Foliation.Curves.Local.Derivations.DerivationKernelSubfield

open Polynomial

universe u

namespace Foliation.Curves.Local.Derivations

open Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω] {K : IntermediateField k Ω}
  {F : MonomialFrame K}

theorem derivation_finset_sum_apply {A : Type*} [CommRing A] [Algebra k A] {N : Type*} [AddCommGroup N]
    [Module A N] [Module k N] {ι : Type*} (s : Finset ι) (f : ι → Derivation k A N) (a : A) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Derivation.add_apply, ih]

theorem L_le_L_top (T : BlockTower Ω) (F : MonomialFrame K) : ∀ j, T.stageField F j ≤ T.stageField F T.numBlocks
  | 0 => T.L_mono F (Nat.zero_le _)
  | j + 1 => by
    by_cases h : j < T.numBlocks
    · exact T.L_mono F h
    · rw [T.L_succ_of_not_lt F h]; exact L_le_L_top T F j

variable {T : BlockTower Ω}

theorem yy_eq_a_add_xpow_rho_mul_u (hF : F.IsMonomialFrame) {c : TowerChart F T} (hc : c.IsTowerChart) (p : T.Index) :
    T.elemAt p = c.center p + F.valuePow (c.radius p) * c.normalizedCoord p := by
  have hne : F.valuePow (c.radius p) ≠ 0 := hF.valuePow_ne_zero _ (hc.isBlockData p.1 p.2).2.1
  unfold TowerChart.normalizedCoord
  field_simp
  ring

theorem xp_mem_L_top (hF : F.IsMonomialFrame) {c : TowerChart F T} (hc : c.IsTowerChart) (i : Fin F.valueRank) :
    c.monomial i ∈ T.stageField F T.numBlocks :=
  L_le_L_top T F 0 (xpow_mem_frameFieldAlgClosure hF (hc.isBaseChart.exponent_mem i))

theorem t_mem_L_top (j : Fin F.residueTrdeg) : F.residueCoord j ∈ T.stageField F T.numBlocks :=
  L_le_L_top T F 0 (le_relAlgClosure _ (t_mem_frameField j))

theorem u_mem_L_top (h : IsStandardFramedSetup K F) (hT : T.IsBlockTower F) {c : TowerChart F T} (hc : c.IsTowerChart) (p : T.Index) :
    c.normalizedCoord p ∈ T.stageField F T.numBlocks :=
  ((towerFieldsBasicFacts K F h).2.2.2.2 T hT c hc p).2.2

theorem a_mem_L_own_block (h : IsStandardFramedSetup K F) (hT : T.IsBlockTower F) {c : TowerChart F T} (hc : c.IsTowerChart) (p : T.Index) :
    c.center p ∈ T.stageField F p.1 :=
  ((towerFieldsBasicFacts K F h).2.2.2.2 T hT c hc p).1

theorem u_mem_L_succ (h : IsStandardFramedSetup K F) (hT : T.IsBlockTower F) {c : TowerChart F T} (hc : c.IsTowerChart) (p : T.Index) :
    c.normalizedCoord p ∈ T.stageField F (p.1.val + 1) :=
  ((towerFieldsBasicFacts K F h).2.2.2.2 T hT c hc p).2.1

theorem coord_mem_L_top (h : IsStandardFramedSetup K F) (hT : T.IsBlockTower F) {c : TowerChart F T} (hc : c.IsTowerChart)
    (e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) : c.coord e ∈ T.stageField F T.numBlocks := by
  rcases e with i | j | p
  · exact xp_mem_L_top h.2 hc i
  · exact t_mem_L_top j
  · exact u_mem_L_top h hT hc p

theorem L_le_derivationKernelField_of_charZero [CharZero k] (hF : F.IsMonomialFrame) {c : TowerChart F T} (hc : c.IsTowerChart)
    {M : Type*} [AddCommGroup M] [Module (T.stageField F T.numBlocks) M] [Module k M]
    [NoZeroSMulDivisors (T.stageField F T.numBlocks) M] (D : Derivation k (T.stageField F T.numBlocks) M) (j0 : ℕ)
    (hxp : ∀ i, c.monomial i ∈ derivationKernelField D) (ht : ∀ j, F.residueCoord j ∈ derivationKernelField D)
    (hu : ∀ p : T.Index, p.1.val < j0 → c.normalizedCoord p ∈ derivationKernelField D) : ∀ j, j ≤ j0 → T.stageField F j ≤ derivationKernelField D := by
  intro j
  induction j with
  | zero =>
    intro _
    show relAlgClosure (frameField F) ≤ derivationKernelField D
    refine relAlgClosure_le_derivationKernelField D ?_ (L_le_L_top T F 0)
    refine adjoin_le_derivationKernelField D ?_
    rintro a (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · rw [← hF.valuePow_valueCoord i]; exact xpow_mem_of_forall_xp_mem hF hc.isBaseChart hxp (hc.isBaseChart.addValReal_valueCoord_mem_lattice i)
    · exact ht j
  | succ j ih =>
    intro hj
    by_cases h : j < T.numBlocks
    · have hLj := ih (by omega)
      have hle := L_le_L_top T F (j + 1)
      rw [T.L_succ_of_lt F h] at hle ⊢
      refine relAlgClosure_le_derivationKernelField D ?_ hle
      refine adjoin_le_derivationKernelField D ?_
      rintro a (ha | ⟨t, rfl⟩)
      · exact hLj ha
      · let p : T.Index := ⟨⟨j, h⟩, t⟩
        have hy := yy_eq_a_add_xpow_rho_mul_u hF hc p
        change T.elemAt p ∈ derivationKernelField D
        rw [hy]
        refine add_mem (hLj (hc.isBlockData ⟨j, h⟩ t).1)
          (mul_mem (xpow_mem_of_forall_xp_mem hF hc.isBaseChart hxp (hc.radius_mem_lattice p)) (hu p (by simp [p]; omega)))
    · rw [T.L_succ_of_not_lt F h]; exact ih (by omega)

noncomputable def coordInTopField (c : TowerChart F T) (e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) : T.stageField F T.numBlocks := by
  classical exact if h : c.coord e ∈ T.stageField F T.numBlocks then ⟨_, h⟩ else 0

theorem coe_coordInTopField {c : TowerChart F T} {e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index} (hm : c.coord e ∈ T.stageField F T.numBlocks) :
    ((coordInTopField c e : T.stageField F T.numBlocks) : Ω) = c.coord e := by
  unfold coordInTopField; rw [dif_pos hm]

theorem coordInTopField_inl_ne_zero (h : IsStandardFramedSetup K F) {c : TowerChart F T} (hc : c.IsTowerChart) (i : Fin F.valueRank) :
    coordInTopField c (.inl i) ≠ 0 := by
  intro h0
  have := coe_coordInTopField (c := c) (e := Sum.inl i) (xp_mem_L_top h.2 hc i)
  rw [h0] at this
  exact base_xp_ne_zero h.2 hc.isBaseChart i (by simpa [TowerChart.coord] using this.symm)

theorem isBasisDerivation_basisDerivation (h10 : ChartDerivationLatticeBasis K F) (hT : T.IsBlockTower F) {c : TowerChart F T} (hc : c.IsTowerChart)
    (e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) : c.IsBasisDerivation e (c.basisDerivation e) := by
  have hex := ((h10 T hT c hc).1 e).exists
  unfold TowerChart.basisDerivation
  rw [dif_pos hex]
  exact hex.choose_spec

theorem basisDerivation_coordInTopField (h : IsStandardFramedSetup K F) (h10 : ChartDerivationLatticeBasis K F) (hT : T.IsBlockTower F) {c : TowerChart F T}
    (hc : c.IsTowerChart) (e e' : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) :
    c.basisDerivation e (coordInTopField c e') = if e = e' then (if e.isLeft then coordInTopField c e else 1) else 0 := by
  apply Subtype.ext
  rw [isBasisDerivation_basisDerivation h10 hT hc e e' (coordInTopField c e') (coe_coordInTopField (coord_mem_L_top h hT hc e'))]
  split_ifs <;> simp [coe_coordInTopField (coord_mem_L_top h hT hc e)]

noncomputable def basisFieldCoeff (c : TowerChart F T) (D : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks))
    (e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) : T.stageField F T.numBlocks :=
  if e.isLeft then D (coordInTopField c e) / coordInTopField c e else D (coordInTopField c e)

theorem eq_sum_basisFieldCoeff_smul_basisDerivation (h : IsStandardFramedSetup K F) (h10 : ChartDerivationLatticeBasis K F) (hT : T.IsBlockTower F) {c : TowerChart F T}
    (hc : c.IsTowerChart) (D : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks)) :
    D = ∑ e, basisFieldCoeff c D e • c.basisDerivation e := by
  have hD : D ∈ Submodule.span (T.stageField F T.numBlocks) (Set.range c.basisDerivation) := by
    rw [(h10 T hT c hc).2.2.2.2.2.1]; trivial
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hD
  have key : ∀ e', D (coordInTopField c e') = g e' * (if e'.isLeft then coordInTopField c e' else 1) := by
    intro e'
    rw [← hg, derivation_finset_sum_apply]
    simp only [Derivation.smul_apply, basisDerivation_coordInTopField h h10 hT hc, smul_eq_mul, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq']
    simp
  have hgc : g = basisFieldCoeff c D := by
    funext e
    unfold basisFieldCoeff
    rw [key e]
    rcases e with i | j | p
    · simp [coordInTopField_inl_ne_zero h hc i]
    · simp
    · simp
  rw [← hgc, hg]

end Foliation.Curves.Local.Derivations
