import Foliation.Curves.Local.Derivations.ChartChangeMatrixSpan

open Polynomial

universe u

namespace Foliation.Curves.Local.Derivations

open Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω] {K : IntermediateField k Ω}
  {F : MonomialFrame K} {T : BlockTower Ω}

theorem exists_nat_mul_mem_Lat_of_mem_divisibleValueGroup (hF : F.IsMonomialFrame) (b : BaseChart F) (hb : b.IsBaseChart) {γ : ℝ}
    (hγ : γ ∈ divisibleValueGroup K) : ∃ N : ℕ, 0 < N ∧ (N : ℝ) * γ ∈ b.lattice := by
  have hs := hF.valueCoord_span γ hγ
  clear hγ
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact ⟨1, one_pos, by simpa using hb.addValReal_valueCoord_mem_lattice i⟩
  | zero => exact ⟨1, one_pos, by simpa using b.lattice.zero_mem⟩
  | add x y _ _ hx hy =>
    obtain ⟨N1, h1, hx⟩ := hx
    obtain ⟨N2, h2, hy⟩ := hy
    refine ⟨N1 * N2, Nat.mul_pos h1 h2, ?_⟩
    have : ((N1 * N2 : ℕ) : ℝ) * (x + y) = (N2 : ℤ) • ((N1 : ℝ) * x) + (N1 : ℤ) • ((N2 : ℝ) * y) := by
      simp only [zsmul_eq_mul]; push_cast; ring
    rw [this]
    exact add_mem (zsmul_mem hx _) (zsmul_mem hy _)
  | smul q x _ hx =>
    obtain ⟨N, hN, hx⟩ := hx
    refine ⟨N * q.den, Nat.mul_pos hN q.den_pos, ?_⟩
    have hq := congrArg (fun q : ℚ => (q : ℝ)) (Rat.den_mul_eq_num q)
    push_cast at hq
    have : ((N * q.den : ℕ) : ℝ) * (q • x) = q.num • ((N : ℝ) * x) := by
      rw [Rat.smul_def, zsmul_eq_mul]
      calc ((N * q.den : ℕ) : ℝ) * ((q : ℝ) * x) = (N : ℝ) * x * ((q.den : ℝ) * (q : ℝ)) := by
            push_cast; ring
        _ = (q.num : ℝ) * ((N : ℝ) * x) := by rw [hq]; ring
    rw [this]
    exact zsmul_mem hx _

theorem coord_mem_derivationKernelField {c : TowerChart F T} {D : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks)}
    {e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index} (hm : c.coord e ∈ T.stageField F T.numBlocks) (h0 : D (coordInTopField c e) = 0) :
    c.coord e ∈ derivationKernelField D := by
  have := mem_derivationKernelField_of_apply_eq_zero (D := D) h0
  rwa [coe_coordInTopField hm] at this

theorem coordInTopField_t_eq (c0 c : TowerChart F T) (j : Fin F.residueTrdeg) : coordInTopField c0 (.inr (.inl j)) = coordInTopField c (.inr (.inl j)) := by
  apply Subtype.ext
  rw [coe_coordInTopField (c := c0) (e := .inr (.inl j)) (t_mem_L_top j), coe_coordInTopField (c := c) (e := .inr (.inl j)) (t_mem_L_top j)]
  rfl

theorem intermediateField_coe_zpow (L : IntermediateField k Ω) (x : L) (n : ℤ) : ((x ^ n : L) : Ω) = (x : Ω) ^ n :=
  map_zpow₀ L.val x n

theorem intermediateField_coe_finset_prod (L : IntermediateField k Ω) {ι : Type*} (s : Finset ι) (f : ι → L) :
    ((∏ i ∈ s, f i : L) : Ω) = ∏ i ∈ s, (f i : Ω) :=
  _root_.map_prod L.val f s

noncomputable def chartChangeMatrixEntry (c0 c : TowerChart F T) (e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) (p' : T.Index) :
    T.stageField F T.numBlocks :=
  c.basisDerivation e (coordInTopField c0 (.inr (.inr p')))

section Mat
variable (h : IsStandardFramedSetup K F) (h10 : ChartDerivationLatticeBasis K F) (hT : T.IsBlockTower F) {c0 c : TowerChart F T}
  (hc0 : c0.IsTowerChart) (hc : c.IsTowerChart)
include h h10 hT

theorem xp_mem_derivationKernelField_basisDerivation (hc : c.IsTowerChart) {e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index} (he : e.isLeft = false)
    (i : Fin F.valueRank) : c.monomial i ∈ derivationKernelField (c.basisDerivation e) := by
  refine coord_mem_derivationKernelField (c := c) (e := .inl i) (xp_mem_L_top h.2 hc i) ?_
  rw [basisDerivation_coordInTopField h h10 hT hc, if_neg]
  rintro rfl; simp at he

theorem t_mem_derivationKernelField_basisDerivation (hc : c.IsTowerChart) {e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index}
    (he : ∀ j', e ≠ .inr (.inl j')) (j : Fin F.residueTrdeg) : F.residueCoord j ∈ derivationKernelField (c.basisDerivation e) := by
  refine coord_mem_derivationKernelField (c := c) (e := .inr (.inl j)) (t_mem_L_top j) ?_
  rw [basisDerivation_coordInTopField h h10 hT hc, if_neg (he j)]

theorem L_le_derivationKernelField_basisDerivation_u (hc : c.IsTowerChart) (p : T.Index) : T.stageField F p.1 ≤ derivationKernelField (c.basisDerivation (.inr (.inr p))) := by
  have := h.1.1
  refine L_le_derivationKernelField_of_charZero h.2 hc _ p.1.val (fun i => xp_mem_derivationKernelField_basisDerivation h h10 hT hc rfl i)
    (fun j => t_mem_derivationKernelField_basisDerivation h h10 hT hc (fun j' => by simp) j) (fun p' hp' => ?_) p.1.val le_rfl
  refine coord_mem_derivationKernelField (c := c) (e := .inr (.inr p')) (u_mem_L_top h hT hc p') ?_
  rw [basisDerivation_coordInTopField h h10 hT hc, if_neg]
  intro heq
  simp only [Sum.inr.injEq] at heq
  subst heq
  omega

omit h10 hT in
theorem xp_mem_derivationKernelField_of_Lat_le (hc : c.IsTowerChart) (hlat : c0.lattice ≤ c.lattice)
    {D : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks)} (hxp : ∀ i, c.monomial i ∈ derivationKernelField D) (i : Fin F.valueRank) :
    c0.monomial i ∈ derivationKernelField D :=
  xpow_mem_of_forall_xp_mem h.2 hc.isBaseChart hxp (hlat (AddSubgroup.subset_closure ⟨i, rfl⟩))

omit h h10 hT in
theorem basisFieldCoeff_inl (c0 : TowerChart F T) (D : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks)) (i : Fin F.valueRank) :
    basisFieldCoeff c0 D (.inl i) = D (coordInTopField c0 (.inl i)) / coordInTopField c0 (.inl i) := by
  simp [basisFieldCoeff]

omit h h10 hT in
theorem basisFieldCoeff_inr (c0 : TowerChart F T) (D : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks))
    (e : Fin F.residueTrdeg ⊕ T.Index) : basisFieldCoeff c0 D (.inr e) = D (coordInTopField c0 (.inr e)) := by
  simp [basisFieldCoeff]

theorem eq_sum_basisDerivation_by_coordinate_type (hc0 : c0.IsTowerChart) (D : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks)) :
    D = ∑ i, (D (coordInTopField c0 (.inl i)) / coordInTopField c0 (.inl i)) • c0.basisDerivation (.inl i) +
      (∑ j, D (coordInTopField c0 (.inr (.inl j))) • c0.basisDerivation (.inr (.inl j)) +
        ∑ p, D (coordInTopField c0 (.inr (.inr p))) • c0.basisDerivation (.inr (.inr p))) := by
  conv_lhs => rw [eq_sum_basisFieldCoeff_smul_basisDerivation h h10 hT hc0 D]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  try simp only [basisFieldCoeff_inl, basisFieldCoeff_inr]

theorem basisDerivation_u_eq_sum_chartChangeMatrixEntry (hc0 : c0.IsTowerChart) (hc : c.IsTowerChart) (hlat : c0.lattice ≤ c.lattice) (p : T.Index) :
    c.basisDerivation (.inr (.inr p)) =
      ∑ p', chartChangeMatrixEntry c0 c (.inr (.inr p)) p' • c0.basisDerivation (.inr (.inr p')) := by
  set D := c.basisDerivation (.inr (.inr p))
  conv_lhs => rw [eq_sum_basisDerivation_by_coordinate_type h h10 hT hc0 D]
  have h1 : ∀ i, D (coordInTopField c0 (.inl i)) = 0 := fun i =>
    apply_eq_zero_of_mem_derivationKernelField (by
      rw [coe_coordInTopField (c := c0) (e := .inl i) (xp_mem_L_top h.2 hc0 i)]
      exact xp_mem_derivationKernelField_of_Lat_le h hc hlat (fun i' => xp_mem_derivationKernelField_basisDerivation h h10 hT hc rfl i') i)
  have h2 : ∀ j, D (coordInTopField c0 (.inr (.inl j))) = 0 := fun j => by
    rw [coordInTopField_t_eq c0 c j, basisDerivation_coordInTopField h h10 hT hc, if_neg (by simp)]
  simp only [h1, h2, zero_div, zero_smul, Finset.sum_const_zero, zero_add]
  rfl

theorem chartChangeMatrixEntry_u_of_lt (hc0 : c0.IsTowerChart) (hc : c.IsTowerChart) {p p' : T.Index}
    (hlt : p'.1.val < p.1.val) : chartChangeMatrixEntry c0 c (.inr (.inr p)) p' = 0 := by
  refine apply_eq_zero_of_mem_derivationKernelField ?_
  rw [coe_coordInTopField (c := c0) (e := .inr (.inr p')) (u_mem_L_top h hT hc0 p')]
  exact L_le_derivationKernelField_basisDerivation_u h h10 hT hc p (T.L_mono F hlt (u_mem_L_succ h hT hc0 p'))

theorem chartChangeMatrixEntry_u_of_same_block_of_ne (hc0 : c0.IsTowerChart) (hc : c.IsTowerChart) (hlat : c0.lattice ≤ c.lattice) {p p' : T.Index}
    (heq : p'.1 = p.1) (hne : p' ≠ p) : chartChangeMatrixEntry c0 c (.inr (.inr p)) p' = 0 := by
  set D := c.basisDerivation (.inr (.inr p))
  have hxp : ∀ i, c.monomial i ∈ derivationKernelField D := fun i => xp_mem_derivationKernelField_basisDerivation h h10 hT hc rfl i
  have hL := L_le_derivationKernelField_basisDerivation_u h h10 hT hc p
  have ha : c.center p' ∈ derivationKernelField D := by
    have := a_mem_L_own_block h hT hc p'; rw [heq] at this; exact hL this
  have ha0 : c0.center p' ∈ derivationKernelField D := by
    have := a_mem_L_own_block h hT hc0 p'; rw [heq] at this; exact hL this
  have hX := xpow_mem_of_forall_xp_mem h.2 hc.isBaseChart hxp (hc.radius_mem_lattice p')
  have hX0 := xpow_mem_of_forall_xp_mem h.2 hc.isBaseChart hxp (hlat (hc0.radius_mem_lattice p'))
  have hu : c.normalizedCoord p' ∈ derivationKernelField D := by
    refine coord_mem_derivationKernelField (c := c) (e := .inr (.inr p')) (u_mem_L_top h hT hc p') ?_
    rw [basisDerivation_coordInTopField h h10 hT hc, if_neg]
    intro he; simp only [Sum.inr.injEq] at he; exact hne he.symm
  refine apply_eq_zero_of_mem_derivationKernelField ?_
  rw [coe_coordInTopField (c := c0) (e := .inr (.inr p')) (u_mem_L_top h hT hc0 p')]
  show (T.elemAt p' - c0.center p') / F.valuePow (c0.radius p') ∈ derivationKernelField D
  rw [yy_eq_a_add_xpow_rho_mul_u h.2 hc p']
  exact div_mem (sub_mem (add_mem ha (mul_mem hX hu)) ha0) hX0

theorem chartChangeMatrixEntry_u_self (hc0 : c0.IsTowerChart) (hc : c.IsTowerChart) (hlat : c0.lattice ≤ c.lattice) (p : T.Index) :
    ((chartChangeMatrixEntry c0 c (.inr (.inr p)) p : T.stageField F T.numBlocks) : Ω) = F.valuePow (c.radius p - c0.radius p) := by
  set D := c.basisDerivation (.inr (.inr p))
  have hxp : ∀ i, c.monomial i ∈ derivationKernelField D := fun i => xp_mem_derivationKernelField_basisDerivation h h10 hT hc rfl i
  have hL := L_le_derivationKernelField_basisDerivation_u h h10 hT hc p
  have hX := xpow_mem_of_forall_xp_mem h.2 hc.isBaseChart hxp (hc.radius_mem_lattice p)
  have hX0 := xpow_mem_of_forall_xp_mem h.2 hc.isBaseChart hxp (hlat (hc0.radius_mem_lattice p))
  have hw : (c.center p - c0.center p) / F.valuePow (c0.radius p) ∈ derivationKernelField D :=
    div_mem (sub_mem (hL (a_mem_L_own_block h hT hc p)) (hL (a_mem_L_own_block h hT hc0 p))) hX0
  have hz : F.valuePow (c.radius p) / F.valuePow (c0.radius p) ∈ derivationKernelField D := div_mem hX hX0
  have hρ : c.radius p ∈ divisibleValueGroup K := (hc.isBlockData p.1 p.2).2.1
  have hρ0 : c0.radius p ∈ divisibleValueGroup K := (hc0.isBlockData p.1 p.2).2.1
  have hne0 : F.valuePow (c0.radius p) ≠ 0 := h.2.valuePow_ne_zero _ hρ0
  have heq : coordInTopField c0 (.inr (.inr p)) = (⟨_, derivationKernelField_le D hw⟩ : T.stageField F T.numBlocks) +
      (⟨_, derivationKernelField_le D hz⟩ : T.stageField F T.numBlocks) * coordInTopField c (.inr (.inr p)) := by
    apply Subtype.ext
    push_cast
    rw [coe_coordInTopField (c := c0) (e := .inr (.inr p)) (u_mem_L_top h hT hc0 p),
      coe_coordInTopField (c := c) (e := .inr (.inr p)) (u_mem_L_top h hT hc p)]
    show (T.elemAt p - c0.center p) / F.valuePow (c0.radius p) = _ + _ * c.normalizedCoord p
    rw [yy_eq_a_add_xpow_rho_mul_u h.2 hc p]
    field_simp
    ring
  unfold chartChangeMatrixEntry
  rw [heq, _root_.map_add, apply_eq_zero_of_mem_derivationKernelField (show ((⟨_, derivationKernelField_le D hw⟩ : T.stageField F T.numBlocks) : Ω) ∈ derivationKernelField D from hw),
    Derivation.leibniz, apply_eq_zero_of_mem_derivationKernelField (show ((⟨_, derivationKernelField_le D hz⟩ : T.stageField F T.numBlocks) : Ω) ∈ derivationKernelField D from hz),
    basisDerivation_coordInTopField h h10 hT hc, if_pos rfl]
  simp only [Sum.isLeft_inr, Bool.false_eq_true, if_false, smul_zero, add_zero, zero_add,
    smul_eq_mul, mul_one, mul_zero]
  rw [xpow_sub h.2 hρ hρ0]

theorem basisDerivation_t_eq_add_sum_chartChangeMatrixEntry (hc0 : c0.IsTowerChart) (hc : c.IsTowerChart) (hlat : c0.lattice ≤ c.lattice) (j : Fin F.residueTrdeg) :
    c.basisDerivation (.inr (.inl j)) = c0.basisDerivation (.inr (.inl j)) +
      ∑ p', chartChangeMatrixEntry c0 c (.inr (.inl j)) p' • c0.basisDerivation (.inr (.inr p')) := by
  classical
  set D := c.basisDerivation (.inr (.inl j))
  conv_lhs => rw [eq_sum_basisDerivation_by_coordinate_type h h10 hT hc0 D]
  have h1 : ∀ i, D (coordInTopField c0 (.inl i)) = 0 := fun i =>
    apply_eq_zero_of_mem_derivationKernelField (by
      rw [coe_coordInTopField (c := c0) (e := .inl i) (xp_mem_L_top h.2 hc0 i)]
      exact xp_mem_derivationKernelField_of_Lat_le h hc hlat (fun i' => xp_mem_derivationKernelField_basisDerivation h h10 hT hc rfl i') i)
  have h2 : ∀ j', D (coordInTopField c0 (.inr (.inl j'))) = if j = j' then 1 else 0 := fun j' => by
    rw [coordInTopField_t_eq c0 c j', basisDerivation_coordInTopField h h10 hT hc]
    by_cases hj : j = j'
    · subst hj; simp
    · rw [if_neg (by simpa using hj), if_neg hj]
  simp only [h1, h2, zero_div, zero_smul, Finset.sum_const_zero, zero_add, ite_smul, one_smul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rfl

noncomputable def monomialExponentChangeCoeff (c0 c : TowerChart F T) (l k : Fin F.valueRank) : T.stageField F T.numBlocks :=
  basisFieldCoeff c (c0.basisDerivation (.inl l)) (.inl k)

theorem basisDerivation_xp_eq_sum_monomialExponentChangeCoeff (hc0 : c0.IsTowerChart) (hc : c.IsTowerChart) (hlat : c0.lattice ≤ c.lattice) (l : Fin F.valueRank) :
    c0.basisDerivation (.inl l) = ∑ k, monomialExponentChangeCoeff c0 c l k • c.basisDerivation (.inl k) -
      ∑ p', (∑ k, monomialExponentChangeCoeff c0 c l k * chartChangeMatrixEntry c0 c (.inl k) p') • c0.basisDerivation (.inr (.inr p')) := by
  classical
  set D := ∑ k, monomialExponentChangeCoeff c0 c l k • c.basisDerivation (.inl k) - c0.basisDerivation (.inl l) with hD
  have happ : ∀ s, D s = ∑ k, monomialExponentChangeCoeff c0 c l k * c.basisDerivation (.inl k) s - c0.basisDerivation (.inl l) s := by
    intro s
    rw [hD, Derivation.sub_apply, derivation_finset_sum_apply]
    simp only [Derivation.smul_apply, smul_eq_mul]
  have hxpD : ∀ k', c.monomial k' ∈ derivationKernelField D := by
    intro k'
    refine coord_mem_derivationKernelField (c := c) (e := .inl k') (xp_mem_L_top h.2 hc k') ?_
    rw [happ]
    simp only [basisDerivation_coordInTopField h h10 hT hc, Sum.inl.injEq, Sum.isLeft_inl, if_true, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ]
    unfold monomialExponentChangeCoeff
    rw [basisFieldCoeff_inl, div_mul_cancel₀ _ (coordInTopField_inl_ne_zero h hc k'), sub_self]
  have h1 : ∀ i, D (coordInTopField c0 (.inl i)) = 0 := fun i =>
    apply_eq_zero_of_mem_derivationKernelField (by
      rw [coe_coordInTopField (c := c0) (e := .inl i) (xp_mem_L_top h.2 hc0 i)]
      exact xp_mem_derivationKernelField_of_Lat_le h hc hlat hxpD i)
  have h2 : ∀ j, D (coordInTopField c0 (.inr (.inl j))) = 0 := by
    intro j
    rw [happ]
    have e1 : ∀ k, c.basisDerivation (.inl k) (coordInTopField c0 (.inr (.inl j))) = 0 := fun k => by
      rw [coordInTopField_t_eq c0 c j, basisDerivation_coordInTopField h h10 hT hc, if_neg (by simp)]
    have e2 : c0.basisDerivation (.inl l) (coordInTopField c0 (.inr (.inl j))) = 0 := by
      rw [basisDerivation_coordInTopField h h10 hT hc0, if_neg (by simp)]
    simp [e1, e2]
  have h3 : ∀ p', D (coordInTopField c0 (.inr (.inr p'))) = ∑ k, monomialExponentChangeCoeff c0 c l k * chartChangeMatrixEntry c0 c (.inl k) p' := by
    intro p'
    rw [happ]
    have e2 : c0.basisDerivation (.inl l) (coordInTopField c0 (.inr (.inr p'))) = 0 := by
      rw [basisDerivation_coordInTopField h h10 hT hc0, if_neg (by simp)]
    rw [e2, sub_zero]
    rfl
  have hexp := eq_sum_basisDerivation_by_coordinate_type h h10 hT hc0 D
  simp only [h1, h2, h3, zero_div, zero_smul, Finset.sum_const_zero, zero_add] at hexp
  rw [← hexp, hD]
  abel

theorem memChartRing_monomialExponentChangeCoeff (hc0 : c0.IsTowerChart) (hc : c.IsTowerChart) (l m : Fin F.valueRank) : MemChartRing c (monomialExponentChangeCoeff c0 c l m) := by
  classical
  have := h.1.1
  obtain ⟨N, hN, hNγ⟩ := exists_nat_mul_mem_Lat_of_mem_divisibleValueGroup h.2 c0.toBaseChart hc0.isBaseChart (hc.isBaseChart.exponent_mem m)
  obtain ⟨z, hz⟩ := exists_eq_sum_zsmul_gam_of_mem_Lat c0.toBaseChart hNγ
  set D0 := c0.basisDerivation (.inl l)
  set xk := coordInTopField c (.inl m) with hxkdef
  have hxk : xk ≠ 0 := coordInTopField_inl_ne_zero h hc m
  have heq : xk ^ (N : ℤ) = ∏ i, (coordInTopField c0 (.inl i)) ^ (z i) := by
    apply Subtype.ext
    rw [intermediateField_coe_zpow, intermediateField_coe_finset_prod, hxkdef, coe_coordInTopField (c := c) (e := .inl m) (xp_mem_L_top h.2 hc m)]
    simp only [intermediateField_coe_zpow]
    simp only [fun i => coe_coordInTopField (c := c0) (e := .inl i) (xp_mem_L_top h.2 hc0 i)]
    show F.valuePow (c.exponent m) ^ (N : ℤ) = ∏ i, F.valuePow (c0.exponent i) ^ (z i)
    rw [← xpow_zsmul h.2 (hc.isBaseChart.exponent_mem m), zsmul_eq_mul, Int.cast_natCast, hz, xpow_sum_zsmul_gam h.2 hc0.isBaseChart z]
    rfl
  have hL1 : ∀ i, HasLogDeriv D0 (coordInTopField c0 (.inl i)) (if l = i then 1 else 0) := by
    intro i
    unfold HasLogDeriv
    rw [basisDerivation_coordInTopField h h10 hT hc0]
    by_cases hli : l = i
    · subst hli; simp
    · rw [if_neg (by simpa using hli), if_neg hli, smul_zero]
  have hL2 := hasLogDeriv_prod (D := D0) Finset.univ _ _ fun i _ =>
    hasLogDeriv_zpow (coordInTopField_inl_ne_zero h hc0 i) (hL1 i) (z i)
  simp only [smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true] at hL2
  have hL3 : HasLogDeriv D0 xk (monomialExponentChangeCoeff c0 c l m) := by
    unfold HasLogDeriv monomialExponentChangeCoeff
    rw [basisFieldCoeff_inl, smul_eq_mul, mul_div_cancel₀ _ hxk]
  have hL4 := hasLogDeriv_zpow hxk hL3 (N : ℤ)
  rw [← heq] at hL2
  unfold HasLogDeriv at hL2 hL4
  rw [hL2] at hL4
  have hxkN : xk ^ (N : ℤ) ≠ 0 := zpow_ne_zero _ hxk
  have h5 := smul_right_injective (T.stageField F T.numBlocks) hxkN hL4
  simp only [zsmul_eq_mul, Int.cast_natCast] at h5
  have hNne : (N : T.stageField F T.numBlocks) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have h6 : monomialExponentChangeCoeff c0 c l m = algebraMap k (T.stageField F T.numBlocks) ((z l : k) / (N : k)) := by
    rw [map_div₀, _root_.map_intCast, _root_.map_natCast, eq_div_iff hNne, mul_comm, ← h5]
    simp
  rw [h6]
  exact memChartRing_algebraMap _

end Mat

end Foliation.Curves.Local.Derivations
