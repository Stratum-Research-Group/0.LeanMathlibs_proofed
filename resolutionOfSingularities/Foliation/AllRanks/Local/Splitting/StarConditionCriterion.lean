import Foliation.AllRanks.Local.Splitting.TauSeminormAndSymmetry
import Foliation.Algebra.CyclicVector
import Foliation.Curves.Local.Derivations.BoundedDerivationBasic
import Foliation.AllRanks.Local.SplittingOperator.StrictValuationGrowth

universe u

namespace Foliation.AllRanks.Local.Splitting

open Curves.Local.Derivations Curves.Local.ThickTowers SplittingOperator Statement Matrix

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem algebroid_anchor_mem_boundedDerivations (A : AlgebroidData k Ω) (hA : A.IsLieRinehart) (X : Fin A.ρ → Ω) : A.anchor X ∈ Curves.Local.Derivations.boundedDerivations k Ω :=
  Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hA.basisAnchor_mem j)

theorem phi_ne_bot_of_boundedDerivations {D : Derivation k Ω Ω} (hD : D ∈ Curves.Local.Derivations.boundedDerivations k Ω) : derivationOrder D ≠ ⊥ :=
  ((mem_boundedDerivations_iff D).1 hD).ne'

theorem entrywiseDeriv_mul_rect {m n p : Type} [Fintype n] (D : Derivation k Ω Ω) (X : Matrix m n Ω) (Y : Matrix n p Ω) :
    entrywiseDeriv D (X * Y) = entrywiseDeriv D X * Y + X * entrywiseDeriv D Y := by
  ext i j
  simp only [entrywiseDeriv, Matrix.mul_apply, Matrix.add_apply, map_sum, Derivation.leibniz, smul_eq_mul,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem nu_natCast_eq_zero (hk : CharZero k) {K : IntermediateField k Ω} (hS : IsCompletedAlgClosureSetup K) {n : ℕ} (hn : n ≠ 0) :
    addVal ((n : ℕ) : Ω) = 0 := by
  have h1 : ((n : ℕ) : Ω) = algebraMap k Ω (n : k) := by simp
  have hn' : (n : k) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hnorm : ‖((n : ℕ) : Ω)‖ = 1 := by rw [h1]; exact hS.norm_algebraMap_eq_one _ hn'
  have h0 : ((n : ℕ) : Ω) ≠ 0 := by intro h; rw [h, norm_zero] at hnorm; exact zero_ne_one hnorm
  rw [nu_eq_addValReal h0, addValReal, hnorm, Real.log_one, neg_zero]; rfl

theorem lt_nu_derivation_div {D : Derivation k Ω Ω} {φ : ℝ} {h : Ω} (hh : h ≠ 0) (hlt : (φ : EReal) + addVal h < addVal (D h)) :
    (φ : EReal) < addVal (D h / h) := by
  by_cases hD : D h = 0
  · rw [hD, zero_div, Curves.Local.NormalModule.nu_zero]; exact EReal.coe_lt_top φ
  · have hq : D h / h ≠ 0 := div_ne_zero hD hh
    rw [nu_eq_addValReal hh, nu_eq_addValReal hD, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hlt
    rw [nu_eq_addValReal hq, EReal.coe_lt_coe_iff]
    have : addValReal (D h / h) = addValReal (D h) - addValReal h := by
      simp only [addValReal, norm_div]
      rw [Real.log_div (norm_ne_zero_iff.2 hD) (norm_ne_zero_iff.2 hh)]; ring
    rw [this]; linarith

theorem lt_nu_sub {a b : Ω} {c : EReal} (ha : c < addVal a) (hb : c < addVal b) : c < addVal (a - b) := by
  rw [sub_eq_add_neg]; exact Curves.Local.NormalModule.lt_nu_add ha (by rw [Curves.Local.NormalModule.nu_neg]; exact hb)

theorem lt_nu_trace_of_entriesValueGt {d : ℕ} {A' : Matrix (Fin d) (Fin d) Ω} {c : ℝ} (h : EntriesValueGt A' (c : EReal)) :
    (c : EReal) < addVal A'.trace := by
  unfold Matrix.trace Matrix.diag
  exact Curves.Local.NormalModule.lt_nu_sum _ _ _ (EReal.coe_ne_top c) fun i _ => h i i

theorem lt_nu_trace_stableSubspace (h6 : LatticeInterSubspaceSummand Ω) (h7a : TraceChangeOfBasis k Ω) (h7b : ConnMatrixValueGtOfLattice k Ω) (D : Derivation k Ω Ω) (φ : ℝ)
    (hD : ∀ h : Ω, h ≠ 0 → (φ : EReal) + addVal h < addVal (D h)) {q d : ℕ} (B P : Matrix (Fin q) (Fin q) Ω)
    (hP : IsUnit P.det) (hG : EntriesValueGt (Statement.gaugeTransform D B P) (φ : EReal)) (E : Matrix (Fin d) (Fin q) Ω)
    (hE : LinearIndependent Ω E) (Bx : Matrix (Fin d) (Fin d) Ω) (hsub : entrywiseDeriv D E + E * B = Bx * E) :
    (φ : EReal) < addVal Bx.trace := by
  classical
  set M' := Submodule.span Ω (Set.range E) with hM'
  have key : ∀ (d' : ℕ) (E' : Matrix (Fin d') (Fin q) Ω), IsLatticeInterBasis P M' E' → d' = d →
      (φ : EReal) < addVal Bx.trace := by
    intro d' E' hLB hdd
    subst hdd
    have hrow : ∀ i, ∃ c : Fin d' → Ω, ∑ j, c j • E j = E' i := fun i =>
      (Submodule.mem_span_range_iff_exists_fun Ω).1 (hLB.1 i)
    choose Tf hT using hrow
    obtain ⟨T, hTf⟩ : ∃ T : Matrix (Fin d') (Fin d') Ω, T = Tf := ⟨Tf, rfl⟩
    have hTE : E' = T * E := by
      ext i l; rw [Matrix.mul_apply, hTf, ← hT i]; simp [Finset.sum_apply]
    have hTu : IsUnit T.det := by
      rw [isUnit_iff_ne_zero]; intro h0
      obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
      apply hv0
      have h1 : v ᵥ* E' = 0 := by rw [hTE, ← Matrix.vecMul_vecMul, hv, Matrix.zero_vecMul]
      have hsum : ∑ i, v i • E' i = 0 := by rw [← Matrix.vecMul_eq_sum]; exact h1
      funext i; exact Fintype.linearIndependent_iff.1 hLB.2.1 v hsum i
    set A' := (entrywiseDeriv D T + T * Bx) * T⁻¹ with hA'def
    have hA' : entrywiseDeriv D E' + E' * B = A' * E' := by
      rw [hTE, entrywiseDeriv_mul_rect, hA'def, Matrix.mul_assoc (entrywiseDeriv D T + T * Bx), ← Matrix.mul_assoc T⁻¹,
        Matrix.nonsing_inv_mul T hTu, Matrix.one_mul, Matrix.mul_assoc T E B, add_assoc, ← Matrix.mul_add,
        hsub, Matrix.add_mul, Matrix.mul_assoc]
    have hMG := (h7b inferInstance D φ (fun h hh => by rw [add_comm]; exact hD h hh) q B P hP hG).2
      M' d' E' A' hLB hA'
    have htr := h7a D q d' B E E' Bx A' T hE hTu hTE hsub hA'
    have h1 : (φ : EReal) < addVal A'.trace := lt_nu_trace_of_entriesValueGt hMG
    have h2 : (φ : EReal) < addVal (D T.det / T.det) := lt_nu_derivation_div (isUnit_iff_ne_zero.1 hTu) (hD _ (isUnit_iff_ne_zero.1 hTu))
    have e : Bx.trace = A'.trace - D T.det / T.det := by rw [htr]; ring
    rw [e]; exact lt_nu_sub h1 h2
  obtain ⟨E', hLB, -, -⟩ := h6 inferInstance q P hP M'
  have hd : Module.finrank Ω M' = d := by rw [finrank_span_eq_card hE, Fintype.card_fin]
  exact key _ E' hLB hd

theorem lt_iInf_of_finite_ne_top {ι : Type*} [Finite ι] (f : ι → EReal) {c : EReal} (hc : c ≠ ⊤) (h : ∀ i, c < f i) :
    c < ⨅ i, f i := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp only [iInf_of_empty]; exact lt_top_iff_ne_top.2 hc
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_min f
    have e : ⨅ i, f i = f i₀ := le_antisymm (iInf_le _ _) (le_iInf hi₀)
    rw [e]; exact h i₀

theorem turrittinDecomp_trace_sum_pieceMatrix {A : AlgebroidData k Ω} {M : AlgebroidModule A} (T : TurrittinDecomp M)
    (htr : ∀ a j, ((T.pieceDim a : ℕ) : Ω) * T.twistForm a j = (T.pieceMatrix a j).trace) (a : Fin T.numPieces) (X : Fin A.ρ → Ω) :
    (∑ j, X j • T.pieceMatrix a j).trace = ((T.pieceDim a : ℕ) : Ω) * T.twistFormApply a X := by
  rw [Matrix.trace_sum, TurrittinDecomp.twistFormApply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.trace_smul, ← htr, smul_eq_mul]; ring

theorem lt_nu_twistForm_of_connMatrixAbove (hk : CharZero k) {K : IntermediateField k Ω} {F : MonomialFrame K} (hS : IsCompletedAlgClosureSetup K)
    (h6 : LatticeInterSubspaceSummand Ω) (h7a : TraceChangeOfBasis k Ω) (h7b : ConnMatrixValueGtOfLattice k Ω) {A : AlgebroidData k Ω} {M : AlgebroidModule A} (T : TurrittinDecomp M)
    (hT : T.IsTurrittin F) (X : Fin A.ρ → Ω) (φ : ℝ) (hD : ∀ h : Ω, h ≠ 0 → (φ : EReal) + addVal h < addVal (A.anchor X h))
    (hst : ∃ P : Matrix (Fin M.rank) (Fin M.rank) Ω, IsUnit P.det ∧ EntriesValueGt (Statement.gaugeTransform (A.anchor X) (M.connMatrixAt X) P) (φ : EReal))
    (a : Fin T.numPieces) : (φ : EReal) < addVal (T.twistFormApply a X) := by
  obtain ⟨P, hP, hG⟩ := hst
  have hind : LinearIndependent Ω (T.pieceBasis a) := hT.linearIndependent.comp (Sigma.mk a) sigma_mk_injective
  have h := lt_nu_trace_stableSubspace h6 h7a h7b (A.anchor X) φ hD (M.connMatrixAt X) P hP hG (T.pieceBasis a) hind _ (turrittinDecomp_nabla_pieceBasis_sum T hT.nabla_pieceBasis a X)
  rw [turrittinDecomp_trace_sum_pieceMatrix T hT.trace_pieceMatrix a X, Curves.Local.NormalModule.nu_mul, nu_natCast_eq_zero hk hS (hT.pieceDim_pos a).ne', zero_add] at h
  exact h

theorem nu_eq_top_or_mem_divisibleValueGroup {K : IntermediateField k Ω} (hS : IsCompletedAlgClosureSetup K) (a : Ω) :
    addVal a = ⊤ ∨ ∃ g ∈ divisibleValueGroup K, addVal a = ((g : ℝ) : EReal) := by
  by_cases h : a = 0
  · left; rw [h, Curves.Local.NormalModule.nu_zero]
  · right; exact ⟨addValReal a, addValReal_mem_divisibleValueGroup_of_isCompletedAlgClosureSetup hS h, nu_eq_addValReal h⟩

theorem min_eq_top_or_mem_divisibleValueGroup {K : IntermediateField k Ω} {x y : EReal} (hx : x = ⊤ ∨ ∃ g ∈ divisibleValueGroup K, x = ((g : ℝ) : EReal))
    (hy : y = ⊤ ∨ ∃ g ∈ divisibleValueGroup K, y = ((g : ℝ) : EReal)) :
    min x y = ⊤ ∨ ∃ g ∈ divisibleValueGroup K, min x y = ((g : ℝ) : EReal) := by
  rcases min_choice x y with h | h <;> rw [h]
  · exact hx
  · exact hy

theorem iInf_eq_top_or_mem_divisibleValueGroup {K : IntermediateField k Ω} {ι : Type*} [Finite ι] (f : ι → EReal)
    (hf : ∀ i, f i = ⊤ ∨ ∃ g ∈ divisibleValueGroup K, f i = ((g : ℝ) : EReal)) :
    (⨅ i, f i) = ⊤ ∨ ∃ g ∈ divisibleValueGroup K, (⨅ i, f i) = ((g : ℝ) : EReal) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · left; simp only [iInf_of_empty]
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min f
  have e : ⨅ i, f i = f i₀ := le_antisymm (iInf_le _ _) (le_iInf hi₀)
  rw [e]; exact hf i₀

theorem anchorOrderOnBase_eq_top_or_mem_divisibleValueGroup {K : IntermediateField k Ω} {F : MonomialFrame K} (hStd : IsStandardFramedSetup K F) (A : AlgebroidData k Ω) (X : Fin A.ρ → Ω) :
    A.anchorOrderOnBase F X = ⊤ ∨ ∃ g ∈ divisibleValueGroup K, A.anchorOrderOnBase F X = ((g : ℝ) : EReal) := by
  have hS : IsCompletedAlgClosureSetup K := hStd.1.2.2
  rw [anchorOrderOnBase_eq_min_iInf hStd A X]
  exact min_eq_top_or_mem_divisibleValueGroup (iInf_eq_top_or_mem_divisibleValueGroup _ fun l => nu_eq_top_or_mem_divisibleValueGroup hS _) (iInf_eq_top_or_mem_divisibleValueGroup _ fun j => nu_eq_top_or_mem_divisibleValueGroup hS _)

theorem cyclicSlope_eq_top_or_mem_divisibleValueGroup {K : IntermediateField k Ω} (hS : IsCompletedAlgClosureSetup K) {q : ℕ} (α : Fin q → Ω) :
    cyclicSlope α = ⊤ ∨ ∃ g ∈ divisibleValueGroup K, cyclicSlope α = ((g : ℝ) : EReal) := by
  unfold cyclicSlope
  apply iInf_eq_top_or_mem_divisibleValueGroup
  intro j
  split_ifs with h
  · left; rfl
  · right
    refine ⟨_, ?_, rfl⟩
    have hv := addValReal_mem_divisibleValueGroup_of_isCompletedAlgClosureSetup hS h
    have hn : (q : ℝ) - (j : ℕ) = ((q - j : ℕ) : ℝ) := by rw [Nat.cast_sub j.isLt.le]
    have e : addValReal (α j) / ((q : ℝ) - (j : ℕ)) = (((q - j : ℕ) : ℚ)⁻¹ : ℚ) • addValReal (α j) := by
      rw [hn, Rat.smul_def]; push_cast; ring
    rw [e]; exact Submodule.smul_mem _ _ hv

theorem exists_mem_divisibleValueGroup_gt {K : IntermediateField k Ω} (hS : IsCompletedAlgClosureSetup K) (φ : ℝ) : ∃ γ ∈ divisibleValueGroup K, φ < γ := by
  obtain ⟨a, _, ha0, ha1⟩ := hS.exists_norm_ne_one
  have hv : addValReal a ∈ divisibleValueGroup K := addValReal_mem_divisibleValueGroup_of_isCompletedAlgClosureSetup hS ha0
  have hv0 : addValReal a ≠ 0 := by
    intro h; apply ha1; simp only [addValReal, neg_eq_zero] at h
    rcases Real.log_eq_zero.1 h with h | h | h
    · exact absurd (norm_eq_zero.1 h) ha0
    · exact h
    · linarith [norm_nonneg a]
  have hg : |addValReal a| ∈ divisibleValueGroup K := by
    rcases abs_choice (addValReal a) with h | h <;> rw [h]
    · exact hv
    · exact Submodule.neg_mem _ hv
  have hg0 : 0 < |addValReal a| := abs_pos.2 hv0
  obtain ⟨n, hn⟩ := exists_nat_gt (φ / |addValReal a|)
  refine ⟨((n : ℚ)) • |addValReal a|, Submodule.smul_mem _ _ hg, ?_⟩
  rw [Rat.smul_def]; push_cast
  rwa [div_lt_iff₀ hg0] at hn

theorem exists_cyclicVectorData [CharZero Ω] (D : Derivation k Ω Ω) (hD : D ≠ 0) {q : ℕ} (B : Matrix (Fin q) (Fin q) Ω) :
    ∃ v α : Fin q → Ω, IsCyclicVectorData D B v α := by
  let nab : (Fin q → Ω) →+ (Fin q → Ω) :=
    { toFun := nablaVec D B
      map_zero' := by ext j; simp [nablaVec]
      map_add' := fun x y => by ext j; simp [nablaVec, Matrix.add_vecMul]; ring }
  have hδ : D.restrictScalars ℤ ≠ 0 := by
    intro h; apply hD; ext a
    have := congrArg (fun θ : Derivation ℤ Ω Ω => θ a) h
    simpa using this
  have hleib : ∀ (g : Ω) (m : Fin q → Ω), nab (g • m) = (D.restrictScalars ℤ) g • m + g • nab m := by
    intro g m; ext j
    simp [nab, nablaVec, Derivation.leibniz, Matrix.smul_vecMul]; ring
  obtain ⟨m, b, hb⟩ := Algebra.cyclicVectorExists Ω (Fin q → Ω) (D.restrictScalars ℤ) nab hδ hleib
  let b' := b.reindex (finCongr (Module.finrank_fin_fun Ω))
  have hb' : ∀ i : Fin q, b' i = (nablaVec D B)^[(i : ℕ)] m := by
    intro i
    simp only [b', Module.Basis.reindex_apply, hb]
    rfl
  refine ⟨m, fun j => -(b'.repr ((nablaVec D B)^[q] m) j), ?_, ?_⟩
  · have : (fun i : Fin q => (nablaVec D B)^[(i : ℕ)] m) = ⇑b' := funext fun i => (hb' i).symm
    rw [this]; exact b'.linearIndependent
  · simp only [neg_smul, Finset.sum_neg_distrib, neg_neg]
    conv_lhs => rw [← b'.sum_repr ((nablaVec D B)^[q] m)]
    exact Finset.sum_congr rfl fun j _ => by rw [hb' j]

theorem gauge_add_smul_one (D : Derivation k Ω Ω) {n : ℕ} (B : Matrix (Fin n) (Fin n) Ω) (c : Ω)
    (P : Matrix (Fin n) (Fin n) Ω) (hP : IsUnit P.det) :
    Statement.gaugeTransform D (B + c • (1 : Matrix (Fin n) (Fin n) Ω)) P = Statement.gaugeTransform D B P + c • 1 := by
  unfold Statement.gaugeTransform
  rw [Matrix.mul_add, ← add_assoc, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.mul_nonsing_inv P hP]

theorem exists_piece_basis_entriesValueGt_phi {K : IntermediateField k Ω} {F : MonomialFrame K} (hStd : IsStandardFramedSetup K F) (h9 : ScaledCompanionBasisIsBasis K F)
    {A : AlgebroidData k Ω} (hA : A.IsLieRinehart) {M : AlgebroidModule A} (T : TurrittinDecomp M) (hT : T.IsTurrittin F) (X : Fin A.ρ → Ω) (hX : X ≠ 0)
    (φ : ℝ) (hphi : A.anchorOrder X = φ) (hphi0 : (φ : EReal) < A.anchorOrderOnBase F X)
    (a : Fin T.numPieces) (hβ : (φ : EReal) < addVal (T.twistFormApply a X)) :
    ∃ Pa : Matrix (Fin (T.pieceDim a)) (Fin (T.pieceDim a)) Ω, IsUnit Pa.det ∧
      EntriesValueGt (Statement.gaugeTransform (A.anchor X) (∑ j, X j • T.pieceMatrix a j) Pa) (φ : EReal) := by
  have hS : IsCompletedAlgClosureSetup K := hStd.1.2.2
  have hk : CharZero k := hStd.1.1
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  have hD0 : A.anchor X ≠ 0 := by
    intro h
    have : A.anchorOrder X = ⊤ := by rw [AlgebroidData.anchorOrder, h, phi_zero]
    rw [this] at hphi; exact EReal.coe_ne_top φ hphi.symm
  have hphi' : derivationOrder (A.anchor X) = (φ : EReal) := hphi
  set Bp : Matrix (Fin (T.pieceDim a)) (Fin (T.pieceDim a)) Ω := (T.piece a).connMatrixAt X with hBp
  obtain ⟨v, α, hcyc⟩ := exists_cyclicVectorData (A.anchor X) hD0 Bp
  have hs : (φ : EReal) < cyclicSlope α := by
    by_contra hle; push Not at hle
    rcases cyclicSlope_eq_top_or_mem_divisibleValueGroup hS α with htop | ⟨s, hsG, hsE⟩
    · rw [htop] at hle; exact absurd hle (not_le.2 (EReal.coe_lt_top φ))
    · apply hT.piece_not_sees a X s
      refine ⟨hX, ⟨algebroid_anchor_mem_boundedDerivations A hA X, hsG, ?_⟩, Or.inl ⟨hD0, v, α, hcyc, hsE⟩⟩
      rw [hsE, EReal.coe_le_coe_iff] at hle
      rcases hle.lt_or_eq with hlt | heq
      · left; rw [hphi']; exact EReal.coe_lt_coe_iff.2 hlt
      · right; exact ⟨by rw [hphi', heq], by rw [hphi']; exact hphi0⟩
  obtain ⟨s₀, hs₀G, hs₀φ, hs₀1, hs₀2⟩ : ∃ s₀ ∈ divisibleValueGroup K, (φ : EReal) < ((s₀ : ℝ) : EReal) ∧
      ((s₀ : ℝ) : EReal) ≤ cyclicSlope α ∧ ((s₀ : ℝ) : EReal) ≤ A.anchorOrderOnBase F X := by
    rcases min_eq_top_or_mem_divisibleValueGroup (cyclicSlope_eq_top_or_mem_divisibleValueGroup hS α) (anchorOrderOnBase_eq_top_or_mem_divisibleValueGroup hStd A X) with htop | ⟨g, hg, hgE⟩
    · obtain ⟨γ, hγ, hγφ⟩ := exists_mem_divisibleValueGroup_gt hS φ
      rw [min_eq_top] at htop
      exact ⟨γ, hγ, EReal.coe_lt_coe_iff.2 hγφ, by rw [htop.1]; exact le_top, by rw [htop.2]; exact le_top⟩
    · refine ⟨g, hg, ?_, ?_, ?_⟩
      · rw [← hgE]; exact lt_min hs hphi0
      · rw [← hgE]; exact min_le_left _ _
      · rw [← hgE]; exact min_le_right _ _
  obtain ⟨hunit, -, -, -, hMGe⟩ := h9 hStd (A.anchor X) (T.pieceDim a) Bp v α s₀ hcyc hs₀G
  have hG := hMGe hs₀1 hs₀2
  refine ⟨scaledCompanionBasis F (A.anchor X) Bp v s₀, hunit, ?_⟩
  have hBx : (∑ j, X j • T.pieceMatrix a j) = Bp + T.twistFormApply a X • (1 : Matrix (Fin (T.pieceDim a)) (Fin (T.pieceDim a)) Ω) := by
    rw [hBp, turrittinDecomp_piece_connMatrixAt, sub_add_cancel]
  rw [hBx, gauge_add_smul_one (A.anchor X) Bp _ _ hunit]
  intro i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  refine Curves.Local.NormalModule.lt_nu_add (lt_of_lt_of_le hs₀φ (hG i j)) ?_
  split_ifs
  · rw [_root_.mul_one]; exact hβ
  · rw [MulZeroClass.mul_zero, Curves.Local.NormalModule.nu_zero]; exact EReal.coe_lt_top φ

theorem nablaVec_row_rect (D : Derivation k Ω Ω) {d q : ℕ} (B : Matrix (Fin q) (Fin q) Ω) (P : Matrix (Fin d) (Fin q) Ω)
    (i : Fin d) : nablaVec D B (P i) = (entrywiseDeriv D P + P * B) i := by
  ext j; simp [nablaVec, entrywiseDeriv, Matrix.vecMul, Matrix.mul_apply, dotProduct]

theorem exists_basis_entriesValueGt_of_blocks (D : Derivation k Ω Ω) {q : ℕ} (B : Matrix (Fin q) (Fin q) Ω) {na : ℕ}
    (dim : Fin na → ℕ) (E : (a : Fin na) → Matrix (Fin (dim a)) (Fin q) Ω)
    (hind : LinearIndependent Ω (fun p : (Σ a : Fin na, Fin (dim a)) => E p.1 p.2))
    (hspan : Submodule.span Ω (Set.range (fun p : (Σ a : Fin na, Fin (dim a)) => E p.1 p.2)) = ⊤)
    (Bx : (a : Fin na) → Matrix (Fin (dim a)) (Fin (dim a)) Ω)
    (hsub : ∀ a, entrywiseDeriv D (E a) + E a * B = Bx a * E a) (c : EReal) (hc : c ≠ ⊤)
    (hp : ∀ a, ∃ Pa : Matrix (Fin (dim a)) (Fin (dim a)) Ω, IsUnit Pa.det ∧ EntriesValueGt (Statement.gaugeTransform D (Bx a) Pa) c) :
    ∃ P : Matrix (Fin q) (Fin q) Ω, IsUnit P.det ∧ EntriesValueGt (Statement.gaugeTransform D B P) c := by
  classical
  choose Pa hPa hGa using hp
  let W : (Σ a : Fin na, Fin (dim a)) → (Fin q → Ω) := fun p => (Pa p.1 * E p.1) p.2
  have hrowP : ∀ a (i : Fin (dim a)), (Pa a * E a) i = ∑ m, Pa a i m • E a m := fun a i => by
    ext l; simp [Matrix.mul_apply, Finset.sum_apply]
  have hW : LinearIndependent Ω W := by
    rw [Fintype.linearIndependent_iff]
    intro g hg p
    have h1 : ∑ p, g p • W p =
        ∑ p : (Σ a : Fin na, Fin (dim a)), (∑ i : Fin (dim p.1), g ⟨p.1, i⟩ * Pa p.1 i p.2) • E p.1 p.2 := by
      rw [Fintype.sum_sigma, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp only [W]
      simp only [hrowP, Finset.smul_sum, smul_smul, Finset.sum_smul]
      exact Finset.sum_comm
    rw [h1] at hg
    have h2 := Fintype.linearIndependent_iff.1 hind _ hg
    have h3 : ∀ a, (fun i => g ⟨a, i⟩) ᵥ* Pa a = 0 := fun a => funext fun m => by
      have := h2 ⟨a, m⟩
      simpa [Matrix.vecMul, dotProduct] using this
    have h4 : ∀ a, (fun i => g ⟨a, i⟩) = 0 := fun a => by
      have := congrArg (fun w => w ᵥ* (Pa a)⁻¹) (h3 a)
      simpa [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (hPa a)] using this
    exact congrFun (h4 p.1) p.2
  have hcard : Fintype.card (Σ a : Fin na, Fin (dim a)) = q := by
    let b := Module.Basis.mk hind (by rw [hspan])
    rw [← Module.finrank_eq_card_basis b, Module.finrank_fin_fun]
  let e : Fin q ≃ (Σ a : Fin na, Fin (dim a)) := (Fintype.equivFinOfCardEq hcard).symm
  let P : Matrix (Fin q) (Fin q) Ω := fun i => W (e i)
  have hPu : IsUnit P.det :=
    (Matrix.isUnit_iff_isUnit_det P).1 (Matrix.linearIndependent_rows_iff_isUnit.1 (hW.comp e e.injective))
  have hrowW : ∀ p : (Σ a : Fin na, Fin (dim a)),
      nablaVec D B (W p) = ∑ m : Fin (dim p.1), Statement.gaugeTransform D (Bx p.1) (Pa p.1) p.2 m • W ⟨p.1, m⟩ := by
    rintro ⟨a, r⟩
    have e1 : entrywiseDeriv D (Pa a * E a) + Pa a * E a * B = Statement.gaugeTransform D (Bx a) (Pa a) * (Pa a * E a) := by
      rw [entrywiseDeriv_mul_rect, Matrix.mul_assoc (Pa a) (E a) B, add_assoc, ← Matrix.mul_add, hsub a,
        ← Matrix.mul_assoc (Pa a) (Bx a), ← Matrix.add_mul, ← gauge_mul_eq_entrywiseDeriv_add D (Bx a) (Pa a) (hPa a),
        Matrix.mul_assoc]
    show nablaVec D B ((Pa a * E a) r) = ∑ m, Statement.gaugeTransform D (Bx a) (Pa a) r m • (Pa a * E a) m
    rw [nablaVec_row_rect, e1]
    ext l; simp [Matrix.mul_apply, Finset.sum_apply]
  let G : Matrix (Fin q) (Fin q) Ω := fun i l =>
    ∑ m : Fin (dim (e i).1), if e l = ⟨(e i).1, m⟩ then Statement.gaugeTransform D (Bx (e i).1) (Pa (e i).1) (e i).2 m else 0
  have hGrows : ∀ i, nablaVec D B (P i) = G i ᵥ* P := by
    intro i
    rw [Matrix.vecMul_eq_sum]
    show nablaVec D B (W (e i)) = ∑ l, G i l • W (e l)
    rw [hrowW]
    simp only [G, Finset.sum_smul, ite_smul, zero_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [← Equiv.eq_symm_apply, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Equiv.apply_symm_apply]
  refine ⟨P, hPu, ?_⟩
  rw [gauge_eq_of_rows D B P G hPu hGrows]
  intro i l
  refine Curves.Local.NormalModule.lt_nu_sum _ _ _ hc fun m _ => ?_
  split_ifs
  · exact hGa _ _ _
  · rw [Curves.Local.NormalModule.nu_zero]; exact lt_top_iff_ne_top.2 hc

theorem bothConnMatricesAboveAnchorOrder_iff_of_trace_lemmas (K : IntermediateField k Ω) (F : MonomialFrame K) (h6 : LatticeInterSubspaceSummand Ω) (h7a : TraceChangeOfBasis k Ω)
    (h7b : ConnMatrixValueGtOfLattice k Ω) (h9 : ScaledCompanionBasisIsBasis K F) : StarConditionIffPhiLtTau K F := by
  intro hStd A N₁ N₂ T₁ T₂ hA _ _ hT₁ hT₂ X
  have hS : IsCompletedAlgClosureSetup K := hStd.1.2.2
  have hk : CharZero k := hStd.1.1
  have common : A.anchorOrder X < A.horizontalOrder F X → ∃ φ : ℝ, A.anchorOrder X = φ ∧ (φ : EReal) < A.anchorOrderOnBase F X ∧ X ≠ 0 ∧
      ∀ h : Ω, h ≠ 0 → (φ : EReal) + addVal h < addVal (A.anchor X h) := by
    intro hlt
    have hne_top : A.anchorOrder X ≠ ⊤ := ne_top_of_lt hlt
    have hne_bot : A.anchorOrder X ≠ ⊥ := phi_ne_bot_of_boundedDerivations (algebroid_anchor_mem_boundedDerivations A hA X)
    have h0 : A.anchorOrder X < A.anchorOrderOnBase F X := lt_of_lt_of_le hlt (min_le_left _ _)
    refine ⟨(A.anchorOrder X).toReal, (EReal.coe_toReal hne_top hne_bot).symm, ?_, ?_, ?_⟩
    · rw [EReal.coe_toReal hne_top hne_bot]; exact h0
    · rintro rfl; apply hne_top
      have : A.anchor 0 = 0 := by simp [AlgebroidData.anchor]
      rw [AlgebroidData.anchorOrder, this, phi_zero]
    · intro h hh
      rw [EReal.coe_toReal hne_top hne_bot]
      exact strictValuationGrowth K F hStd (A.anchor X) (algebroid_anchor_mem_boundedDerivations A hA X) h0 h hh
  constructor
  · rintro ⟨hlt, hst1, hst2⟩
    obtain ⟨φ, hφ, -, -, hD⟩ := common hlt
    unfold HasConnMatrixAboveAnchorOrder at hst1 hst2
    rw [hφ] at hst1 hst2
    unfold tauSeminorm; rw [hφ] at hlt ⊢
    refine lt_min hlt (lt_min ?_ ?_)
    · exact lt_iInf_of_finite_ne_top _ (EReal.coe_ne_top φ) fun a => lt_nu_twistForm_of_connMatrixAbove hk hS h6 h7a h7b T₁ hT₁ X φ hD hst1 a
    · exact lt_iInf_of_finite_ne_top _ (EReal.coe_ne_top φ) fun a => lt_nu_twistForm_of_connMatrixAbove hk hS h6 h7a h7b T₂ hT₂ X φ hD hst2 a
  · intro hlt
    have hhor : A.anchorOrder X < A.horizontalOrder F X := lt_of_lt_of_le hlt (min_le_left _ _)
    obtain ⟨φ, hφ, hphi0, hX, -⟩ := common hhor
    refine ⟨hhor, ?_, ?_⟩
    · unfold HasConnMatrixAboveAnchorOrder; rw [hφ]
      refine exists_basis_entriesValueGt_of_blocks (A.anchor X) (N₁.connMatrixAt X) T₁.pieceDim T₁.pieceBasis hT₁.linearIndependent hT₁.span_eq_top
        (fun a => ∑ j, X j • T₁.pieceMatrix a j) (fun a => turrittinDecomp_nabla_pieceBasis_sum T₁ hT₁.nabla_pieceBasis a X) _ (EReal.coe_ne_top φ) fun a => ?_
      refine exists_piece_basis_entriesValueGt_phi hStd h9 hA T₁ hT₁ X hX φ hφ hphi0 a ?_
      rw [← hφ]
      exact lt_of_lt_of_le hlt (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (iInf_le _ a)))
    · unfold HasConnMatrixAboveAnchorOrder; rw [hφ]
      refine exists_basis_entriesValueGt_of_blocks (A.anchor X) (N₂.connMatrixAt X) T₂.pieceDim T₂.pieceBasis hT₂.linearIndependent hT₂.span_eq_top
        (fun a => ∑ j, X j • T₂.pieceMatrix a j) (fun a => turrittinDecomp_nabla_pieceBasis_sum T₂ hT₂.nabla_pieceBasis a X) _ (EReal.coe_ne_top φ) fun a => ?_
      refine exists_piece_basis_entriesValueGt_phi hStd h9 hA T₂ hT₂ X hX φ hφ hphi0 a ?_
      rw [← hφ]
      exact lt_of_lt_of_le hlt (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (iInf_le _ a)))

end Foliation.AllRanks.Local.Splitting
