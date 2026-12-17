import Foliation.AllRanks.Local.TerminalCase.LevelNormAndIntegrality
import Foliation.AllRanks.Local.TerminalCase.GaloisStableLatticeBasis
import Foliation.Curves.Local.ThickTowers.GaloisActionCompletion
import Foliation.Curves.Local.Derivations.OrbitAveraging

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open Curves.Local.Derivations Curves.Local.ThickTowers SplittingOperator Local.Statement TerminalCase Splitting Statement Matrix

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem mul_apply_row_eq_vecMul {m n p : Type} [Fintype n] (A : Matrix m n Ω) (B : Matrix n p Ω) (i : m) :
    (A * B) i = A i ᵥ* B := by
  funext j; simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]

theorem gauge_eq_of_rows {q : ℕ} (D : Derivation k Ω Ω) (B P : Matrix (Fin q) (Fin q) Ω) (hP : IsUnit P.det)
    (c : Fin q → Fin q → Ω) (h : ∀ n, (entrywiseDeriv D P + P * B) n = c n ᵥ* P) : Statement.gaugeTransform D B P = c := by
  funext n
  rw [Statement.gaugeTransform, mul_apply_row_eq_vecMul, h n, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv P hP, Matrix.vecMul_one]

theorem gauge_mul_eq_entrywiseDeriv_add_mul {q : ℕ} (D : Derivation k Ω Ω) (B P : Matrix (Fin q) (Fin q) Ω) (hP : IsUnit P.det) :
    Statement.gaugeTransform D B P * P = entrywiseDeriv D P + P * B := by
  rw [Statement.gaugeTransform, Matrix.mul_assoc, Matrix.nonsing_inv_mul P hP, Matrix.mul_one]

theorem exists_basis_level_ge_of_pieces {K : IntermediateField k Ω} {F : MonomialFrame K} {A : AlgebroidData k Ω} {M : AlgebroidModule A} (T : TurrittinDecomp M)
    (hT : T.IsTurrittin F) (X : Fin A.ρ → Ω) (t : EReal)
    (hP : ∀ a, ∃ P : Matrix (Fin (T.pieceDim a)) (Fin (T.pieceDim a)) Ω, IsUnit P.det ∧
      EntriesValueGe (Statement.gaugeTransform (A.anchor X) (∑ j, X j • T.pieceMatrix a j) P) t) :
    ∃ P : Matrix (Fin M.rank) (Fin M.rank) Ω, IsUnit P.det ∧ EntriesValueGe (Statement.gaugeTransform (A.anchor X) (M.connMatrixAt X) P) t := by
  classical
  choose Pa hPa hGa using hP
  set D := A.anchor X with hDdef
  let fam : (Σ a : Fin T.numPieces, Fin (T.pieceDim a)) → (Fin M.rank → Ω) := fun p => T.pieceBasis p.1 p.2
  have hspan : ⊤ ≤ Submodule.span Ω (Set.range fam) := le_of_eq hT.span_eq_top.symm
  let bas := Module.Basis.mk hT.linearIndependent hspan
  have hcard : Fintype.card (Σ a : Fin T.numPieces, Fin (T.pieceDim a)) = M.rank := by
    have := Module.finrank_eq_card_basis bas
    rw [Module.finrank_fin_fun] at this
    exact this.symm
  let e : (Σ a : Fin T.numPieces, Fin (T.pieceDim a)) ≃ Fin M.rank := Fintype.equivOfCardEq (hcard.trans (Fintype.card_fin _).symm)
  let R : (Σ a : Fin T.numPieces, Fin (T.pieceDim a)) → (Fin M.rank → Ω) := fun p => Pa p.1 p.2 ᵥ* T.pieceBasis p.1
  let P : Matrix (Fin M.rank) (Fin M.rank) Ω := fun n => R (e.symm n)
  have hPe : ∀ p, P (e p) = R p := fun p => by simp [P]

  have hQ : ∀ a, entrywiseDeriv D (Pa a * T.pieceBasis a) + Pa a * T.pieceBasis a * M.connMatrixAt X =
      Statement.gaugeTransform D (∑ j, X j • T.pieceMatrix a j) (Pa a) * (Pa a * T.pieceBasis a) := by
    intro a
    have hs : entrywiseDeriv D (T.pieceBasis a) + T.pieceBasis a * M.connMatrixAt X = (∑ j, X j • T.pieceMatrix a j) * T.pieceBasis a := turrittinDecomp_nabla_pieceBasis_sum T hT.nabla_pieceBasis a X
    calc entrywiseDeriv D (Pa a * T.pieceBasis a) + Pa a * T.pieceBasis a * M.connMatrixAt X
        = entrywiseDeriv D (Pa a) * T.pieceBasis a + Pa a * (entrywiseDeriv D (T.pieceBasis a) + T.pieceBasis a * M.connMatrixAt X) := by
          rw [entrywiseDeriv_mul_leibniz]; simp only [Matrix.mul_add, Matrix.mul_assoc]; abel
      _ = (entrywiseDeriv D (Pa a) + Pa a * (∑ j, X j • T.pieceMatrix a j)) * T.pieceBasis a := by
          rw [hs, Matrix.add_mul, Matrix.mul_assoc]
      _ = Statement.gaugeTransform D (∑ j, X j • T.pieceMatrix a j) (Pa a) * (Pa a * T.pieceBasis a) := by
          rw [← Matrix.mul_assoc, gauge_mul_eq_entrywiseDeriv_add_mul D _ _ (hPa a)]

  let c' : (Σ a : Fin T.numPieces, Fin (T.pieceDim a)) → Fin M.rank → Ω := fun p =>
    ∑ k : Fin (T.pieceDim p.1), Statement.gaugeTransform D (∑ j, X j • T.pieceMatrix p.1 j) (Pa p.1) p.2 k • Pi.single (e ⟨p.1, k⟩) 1
  let c : Fin M.rank → Fin M.rank → Ω := fun n => c' (e.symm n)
  have hrow' : ∀ p, (entrywiseDeriv D P + P * M.connMatrixAt X) (e p) = c' p ᵥ* P := by
    rintro ⟨a, i⟩
    have h1 := congrFun (hQ a) i
    have hl : (entrywiseDeriv D P + P * M.connMatrixAt X) (e ⟨a, i⟩) = (entrywiseDeriv D (Pa a * T.pieceBasis a) + Pa a * T.pieceBasis a * M.connMatrixAt X) i := by
      funext l
      simp only [Matrix.add_apply, entrywiseDeriv, mul_apply_row_eq_vecMul, hPe]
      rfl
    rw [hl, h1, mul_apply_row_eq_vecMul, Matrix.vecMul_eq_sum]
    simp only [c', Matrix.sum_vecMul, Matrix.smul_vecMul, Matrix.single_one_vecMul]
    refine Finset.sum_congr rfl fun k _ => ?_
    show _ = _ • P (e ⟨a, k⟩)
    rw [hPe, mul_apply_row_eq_vecMul]
  have hrow : ∀ n, (entrywiseDeriv D P + P * M.connMatrixAt X) n = c n ᵥ* P := by
    intro n
    have := hrow' (e.symm n)
    rwa [e.apply_symm_apply] at this

  have hinjP : Function.Injective fun v : Fin M.rank → Ω => v ᵥ* P := by
    intro v w hvw
    simp only at hvw
    have h0 : (v - w) ᵥ* P = 0 := by rw [Matrix.sub_vecMul, hvw, sub_self]
    set u := v - w with hu
    have hsum : u ᵥ* P = ∑ a, ∑ l, ((fun i => u (e ⟨a, i⟩)) ᵥ* Pa a) l • T.pieceBasis a l := by
      rw [Matrix.vecMul_eq_sum]
      rw [← Fintype.sum_equiv e (fun p => u (e p) • R p) (fun n => u n • P n) (fun p => by rw [hPe])]
      rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [R]
      have : ∑ i, u (e ⟨a, i⟩) • (Pa a i ᵥ* T.pieceBasis a) = ((fun i => u (e ⟨a, i⟩)) ᵥ* Pa a) ᵥ* T.pieceBasis a := by
        rw [Matrix.vecMul_vecMul, Matrix.vecMul_eq_sum]
        refine Finset.sum_congr rfl fun i _ => by rw [mul_apply_row_eq_vecMul]
      rw [this, Matrix.vecMul_eq_sum]
    have hg := Fintype.linearIndependent_iff.1 hT.linearIndependent
      (fun p => ((fun i => u (e ⟨p.1, i⟩)) ᵥ* Pa p.1) p.2)
      (by rw [Fintype.sum_sigma]; rw [← hsum]; exact h0)
    have hw : ∀ a, (fun i => u (e ⟨a, i⟩)) = 0 := by
      intro a
      have hz : (fun i => u (e ⟨a, i⟩)) ᵥ* Pa a = 0 ᵥ* Pa a := by
        funext l; rw [Matrix.zero_vecMul]; exact hg ⟨a, l⟩
      exact (Matrix.vecMul_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 (hPa a))) hz
    have hu0 : u = 0 := by
      funext n
      rcases hp : e.symm n with ⟨a, i⟩
      have hn : n = e ⟨a, i⟩ := by rw [← hp]; simp
      rw [hn]
      exact congrFun (hw a) i
    exact sub_eq_zero.1 hu0
  have hPu : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).1 (Matrix.vecMul_injective_iff_isUnit.1 hinjP)
  refine ⟨P, hPu, ?_⟩
  rw [gauge_eq_of_rows D _ P hPu c hrow]
  intro n m
  show t ≤ addVal (c' (e.symm n) m)
  generalize e.symm n = p
  rcases p with ⟨a, i⟩
  simp only [c', Finset.sum_apply]
  refine le_nu_sum _ _ _ fun k _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases h : e ⟨a, k⟩ = m
  · subst h; simpa using hGa a i k
  · rw [Pi.single_eq_of_ne' h, MulZeroClass.mul_zero, Curves.Local.NormalModule.nu_zero]; exact le_top

theorem le_nu_derivation_div (D : Derivation k Ω Ω) (t : ℝ) (hD : ∀ h : Ω, h ≠ 0 → addVal h + ((t : ℝ) : EReal) ≤ addVal (D h))
    {h : Ω} (h0 : h ≠ 0) : ((t : ℝ) : EReal) ≤ addVal (D h / h) := by
  by_cases hz : D h = 0
  · rw [hz, zero_div, Curves.Local.NormalModule.nu_zero]; exact le_top
  have h1 := hD h h0
  rw [nu_eq_addValReal h0, nu_eq_addValReal hz, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
  rw [nu_eq_addValReal (div_ne_zero hz h0), EReal.coe_le_coe_iff]
  simp only [addValReal, norm_div] at h1 ⊢
  rw [Real.log_div (norm_ne_zero_iff.2 hz) (norm_ne_zero_iff.2 h0)]
  linarith

theorem nu_neg_eq (a : Ω) : addVal (-a) = addVal a := by
  by_cases h : a = 0
  · simp [h]
  · rw [nu_eq_addValReal h, nu_eq_addValReal (neg_ne_zero.2 h)]; simp [addValReal]

theorem le_nu_trace_of_mge {d : ℕ} {A : Matrix (Fin d) (Fin d) Ω} {t : EReal} (hA : EntriesValueGe A t) : t ≤ addVal A.trace :=
  le_nu_sum _ _ _ fun i _ => hA i i

theorem le_nu_trace_of_stable_subspace (D : Derivation k Ω Ω) (t : ℝ) (hD : ∀ h : Ω, h ≠ 0 → addVal h + ((t : ℝ) : EReal) ≤ addVal (D h))
    {q : ℕ} (B P : Matrix (Fin q) (Fin q) Ω) (hP : IsUnit P.det) (hG : EntriesValueGe (Statement.gaugeTransform D B P) ((t : ℝ) : EReal))
    {d : ℕ} (E' : Matrix (Fin d) (Fin q) Ω) (A' : Matrix (Fin d) (Fin d) Ω) (hE' : LinearIndependent Ω E')
    (hA' : entrywiseDeriv D E' + E' * B = A' * E') : ((t : ℝ) : EReal) ≤ addVal A'.trace := by
  classical
  set W := Submodule.span Ω (Set.range E')
  have hrank : Module.finrank Ω W = d := by rw [finrank_span_eq_card hE']; simp
  have key : ∀ (n : ℕ) (Eb : Matrix (Fin n) (Fin q) Ω), n = d → IsLatticeInterBasis P W Eb →
      ((t : ℝ) : EReal) ≤ addVal A'.trace := by
    intro n Eb hn hEb
    subst hn
    have hex : ∀ j, ∃ c : Fin n → Ω, ∑ i, c i • E' i = Eb j := fun j =>
      (Submodule.mem_span_range_iff_exists_fun Ω).1 (hEb.1 j)
    obtain ⟨Tm, hTm⟩ : ∃ Tm : Matrix (Fin n) (Fin n) Ω, ∀ j, ∑ i, Tm j i • E' i = Eb j :=
      ⟨fun j => (hex j).choose, fun j => (hex j).choose_spec⟩
    have hTE : Eb = Tm * E' := by
      funext j; rw [mul_apply_row_eq_vecMul, Matrix.vecMul_eq_sum, hTm j]
    have hinjT : Function.Injective fun v : Fin n → Ω => v ᵥ* Tm := by
      intro v w hvw
      simp only at hvw
      apply vecMul_injective_of_linearIndependent' hEb.2.1
      rw [hTE, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, hvw]
    have hTu : IsUnit Tm.det := (Matrix.isUnit_iff_isUnit_det Tm).1 (Matrix.vecMul_injective_iff_isUnit.1 hinjT)
    set Ab := (entrywiseDeriv D Tm + Tm * A') * Tm⁻¹ with hAb
    have hAbE : entrywiseDeriv D Eb + Eb * B = Ab * Eb := by
      rw [hTE, entrywiseDeriv_mul_leibniz, hAb, Matrix.mul_assoc _ Tm⁻¹, ← Matrix.mul_assoc Tm⁻¹,
        Matrix.nonsing_inv_mul Tm hTu, Matrix.one_mul, Matrix.add_mul, Matrix.mul_assoc Tm A', ← hA',
        Matrix.mul_add, Matrix.mul_assoc Tm E' B]
      abel
    have hAbG : EntriesValueGe Ab ((t : ℝ) : EReal) :=
      (connMatrixValueGeOfLattice k Ω ‹IsUltrametricDist Ω› D t hD q B P hP hG).2 W n Eb Ab hEb hAbE
    have htr := traceChangeOfBasis k Ω D q n B E' Eb A' Ab Tm hE' hTu hTE hA' hAbE
    have hdet : Tm.det ≠ 0 := hTu.ne_zero
    have e2 : A'.trace = Ab.trace + -(D Tm.det / Tm.det) := by rw [htr]; ring
    rw [e2]
    refine le_trans (le_min (le_nu_trace_of_mge hAbG) ?_) (Curves.Local.NormalModule.min_nu_le_nu_add _ _)
    rw [nu_neg_eq]
    exact le_nu_derivation_div D t hD hdet
  obtain ⟨Eb, hEb, -, -⟩ := latticeInterSubspace_basis Ω ‹IsUltrametricDist Ω› q P hP W
  exact key _ Eb hrank hEb

theorem le_nu_trace_stable_subspace_of_pieces {K : IntermediateField k Ω} {F : MonomialFrame K} {A : AlgebroidData k Ω} {M : AlgebroidModule A} (T : TurrittinDecomp M)
    (hT : T.IsTurrittin F) (X : Fin A.ρ → Ω) (t : ℝ)
    (hP : ∀ a, ∃ P : Matrix (Fin (T.pieceDim a)) (Fin (T.pieceDim a)) Ω, IsUnit P.det ∧
      EntriesValueGe (Statement.gaugeTransform (A.anchor X) (∑ j, X j • T.pieceMatrix a j) P) ((t : ℝ) : EReal))
    (hD : ∀ h : Ω, h ≠ 0 → addVal h + ((t : ℝ) : EReal) ≤ addVal (A.anchor X h))
    {d : ℕ} (E' : Matrix (Fin d) (Fin M.rank) Ω) (A' : Matrix (Fin d) (Fin d) Ω) (hE' : LinearIndependent Ω E')
    (hA' : entrywiseDeriv (A.anchor X) E' + E' * M.connMatrixAt X = A' * E') : ((t : ℝ) : EReal) ≤ addVal A'.trace := by
  obtain ⟨P, hPu, hG⟩ := exists_basis_level_ge_of_pieces T hT X _ hP
  exact le_nu_trace_of_stable_subspace (A.anchor X) t hD (M.connMatrixAt X) P hPu hG E' A' hE' hA'

theorem nu_natCast_eq_zero {K : IntermediateField k Ω} {F : MonomialFrame K} (hStd : IsStandardFramedSetup K F) {n : ℕ} (hn : 0 < n) :
    addVal ((n : ℕ) : Ω) = 0 := by
  have : CharZero k := hStd.1.1
  have hk : ((n : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have h1 : ‖((n : ℕ) : Ω)‖ = 1 := by
    have := hStd.1.2.2.norm_algebraMap_eq_one _ hk
    rwa [_root_.map_natCast] at this
  have h0 : ((n : ℕ) : Ω) ≠ 0 := by
    intro h; rw [h, norm_zero] at h1; exact zero_ne_one h1
  rw [nu_eq_addValReal h0]
  simp [addValReal, h1]

theorem le_nu_twistFormApply_of_le_nu_trace {K : IntermediateField k Ω} {F : MonomialFrame K} (hStd : IsStandardFramedSetup K F) {A : AlgebroidData k Ω} {M : AlgebroidModule A}
    (T : TurrittinDecomp M) (hT : T.IsTurrittin F) (b : Fin T.numPieces) (Y : Fin A.ρ → Ω) {t : EReal}
    (h : t ≤ addVal (∑ j, Y j • T.pieceMatrix b j).trace) : t ≤ addVal (T.twistFormApply b Y) := by
  have e : (∑ j, Y j • T.pieceMatrix b j).trace = ((T.pieceDim b : ℕ) : Ω) * T.twistFormApply b Y := by
    rw [Matrix.trace_sum, TurrittinDecomp.twistFormApply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.trace_smul, ← hT.trace_pieceMatrix b j, smul_eq_mul]; ring
  rw [e, Curves.Local.NormalModule.nu_mul, nu_natCast_eq_zero hStd (hT.pieceDim_pos b), zero_add] at h
  exact h

theorem nu_add_le_nu_derivation_of_le_phi (D : Derivation k Ω Ω) (t : ℝ) (ht : ((t : ℝ) : EReal) ≤ derivationOrder D) :
    ∀ h : Ω, h ≠ 0 → addVal h + ((t : ℝ) : EReal) ≤ addVal (D h) := by
  intro h h0
  by_cases hz : D h = 0
  · rw [hz, Curves.Local.NormalModule.nu_zero]; exact le_top
  have h1 : ((t : ℝ) : EReal) ≤ addVal (D h) - addVal h := le_trans ht (iInf₂_le h h0)
  rw [nu_eq_addValReal h0, nu_eq_addValReal hz, ← EReal.coe_sub, EReal.coe_le_coe_iff] at h1
  rw [nu_eq_addValReal h0, nu_eq_addValReal hz, ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith

theorem linearIndependent_piece_basis {K : IntermediateField k Ω} {F : MonomialFrame K} {A : AlgebroidData k Ω} {M : AlgebroidModule A} (T : TurrittinDecomp M)
    (hT : T.IsTurrittin F) (b : Fin T.numPieces) : LinearIndependent Ω (T.pieceBasis b) :=
  hT.linearIndependent.comp (Sigma.mk b) sigma_mk_injective

theorem exists_levels_of_pieces_and_anchor {K : IntermediateField k Ω} {F : MonomialFrame K} (hStd : IsStandardFramedSetup K F) (h9 : ScaledCompanionBasisIsBasis K F)
    (h9b : LinearConnBasisOfEigenvalueBound K F) {Ξ : Type} [AddCommGroup Ξ] [Fintype Ξ] (D : TerminalCoordData k Ω Ξ) (hD : D.IsTerminalData F)
    (X : Fin D.algebroid.ρ → Ω) (hX : X ≠ 0) :
    ∃ t : ℝ, D.tauSeminorm F X = ((t : ℝ) : EReal) ∧
      (∀ a, ∃ P : Matrix (Fin (D.decomp₁.pieceDim a)) (Fin (D.decomp₁.pieceDim a)) Ω, IsUnit P.det ∧
        EntriesValueGe (Statement.gaugeTransform (D.algebroid.anchor X) (∑ j, X j • D.decomp₁.pieceMatrix a j) P) ((t : ℝ) : EReal)) ∧
      (∀ a, ∃ P : Matrix (Fin (D.decomp₂.pieceDim a)) (Fin (D.decomp₂.pieceDim a)) Ω, IsUnit P.det ∧
        EntriesValueGe (Statement.gaugeTransform (D.algebroid.anchor X) (∑ j, X j • D.decomp₂.pieceMatrix a j) P) ((t : ℝ) : EReal)) ∧
      (∀ h : Ω, h ≠ 0 → addVal h + ((t : ℝ) : EReal) ≤ addVal (D.algebroid.anchor X h)) := by
  obtain ⟨t, -, hte⟩ := (tau_isNorm K F hStd Ξ D hD).1 X hX
  have h2 := connection_level_ge_tau_of_valuation_bounds K F h9 h9b hStd Ξ D hD X hX
  rw [hte] at h2
  refine ⟨t, hte, h2.1, h2.2, nu_add_le_nu_derivation_of_le_phi _ t ?_⟩
  rw [← hte]; exact hD.tauSeminorm_le_anchorOrder X hX

theorem tau_le_of_hor_eq {K : IntermediateField k Ω} {F : MonomialFrame K} {Ξ : Type} [AddCommGroup Ξ] (D : TerminalCoordData k Ω Ξ)
    (X X' : Fin D.algebroid.ρ → Ω) (hhor : D.algebroid.horizontalOrder F X' = D.algebroid.horizontalOrder F X)
    (h1 : ∀ b, D.tauSeminorm F X ≤ addVal (D.decomp₁.twistFormApply b X')) (h2 : ∀ b, D.tauSeminorm F X ≤ addVal (D.decomp₂.twistFormApply b X')) :
    D.tauSeminorm F X ≤ D.tauSeminorm F X' := by
  show D.tauSeminorm F X ≤ min (D.algebroid.horizontalOrder F X') (min (D.decomp₁.minTwistFormVal X') (D.decomp₂.minTwistFormVal X'))
  refine le_min ?_ (le_min (le_iInf h1) (le_iInf h2))
  rw [hhor]; exact min_le_left _ _

section Ch

variable {Ξ : Type} [AddCommGroup Ξ] [Fintype Ξ]

theorem derivation_apply_eq_zero_of_pow_eq_one [CharZero Ω] (D : Derivation k Ω Ω) {ζ : Ω} {n : ℕ} (hn : n ≠ 0) (hζ : ζ ^ n = 1) : D ζ = 0 := by
  have h0 : ζ ≠ 0 := by rintro rfl; rw [zero_pow hn] at hζ; exact zero_ne_one hζ
  have h1 := D.leibniz_pow ζ n
  rw [hζ, Derivation.map_one_eq_zero] at h1
  have h2 : ((n : ℕ) : Ω) * ζ ^ (n - 1) * D ζ = 0 := by
    have e : ((n : ℕ) : Ω) * ζ ^ (n - 1) * D ζ = n • ζ ^ (n - 1) • D ζ := by
      simp [nsmul_eq_mul, smul_eq_mul, _root_.mul_assoc]
    rw [e, ← h1]
  rcases mul_eq_zero.1 h2 with h | h
  · rcases mul_eq_zero.1 h with h' | h'
    · exact absurd h' (Nat.cast_ne_zero.2 hn)
    · exact absurd h' (pow_ne_zero _ h0)
  · exact h

theorem character_pow_card_eq_one (ch : Multiplicative Ξ →* Ωˣ) (x : Multiplicative Ξ) :
    ((ch x : Ωˣ) : Ω) ^ Fintype.card (Multiplicative Ξ) = 1 := by
  rw [← Units.val_pow_eq_pow_val, ← _root_.map_pow, pow_card_eq_one, _root_.map_one, Units.val_one]

theorem derivation_character_eq_zero [CharZero Ω] (D : Derivation k Ω Ω) (ch : Multiplicative Ξ →* Ωˣ) (x : Multiplicative Ξ) :
    D ((ch x : Ωˣ) : Ω) = 0 :=
  derivation_apply_eq_zero_of_pow_eq_one D Fintype.card_ne_zero (character_pow_card_eq_one ch x)

theorem character_zero_eq_one (ch : Multiplicative Ξ →* Ωˣ) : ((ch (Multiplicative.ofAdd (0 : Ξ)) : Ωˣ) : Ω) = 1 := by
  rw [ofAdd_zero, _root_.map_one, Units.val_one]

theorem tau_le_tau_characterActionByDegree {K : IntermediateField k Ω} {F : MonomialFrame K} (hStd : IsStandardFramedSetup K F) (h9 : ScaledCompanionBasisIsBasis K F)
    (h9b : LinearConnBasisOfEigenvalueBound K F) (D : TerminalCoordData k Ω Ξ) (hD : D.IsTerminalData F) (ch : Multiplicative Ξ →* Ωˣ)
    (X : Fin D.algebroid.ρ → Ω) : D.tauSeminorm F X ≤ D.tauSeminorm F (characterActionByDegree ch D.degree X) := by
  classical
  have : CharZero k := hStd.1.1
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap k Ω).injective
  by_cases hX : X = 0
  · have : characterActionByDegree ch D.degree X = X := by funext j; simp [characterActionByDegree, hX]
    rw [this]
  set X' := characterActionByDegree ch D.degree X with hX'
  have hterm : ∀ j, X' j • D.algebroid.basisAnchor j = X j • D.algebroid.basisAnchor j := by
    intro j
    by_cases hj : D.degree j = 0
    · simp [hX', characterActionByDegree, hj, character_zero_eq_one]
    · simp [(hD.anchor_eq_zero_of_degree_ne_zero j hj).1]
  have hhat : D.algebroid.anchor X' = D.algebroid.anchor X := Finset.sum_congr rfl fun j _ => hterm j
  have habar : ∀ i, D.algebroid.boundaryCoeffApply X' i = D.algebroid.boundaryCoeffApply X i := by
    intro i
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : D.degree j = 0
    · simp [hX', characterActionByDegree, hj, character_zero_eq_one]
    · simp [(hD.anchor_eq_zero_of_degree_ne_zero j hj).2 i]
  have hhor : D.algebroid.horizontalOrder F X' = D.algebroid.horizontalOrder F X := by
    simp only [AlgebroidData.horizontalOrder, AlgebroidData.anchorOrderOnBase, hhat, habar]
  obtain ⟨t, hte, hP1, hP2, hDb⟩ := exists_levels_of_pieces_and_anchor hStd h9 h9b D hD X hX
  refine tau_le_of_hor_eq D X X' hhor (fun b => ?_) (fun b => ?_)
  ·
    have hBX : D.module₁.connMatrixAt X' = D.module₁.connMatrixAt X := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : D.degree j = 0
      · simp [hX', characterActionByDegree, hj, character_zero_eq_one]
      · simp [hD.connMatrix₁_eq_zero_of_degree_ne_zero j hj]
    have hs := turrittinDecomp_nabla_pieceBasis_sum D.decomp₁ hD.decomp₁_isTurrittin.nabla_pieceBasis b X'
    rw [hhat, hBX] at hs
    rw [hte]
    exact le_nu_twistFormApply_of_le_nu_trace hStd D.decomp₁ hD.decomp₁_isTurrittin b X'
      (le_nu_trace_stable_subspace_of_pieces D.decomp₁ hD.decomp₁_isTurrittin X t hP1 hDb (D.decomp₁.pieceBasis b) _ (linearIndependent_piece_basis D.decomp₁ hD.decomp₁_isTurrittin b) hs)
  ·
    let v : Fin D.module₂.rank → Ωˣ := fun l => ch (Multiplicative.ofAdd (D.degreeModule₂ l))
    let Vi : Matrix (Fin D.module₂.rank) (Fin D.module₂.rank) Ω := Matrix.diagonal fun l => ((v l)⁻¹ : Ωˣ)
    let V : Matrix (Fin D.module₂.rank) (Fin D.module₂.rank) Ω := Matrix.diagonal fun l => (v l : Ω)
    have hViV : Vi * V = 1 := by
      simp only [Vi, V, Matrix.diagonal_mul_diagonal, Units.inv_mul, Matrix.diagonal_one]
    have hderVi : entrywiseDeriv (D.algebroid.anchor X) Vi = 0 := by
      funext l l'
      by_cases h : l = l'
      · subst h
        simp only [entrywiseDeriv, Vi, Matrix.diagonal_apply_eq, Matrix.zero_apply, v, ← map_inv]
        exact derivation_character_eq_zero _ ch _
      · simp [entrywiseDeriv, Vi, Matrix.diagonal_apply_ne _ h]
    have hcomm : Vi * D.module₂.connMatrixAt X = D.module₂.connMatrixAt X' * Vi := by
      funext l l'
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
      simp only [AlgebroidModule.connMatrixAt, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hB : D.module₂.connMatrix j l l' = 0
      · simp [hB]
      have hdeg := hD.connMatrix₂_homogeneous j l l' hB
      have hu : ((ch (Multiplicative.ofAdd (D.degree j)) : Ωˣ) : Ω) * (((v l')⁻¹ : Ωˣ) : Ω) = (((v l)⁻¹ : Ωˣ) : Ω) := by
        rw [← Units.val_mul]
        congr 1
        simp only [v, hdeg, ofAdd_add, _root_.map_mul]
        group
      simp only [hX', characterActionByDegree]
      rw [← hu]; ring
    have hs := turrittinDecomp_nabla_pieceBasis_sum D.decomp₂ hD.decomp₂_isTurrittin.nabla_pieceBasis b X'
    rw [hhat] at hs
    have hEq : entrywiseDeriv (D.algebroid.anchor X) (D.decomp₂.pieceBasis b * Vi) + D.decomp₂.pieceBasis b * Vi * D.module₂.connMatrixAt X =
        (∑ j, X' j • D.decomp₂.pieceMatrix b j) * (D.decomp₂.pieceBasis b * Vi) := by
      rw [entrywiseDeriv_mul_leibniz, hderVi, Matrix.mul_zero, add_zero, Matrix.mul_assoc (D.decomp₂.pieceBasis b), hcomm,
        ← Matrix.mul_assoc, ← Matrix.add_mul, hs, Matrix.mul_assoc]
    have hLI : LinearIndependent Ω (D.decomp₂.pieceBasis b * Vi) := by
      refine Fintype.linearIndependent_iff.2 fun g hg => ?_
      have h1 : g ᵥ* (D.decomp₂.pieceBasis b * Vi) = 0 := by rw [Matrix.vecMul_eq_sum]; exact hg
      have h2 : g ᵥ* D.decomp₂.pieceBasis b = 0 := by
        have := congrArg (fun w => w ᵥ* V) h1
        simp only [Matrix.vecMul_vecMul, Matrix.mul_assoc, hViV, Matrix.mul_one, Matrix.zero_vecMul] at this
        exact this
      have h3 : ∑ i, g i • D.decomp₂.pieceBasis b i = 0 := by rw [← Matrix.vecMul_eq_sum]; exact h2
      exact Fintype.linearIndependent_iff.1 (linearIndependent_piece_basis D.decomp₂ hD.decomp₂_isTurrittin b) g h3
    rw [hte]
    exact le_nu_twistFormApply_of_le_nu_trace hStd D.decomp₂ hD.decomp₂_isTurrittin b X' (le_nu_trace_stable_subspace_of_pieces D.decomp₂ hD.decomp₂_isTurrittin X t hP2 hDb _ _ hLI hEq)

end Ch

section G

variable {K : IntermediateField k Ω} {σ : algClosureInCompletion K ≃ₐ[k] algClosureInCompletion K}

theorem symm_mem_decompositionGroup (hσ : σ ∈ decompositionGroup K) : σ.symm ∈ decompositionGroup K := by
  refine ⟨fun a ha => ?_, fun a => ?_⟩
  · have h := hσ.1 a ha
    calc σ.symm a = σ.symm (σ a) := by rw [h]
      _ = a := σ.symm_apply_apply a
  · have := hσ.2 (σ.symm a)
    rw [σ.apply_symm_apply] at this
    exact this.symm

theorem continuousExtensionMapsTo_symm {h h' : Ω} (H : ContinuousExtensionMapsTo K σ h h') : ContinuousExtensionMapsTo K σ.symm h' h := by
  intro ε hε
  obtain ⟨a, h1, h2⟩ := H ε hε
  exact ⟨σ a, h2, by rw [σ.symm_apply_apply]; exact h1⟩

theorem exists_continuousExtensionMapsTo_preimage (hS : IsStandardSetup K) (hσ : σ ∈ decompositionGroup K) (h' : Ω) : ∃ h, ContinuousExtensionMapsTo K σ h h' := by
  obtain ⟨y, hy⟩ := exists_continuousExtensionMapsTo_of_isStandardSetup hS (symm_mem_decompositionGroup hσ) h'
  have := continuousExtensionMapsTo_symm hy
  rw [AlgEquiv.symm_symm] at this
  exact ⟨y, this⟩

theorem nu_eq_of_continuousExtensionMapsTo (hσ : σ ∈ decompositionGroup K) {h h' : Ω} (H : ContinuousExtensionMapsTo K σ h h') : addVal h' = addVal h := by
  have hn := gmaps_norm hσ H
  by_cases h0 : h = 0
  · have : h' = 0 := by rw [h0, norm_zero] at hn; exact norm_eq_zero.1 hn
    rw [h0, this]
  · have h0' : h' ≠ 0 := by
      intro hz; rw [hz, norm_zero] at hn; exact h0 (norm_eq_zero.1 hn.symm)
    rw [nu_eq_addValReal h0, nu_eq_addValReal h0', addValReal, addValReal, hn]

theorem eq_zero_of_continuousExtensionMapsTo_zero (hσ : σ ∈ decompositionGroup K) {h : Ω} (H : ContinuousExtensionMapsTo K σ h 0) : h = 0 := by
  have := gmaps_norm hσ H
  rw [norm_zero] at this
  exact norm_eq_zero.1 this.symm

theorem continuousExtensionMapsTo_sub {h h' g g' : Ω} (H1 : ContinuousExtensionMapsTo K σ h h') (H2 : ContinuousExtensionMapsTo K σ g g') :
    ContinuousExtensionMapsTo K σ (h - g) (h' - g') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact gmaps_add H1 (gmaps_neg H2)

theorem continuousExtensionMapsTo_matrix_mul {m n p : Type} [Fintype n] {P P' : Matrix m n Ω} {Q Q' : Matrix n p Ω}
    (hP : ∀ i j, ContinuousExtensionMapsTo K σ (P i j) (P' i j)) (hQ : ∀ i j, ContinuousExtensionMapsTo K σ (Q i j) (Q' i j)) :
    ∀ i j, ContinuousExtensionMapsTo K σ ((P * Q) i j) ((P' * Q') i j) := fun i j => by
  simp only [Matrix.mul_apply]
  exact gmaps_sum _ fun l _ => gmaps_mul (hP i l) (hQ l j)

theorem continuousExtensionMapsTo_hat {A : AlgebroidData k Ω} (hanc : ∀ j, ∀ h h' : Ω, ContinuousExtensionMapsTo K σ h h' → ContinuousExtensionMapsTo K σ (A.basisAnchor j h) (A.basisAnchor j h'))
    {X X' : Fin A.ρ → Ω} (hXX : ∀ j, ContinuousExtensionMapsTo K σ (X j) (X' j)) {h h' : Ω} (H : ContinuousExtensionMapsTo K σ h h') :
    ContinuousExtensionMapsTo K σ (A.anchor X h) (A.anchor X' h') := by
  rw [anchor_apply_eq_sum, anchor_apply_eq_sum]
  exact gmaps_sum _ fun j _ => gmaps_mul (hXX j) (hanc j h h' H)

theorem trace_stable_subspace_transport_of_mem_decompositionGroup {F : MonomialFrame K} (hStd : IsStandardFramedSetup K F) (hσ : σ ∈ decompositionGroup K) {A : AlgebroidData k Ω} {M : AlgebroidModule A} (T : TurrittinDecomp M)
    (hT : T.IsTurrittin F) (hB : ∀ j l l', M.connMatrix j l l' ∈ completionIn K)
    (hanc : ∀ j, ∀ h h' : Ω, ContinuousExtensionMapsTo K σ h h' → ContinuousExtensionMapsTo K σ (A.basisAnchor j h) (A.basisAnchor j h'))
    (X X' : Fin A.ρ → Ω) (hXX : ∀ j, ContinuousExtensionMapsTo K σ (X j) (X' j)) (b : Fin T.numPieces) :
    ∃ (E'' : Matrix (Fin (T.pieceDim b)) (Fin M.rank) Ω) (A'' : Matrix (Fin (T.pieceDim b)) (Fin (T.pieceDim b)) Ω),
      LinearIndependent Ω E'' ∧ entrywiseDeriv (A.anchor X) E'' + E'' * M.connMatrixAt X = A'' * E'' ∧
      addVal A''.trace = addVal (∑ j, X' j • T.pieceMatrix b j).trace := by
  have hS : IsStandardSetup K := hStd.1
  have hL2 : HenselisationFixedFieldAveraging K := Curves.Local.Derivations.henselisationFixedFieldAveraging_of_std K F hStd
  obtain ⟨E'', hE''⟩ : ∃ E'' : Matrix (Fin (T.pieceDim b)) (Fin M.rank) Ω, ∀ i l, ContinuousExtensionMapsTo K σ (E'' i l) (T.pieceBasis b i l) :=
    ⟨fun i l => (exists_continuousExtensionMapsTo_preimage hS hσ (T.pieceBasis b i l)).choose, fun i l => (exists_continuousExtensionMapsTo_preimage hS hσ (T.pieceBasis b i l)).choose_spec⟩
  set Bm' := ∑ j, X' j • T.pieceMatrix b j with hBm'
  obtain ⟨A'', hA''⟩ : ∃ A'' : Matrix (Fin (T.pieceDim b)) (Fin (T.pieceDim b)) Ω, ∀ i l, ContinuousExtensionMapsTo K σ (A'' i l) (Bm' i l) :=
    ⟨fun i l => (exists_continuousExtensionMapsTo_preimage hS hσ (Bm' i l)).choose, fun i l => (exists_continuousExtensionMapsTo_preimage hS hσ (Bm' i l)).choose_spec⟩
  have hBX : ∀ m l, ContinuousExtensionMapsTo K σ (M.connMatrixAt X m l) (M.connMatrixAt X' m l) := fun m l => by
    simp only [AlgebroidModule.connMatrixAt, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact gmaps_sum _ fun j _ => gmaps_mul (hXX j) (gmaps_const hL2 hσ (hB j m l))
  have hs : entrywiseDeriv (A.anchor X') (T.pieceBasis b) + T.pieceBasis b * M.connMatrixAt X' = Bm' * T.pieceBasis b := turrittinDecomp_nabla_pieceBasis_sum T hT.nabla_pieceBasis b X'
  refine ⟨E'', A'', ?_, ?_, ?_⟩
  · refine Fintype.linearIndependent_iff.2 fun g hg => ?_
    obtain ⟨g', hg'⟩ : ∃ g' : Fin (T.pieceDim b) → Ω, ∀ i, ContinuousExtensionMapsTo K σ (g i) (g' i) :=
      ⟨fun i => (exists_continuousExtensionMapsTo_of_isStandardSetup hS hσ (g i)).choose, fun i => (exists_continuousExtensionMapsTo_of_isStandardSetup hS hσ (g i)).choose_spec⟩
    have h1 : ∀ l, ContinuousExtensionMapsTo K σ ((∑ i, g i • E'' i) l) ((∑ i, g' i • T.pieceBasis b i) l) := fun l => by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact gmaps_sum _ fun i _ => gmaps_mul (hg' i) (hE'' i l)
    have h2 : ∑ i, g' i • T.pieceBasis b i = 0 := by
      funext l
      have := h1 l
      rw [hg] at this
      have hn := gmaps_norm hσ this
      simp only [Pi.zero_apply, norm_zero] at hn
      exact norm_eq_zero.1 hn
    have h3 := Fintype.linearIndependent_iff.1 (linearIndependent_piece_basis T hT b) g' h2
    intro i
    have := hg' i
    rw [h3 i] at this
    exact eq_zero_of_continuousExtensionMapsTo_zero hσ this
  · ext i l
    have key : ContinuousExtensionMapsTo K σ ((entrywiseDeriv (A.anchor X) E'' + E'' * M.connMatrixAt X - A'' * E'') i l)
        ((entrywiseDeriv (A.anchor X') (T.pieceBasis b) + T.pieceBasis b * M.connMatrixAt X' - Bm' * T.pieceBasis b) i l) := by
      simp only [Matrix.sub_apply, Matrix.add_apply]
      exact continuousExtensionMapsTo_sub (gmaps_add (continuousExtensionMapsTo_hat hanc hXX (hE'' i l)) (continuousExtensionMapsTo_matrix_mul hE'' hBX i l))
        (continuousExtensionMapsTo_matrix_mul hA'' hE'' i l)
    rw [hs, sub_self, Matrix.zero_apply] at key
    have := eq_zero_of_continuousExtensionMapsTo_zero hσ key
    rw [Matrix.sub_apply] at this
    exact sub_eq_zero.1 this
  · have : ContinuousExtensionMapsTo K σ A''.trace Bm'.trace := by
      simp only [Matrix.trace, Matrix.diag]
      exact gmaps_sum _ fun i _ => hA'' i i
    exact (nu_eq_of_continuousExtensionMapsTo hσ this).symm

theorem tau_le_of_isCoeffwiseGaloisImage {F : MonomialFrame K} (hStd : IsStandardFramedSetup K F) (h9 : ScaledCompanionBasisIsBasis K F) (h9b : LinearConnBasisOfEigenvalueBound K F) {Ξ : Type}
    [AddCommGroup Ξ] [Fintype Ξ] (D : TerminalCoordData k Ω Ξ) (hD : D.IsTerminalData F) (hσ : σ ∈ decompositionGroup K)
    (X X' : Fin D.algebroid.ρ → Ω) (hXX : IsCoeffwiseGaloisImage K σ X X') : D.tauSeminorm F X ≤ D.tauSeminorm F X' := by
  by_cases hX : X = 0
  · have hX' : X' = 0 := funext fun j => by
      have := hXX j
      rw [hX] at this
      exact (continuousExtensionMapsTo_right_unique_of_mem_gdec hσ continuousExtensionMapsTo_zero_zero this).symm
    rw [hX, hX']
  have hL2 : HenselisationFixedFieldAveraging K := Curves.Local.Derivations.henselisationFixedFieldAveraging_of_std K F hStd
  have hF : F.IsMonomialFrame := hStd.2
  have hanc := fun j => hD.anchor_commutes_galois j σ hσ
  have hx : ∀ l, ContinuousExtensionMapsTo K σ (D.algebroid.anchor X (F.valueCoord l) / F.valueCoord l) (D.algebroid.anchor X' (F.valueCoord l) / F.valueCoord l) := fun l => by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact gmaps_mul (continuousExtensionMapsTo_hat hanc hXX (gmaps_const hL2 hσ (subset_closure (hF.valueCoord_mem l))))
      (gmaps_const hL2 hσ (subset_closure (K.inv_mem (hF.valueCoord_mem l))))
  have ht : ∀ l, ContinuousExtensionMapsTo K σ (D.algebroid.anchor X (F.residueCoord l)) (D.algebroid.anchor X' (F.residueCoord l)) := fun l =>
    continuousExtensionMapsTo_hat hanc hXX (gmaps_const hL2 hσ (subset_closure (hF.residueCoord_mem l)))
  have hab : ∀ i, ContinuousExtensionMapsTo K σ (D.algebroid.boundaryCoeffApply X i) (D.algebroid.boundaryCoeffApply X' i) := fun i => by
    simp only [AlgebroidData.boundaryCoeffApply]
    exact gmaps_sum _ fun j _ => gmaps_mul (hXX j) (gmaps_const hL2 hσ (hD.boundaryCoeff_mem_khat j i))
  have hhor : D.algebroid.horizontalOrder F X' = D.algebroid.horizontalOrder F X := by
    simp only [AlgebroidData.horizontalOrder, anchorOrderOnBase_eq_min_iInf hStd, fun l => nu_eq_of_continuousExtensionMapsTo hσ (hx l), fun l => nu_eq_of_continuousExtensionMapsTo hσ (ht l),
      fun i => nu_eq_of_continuousExtensionMapsTo hσ (hab i)]
  obtain ⟨t, hte, hP1, hP2, hDb⟩ := exists_levels_of_pieces_and_anchor hStd h9 h9b D hD X hX
  refine tau_le_of_hor_eq D X X' hhor (fun b => ?_) (fun b => ?_)
  · obtain ⟨E'', A'', hLI, hEq, htr⟩ := trace_stable_subspace_transport_of_mem_decompositionGroup hStd hσ D.decomp₁ hD.decomp₁_isTurrittin hD.connMatrix₁_mem_khat hanc X X' hXX b
    rw [hte]
    exact le_nu_twistFormApply_of_le_nu_trace hStd D.decomp₁ hD.decomp₁_isTurrittin b X' (by rw [← htr]; exact le_nu_trace_stable_subspace_of_pieces D.decomp₁ hD.decomp₁_isTurrittin X t hP1 hDb E'' A'' hLI hEq)
  · obtain ⟨E'', A'', hLI, hEq, htr⟩ := trace_stable_subspace_transport_of_mem_decompositionGroup hStd hσ D.decomp₂ hD.decomp₂_isTurrittin hD.connMatrix₂_mem_khat hanc X X' hXX b
    rw [hte]
    exact le_nu_twistFormApply_of_le_nu_trace hStd D.decomp₂ hD.decomp₂_isTurrittin b X' (by rw [← htr]; exact le_nu_trace_stable_subspace_of_pieces D.decomp₂ hD.decomp₂_isTurrittin X t hP2 hDb E'' A'' hLI hEq)

end G

theorem tau_invariant_of_valuation_bounds (K : IntermediateField k Ω) (F : MonomialFrame K) (h9 : ScaledCompanionBasisIsBasis K F) (h9b : LinearConnBasisOfEigenvalueBound K F) :
    DerivNormInvariant K F := by
  intro hStd Ξ _ _ D hD
  refine ⟨fun σ hσ X X' hXX => le_antisymm ?_ (tau_le_of_isCoeffwiseGaloisImage hStd h9 h9b D hD hσ X X' hXX), fun ch X => le_antisymm ?_
    (tau_le_tau_characterActionByDegree hStd h9 h9b D hD ch X)⟩
  · exact tau_le_of_isCoeffwiseGaloisImage hStd h9 h9b D hD (symm_mem_decompositionGroup hσ) X' X (fun j => continuousExtensionMapsTo_symm (hXX j))
  · have e : characterActionByDegree ch⁻¹ D.degree (characterActionByDegree ch D.degree X) = X := by
      funext j; simp [characterActionByDegree]
    calc D.tauSeminorm F (characterActionByDegree ch D.degree X) ≤ D.tauSeminorm F (characterActionByDegree ch⁻¹ D.degree (characterActionByDegree ch D.degree X)) :=
          tau_le_tau_characterActionByDegree hStd h9 h9b D hD ch⁻¹ _
      _ = D.tauSeminorm F X := by rw [e]

end Foliation.AllRanks.Local.TerminalCase
