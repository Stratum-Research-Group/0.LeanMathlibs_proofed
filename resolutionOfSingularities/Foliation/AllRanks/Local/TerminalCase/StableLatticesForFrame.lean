import Foliation.AllRanks.Local.TerminalCase.IntegralConnectionMatrices
import Foliation.Curves.Local.ThickTowers.GaloisActionCompletion

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open Curves.Local.Derivations Curves.Local.ThickTowers Local.Statement Splitting Statement TerminalCase Matrix Finset

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem hat_apply_eq_sum_anc (A : AlgebroidData k Ω) (X : Fin A.ρ → Ω) (h : Ω) : A.anchor X h = ∑ j, X j * A.basisAnchor j h := by
  show (Derivation.coeFnAddMonoidHom (∑ j, X j • A.basisAnchor j)) h = _
  rw [map_sum, Finset.sum_apply]; rfl

theorem sum_brk_mul_of_structureConstants (A : AlgebroidData k Ω) (f : Fin A.ρ → Ω) (g : Fin A.ρ → Fin A.ρ → Ω)
    (hf : ∀ a b, ∑ m, A.structConst a b m * f m = A.basisAnchor a (f b) - A.basisAnchor b (f a) + g a b) (X Y : Fin A.ρ → Ω) :
    ∑ m, A.bracket X Y m * f m = A.anchor X (∑ m, Y m * f m) - A.anchor Y (∑ m, X m * f m) +
      ∑ a, ∑ b, X a * Y b * g a b := by
  have hL : ∀ (Z W : Fin A.ρ → Ω), A.anchor Z (∑ m, W m * f m) =
      ∑ m, A.anchor Z (W m) * f m + ∑ a, ∑ m, Z a * W m * A.basisAnchor a (f m) := by
    intro Z W
    rw [map_sum]
    simp only [Derivation.leibniz, smul_eq_mul, hat_apply_eq_sum_anc, Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun a _ => by ring
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m _ => by ring
  rw [hL, hL]
  simp only [AlgebroidData.bracket, _root_.add_mul, _root_.sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : ∑ m, (∑ a, ∑ b, X a * Y b * A.structConst a b m) * f m =
      ∑ a, ∑ b, X a * Y b * (A.basisAnchor a (f b) - A.basisAnchor b (f a) + g a b) := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← hf a b, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  rw [h1]
  simp only [_root_.mul_add, _root_.mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h2 : ∑ a, ∑ b, X a * Y b * A.basisAnchor b (f a) = ∑ a, ∑ m, Y a * X m * A.basisAnchor a (f m) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m _ => ?_
    ring
  rw [h2]
  ring

theorem hat_brk_eq_lie {A : AlgebroidData k Ω} (hA : A.IsLieRinehart) (X Y : Fin A.ρ → Ω) :
    A.anchor (A.bracket X Y) = ⁅A.anchor X, A.anchor Y⁆ := by
  ext h
  have hf : ∀ a b, ∑ m, A.structConst a b m * A.basisAnchor m h = A.basisAnchor a (A.basisAnchor b h) - A.basisAnchor b (A.basisAnchor a h) + 0 := by
    intro a b
    have e := congrArg (fun D : Derivation k Ω Ω => D h) (hA.basisAnchor_bracket a b)
    simp only [Derivation.commutator_apply] at e
    rw [add_zero, e]
    show _ = (Derivation.coeFnAddMonoidHom (∑ m, A.structConst a b m • A.basisAnchor m)) h
    rw [map_sum, Finset.sum_apply]; rfl
  have := sum_brk_mul_of_structureConstants A (fun m => A.basisAnchor m h) (fun _ _ => 0) hf X Y
  rw [Derivation.commutator_apply, hat_apply_eq_sum_anc, hat_apply_eq_sum_anc A Y, hat_apply_eq_sum_anc A X h]
  simpa using this

theorem hat_sum_smul (A : AlgebroidData k Ω) {n : ℕ} (c : Fin n → Ω) (P : Fin n → Fin A.ρ → Ω) :
    A.anchor (∑ l, c l • P l) = ∑ l, c l • A.anchor (P l) := by
  ext h
  rw [hat_apply_eq_sum_anc]
  show _ = (Derivation.coeFnAddMonoidHom (∑ l, c l • A.anchor (P l))) h
  rw [map_sum, Finset.sum_apply]
  show _ = ∑ l, c l * A.anchor (P l) h
  simp only [hat_apply_eq_sum_anc, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem hat_smul (A : AlgebroidData k Ω) (c : Ω) (X : Fin A.ρ → Ω) : A.anchor (c • X) = c • A.anchor X := by
  ext h
  rw [hat_apply_eq_sum_anc]
  show _ = c * A.anchor X h
  rw [hat_apply_eq_sum_anc, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem connMatrixAt_apply {A : AlgebroidData k Ω} (N : AlgebroidModule A) (X : Fin A.ρ → Ω) (l l' : Fin N.rank) :
    N.connMatrixAt X l l' = ∑ m, X m * N.connMatrix m l l' := by
  simp [AlgebroidModule.connMatrixAt, Matrix.sum_apply]

theorem connMatrixAt_sum_smul {A : AlgebroidData k Ω} (N : AlgebroidModule A) {n : ℕ} (c : Fin n → Ω) (P : Fin n → Fin A.ρ → Ω) :
    N.connMatrixAt (∑ l, c l • P l) = ∑ l, c l • N.connMatrixAt (P l) := by
  ext i j
  simp only [connMatrixAt_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.smul_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem connMatrixAt_mul_connMatrixAt {A : AlgebroidData k Ω} (N : AlgebroidModule A) (Z W : Fin A.ρ → Ω) :
    N.connMatrixAt W * N.connMatrixAt Z = ∑ a, ∑ b, (Z a * W b) • (N.connMatrix b * N.connMatrix a) := by
  unfold AlgebroidModule.connMatrixAt
  rw [Finset.sum_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]

theorem curvature_connMatrixAt_of_flat {A : AlgebroidData k Ω} (hA : A.IsLieRinehart) (N : AlgebroidModule A) (hN : N.IsFlat) (X Y : Fin A.ρ → Ω) :
    entrywiseDeriv (A.anchor X) (N.connMatrixAt Y) - entrywiseDeriv (A.anchor Y) (N.connMatrixAt X) + N.connMatrixAt Y * N.connMatrixAt X - N.connMatrixAt X * N.connMatrixAt Y =
      N.connMatrixAt (A.bracket X Y) := by
  ext l l'
  have hf : ∀ a b, ∑ m, A.structConst a b m * N.connMatrix m l l' =
      A.basisAnchor a (N.connMatrix b l l') - A.basisAnchor b (N.connMatrix a l l') + (N.connMatrix b * N.connMatrix a - N.connMatrix a * N.connMatrix b) l l' := by
    intro a b
    have e := congrFun (congrFun (hN a b) l) l'
    simp only [Matrix.add_apply, Matrix.sub_apply, entrywiseDeriv, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul] at e
    rw [← e, Matrix.sub_apply]; ring
  have main := sum_brk_mul_of_structureConstants A (fun m => N.connMatrix m l l') (fun a b => (N.connMatrix b * N.connMatrix a - N.connMatrix a * N.connMatrix b) l l') hf X Y
  rw [connMatrixAt_mul_connMatrixAt, connMatrixAt_mul_connMatrixAt]
  simp only [Matrix.add_apply, Matrix.sub_apply, entrywiseDeriv, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [connMatrixAt_apply, connMatrixAt_apply, connMatrixAt_apply, main]
  have hswap : ∑ a, ∑ b, Y a * X b * (N.connMatrix b * N.connMatrix a) l l' = ∑ a, ∑ b, X a * Y b * (N.connMatrix a * N.connMatrix b) l l' := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hswap]
  simp only [Matrix.sub_apply, _root_.mul_sub, Finset.sum_sub_distrib]
  ring

variable {K : IntermediateField k Ω} {F : MonomialFrame K}

theorem continuousExtensionMapsTo_self_of_mem {σ : algClosureInCompletion K ≃ₐ[k] algClosureInCompletion K} (hσ : σ ∈ decompositionGroup K) {c : Ω} (hc : c ∈ K) : ContinuousExtensionMapsTo K σ c c := by
  intro ε hε
  refine ⟨⟨c, Curves.Local.Derivations.le_relAlgClosure K hc⟩, by simpa using hε, ?_⟩
  rw [hσ.1 ⟨c, Curves.Local.Derivations.le_relAlgClosure K hc⟩ hc]
  simpa using hε

theorem entrywiseDeriv_hat (A : AlgebroidData k Ω) (X : Fin A.ρ → Ω) {m n : Type} (M : Matrix m n Ω) :
    entrywiseDeriv (A.anchor X) M = ∑ j, X j • entrywiseDeriv (A.basisAnchor j) M := by
  ext i l
  simp [entrywiseDeriv, hat_apply_eq_sum_anc, Matrix.sum_apply]

theorem isIntegralMatrix_blockDiagonal' {ι : Type} [DecidableEq ι] {d : ι → Type} (M : (a : ι) → Matrix (d a) (d a) Ω)
    (hM : ∀ a, IsIntegralMatrix (M a)) : IsIntegralMatrix (Matrix.blockDiagonal' M) := by
  rintro ⟨a, i⟩ ⟨b, j⟩
  by_cases h : a = b
  · subst h; rw [Matrix.blockDiagonal'_apply_eq]; exact hM a i j
  · rw [Matrix.blockDiagonal'_apply_ne _ _ _ h, norm_zero]; exact zero_le_one

theorem entrywiseDeriv_blockDiagonal' (D : Derivation k Ω Ω) {ι : Type} [DecidableEq ι] {d : ι → Type}
    (M : (a : ι) → Matrix (d a) (d a) Ω) :
    entrywiseDeriv D (Matrix.blockDiagonal' M) = Matrix.blockDiagonal' (fun a => entrywiseDeriv D (M a)) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  by_cases h : a = b
  · subst h; simp only [entrywiseDeriv, Matrix.blockDiagonal'_apply_eq]
  · simp only [entrywiseDeriv, Matrix.blockDiagonal'_apply_ne _ _ _ h, _root_.map_zero]

theorem exists_integralBasis_of_turrittinDecomp {A : AlgebroidData k Ω} {M : AlgebroidModule A} (T : TurrittinDecomp M) (hT : T.IsTurrittin F) (X : Fin A.ρ → Ω)
    (Pa : (a : Fin T.numPieces) → Matrix (Fin (T.pieceDim a)) (Fin (T.pieceDim a)) Ω) (hPa : ∀ a, IsUnit (Pa a).det)
    (hG : ∀ a, IsIntegralMatrix (Statement.gaugeTransform (A.anchor X) (∑ j, X j • T.pieceMatrix a j) (Pa a))) :
    ∃ P : Matrix (Fin M.rank) (Fin M.rank) Ω, IsUnit P.det ∧ IsIntegralMatrix (Statement.gaugeTransform (A.anchor X) (M.connMatrixAt X) P) := by
  classical
  let E' : Matrix (Σ a : Fin T.numPieces, Fin (T.pieceDim a)) (Fin M.rank) Ω := fun p => T.pieceBasis p.1 p.2
  have hcard : Fintype.card (Σ a : Fin T.numPieces, Fin (T.pieceDim a)) = M.rank := by
    let b := Module.Basis.mk hT.linearIndependent (by rw [hT.span_eq_top])
    rw [← Module.finrank_eq_card_basis b, Module.finrank_fin_fun]
  let e : (Σ a : Fin T.numPieces, Fin (T.pieceDim a)) ≃ Fin M.rank := Fintype.equivFinOfCardEq hcard
  set D := A.anchor X
  set C := M.connMatrixAt X
  let BdA : (a : Fin T.numPieces) → Matrix (Fin (T.pieceDim a)) (Fin (T.pieceDim a)) Ω := fun a => ∑ j, X j • T.pieceMatrix a j
  let U := Matrix.blockDiagonal' Pa
  let G := Matrix.blockDiagonal' (fun a => Statement.gaugeTransform D (BdA a) (Pa a))
  have hsub : ∀ a, entrywiseDeriv D (T.pieceBasis a) + T.pieceBasis a * C = BdA a * T.pieceBasis a := by
    intro a
    rw [entrywiseDeriv_hat]
    have e1 : T.pieceBasis a * C = ∑ j, X j • (T.pieceBasis a * M.connMatrix j) := by
      simp only [C, AlgebroidModule.connMatrixAt, Matrix.mul_sum, Matrix.mul_smul]
    have e2 : BdA a * T.pieceBasis a = ∑ j, X j • (T.pieceMatrix a j * T.pieceBasis a) := by
      simp only [BdA]
      rw [Matrix.sum_mul]
      simp only [Matrix.smul_mul]
    rw [e1, e2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [← smul_add, hT.nabla_pieceBasis a j]
  have hE' : entrywiseDeriv D E' + E' * C = Matrix.blockDiagonal' BdA * E' := by
    ext ⟨a, i⟩ l
    have h := congrFun (congrFun (hsub a) i) l
    have hL : (entrywiseDeriv D E' + E' * C) ⟨a, i⟩ l = (entrywiseDeriv D (T.pieceBasis a) + T.pieceBasis a * C) i l := rfl
    rw [hL, h]
    conv_rhs => rw [Matrix.mul_apply]
    rw [Fintype.sum_sigma, Finset.sum_eq_single a]
    · simp only [Matrix.blockDiagonal'_apply_eq]
      rfl
    · intro b _ hb
      exact Finset.sum_eq_zero fun i' _ => by
        rw [Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hb), MulZeroClass.zero_mul]
    · intro h'; exact absurd (Finset.mem_univ a) h'
  have hGU : G * U = entrywiseDeriv D U + U * Matrix.blockDiagonal' BdA := by
    show Matrix.blockDiagonal' (fun a => Statement.gaugeTransform D (BdA a) (Pa a)) * Matrix.blockDiagonal' Pa =
      entrywiseDeriv D (Matrix.blockDiagonal' Pa) + Matrix.blockDiagonal' Pa * Matrix.blockDiagonal' BdA
    rw [← Matrix.blockDiagonal'_mul, entrywiseDeriv_blockDiagonal', ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_add]
    congr 1; funext a
    simp only [Pi.add_apply]
    unfold Statement.gaugeTransform
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hPa a), Matrix.mul_one]
  have key : entrywiseDeriv D (U * E') + U * E' * C = G * (U * E') := by
    rw [entrywiseDeriv_mul_leibniz, Matrix.mul_assoc U E' C, add_assoc, ← Matrix.mul_add, hE',
      ← Matrix.mul_assoc, ← Matrix.add_mul, ← hGU, Matrix.mul_assoc]
  let P : Matrix (Fin M.rank) (Fin M.rank) Ω := (U * E').submatrix e.symm id
  have hP1 : entrywiseDeriv D P + P * C = G.submatrix e.symm e.symm * P := by
    have e3 : entrywiseDeriv D P + P * C = (entrywiseDeriv D (U * E') + U * E' * C).submatrix e.symm id := by
      ext i l; rfl
    rw [e3, key]
    exact (Matrix.submatrix_mul_equiv G (U * E') e.symm e.symm id).symm
  have hPu : IsUnit P.det := by
    have eP : P = U.submatrix e.symm e.symm * E'.submatrix e.symm id :=
      (Matrix.submatrix_mul_equiv U E' e.symm e.symm id).symm ▸ rfl
    have hU : IsUnit U.det := by
      have h1 : Matrix.blockDiagonal' (fun a => (Pa a)⁻¹) * U = 1 := by
        show Matrix.blockDiagonal' (fun a => (Pa a)⁻¹) * Matrix.blockDiagonal' Pa = 1
        rw [← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_one]
        congr 1; funext a
        exact Matrix.nonsing_inv_mul _ (hPa a)
      have h2 := congrArg Matrix.det h1
      rw [Matrix.det_mul, Matrix.det_one] at h2
      exact isUnit_iff_ne_zero.2 fun h0 => by rw [h0, MulZeroClass.mul_zero] at h2; exact zero_ne_one h2
    rw [eP, Matrix.det_mul, Matrix.det_submatrix_equiv_self]
    refine IsUnit.mul hU ?_
    rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.linearIndependent_rows_iff_isUnit]
    exact hT.linearIndependent.comp _ e.symm.injective
  refine ⟨P, hPu, ?_⟩
  have hg : Statement.gaugeTransform D C P = G.submatrix e.symm e.symm := by
    unfold Statement.gaugeTransform
    rw [hP1, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hPu, Matrix.mul_one]
  rw [hg]
  intro i j
  exact isIntegralMatrix_blockDiagonal' _ hG (e.symm i) (e.symm j)

theorem khat_mul_mem {a b : Ω} (ha : a ∈ completionIn K) (hb : b ∈ completionIn K) : a * b ∈ completionIn K :=
  (K.toSubfield.topologicalClosure).mul_mem ha hb

theorem khat_sum_mem {ι : Type*} (s : Finset ι) {f : ι → Ω} (h : ∀ i ∈ s, f i ∈ completionIn K) :
    ∑ i ∈ s, f i ∈ completionIn K := by
  show _ ∈ K.toSubfield.topologicalClosure
  exact sum_mem h

theorem norm_le_one_of_nu_nonneg {a : Ω} (h : (0 : EReal) ≤ addVal a) : ‖a‖ ≤ 1 := by
  have := (coe_le_nu_iff_norm_le (a := a) (c := 0)).1 (by simpa using h)
  simpa using this

theorem row_ne_zero_of_isUnit_det {n : ℕ} {P : Matrix (Fin n) (Fin n) Ω} (hP : IsUnit P.det) (j : Fin n) : P j ≠ 0 := by
  intro h
  have : P.det = 0 := Matrix.det_eq_zero_of_row_eq_zero j (fun l => by rw [h]; rfl)
  exact hP.ne_zero this

section Main
variable {Ξ : Type} [AddCommGroup Ξ]

theorem xpow_smul_frameAnchor_eq_scaledFrameAnchor (D : TerminalCoordData k Ω Ξ) (fr : TerminalFrame D) (j : Fin D.algebroid.ρ) :
    F.valuePow (fr.frameExponent j) • fr.frameAnchor j = fr.scaledFrameAnchor F j := by
  unfold TerminalFrame.scaledFrameAnchor TerminalFrame.frameAnchor TerminalFrame.scaledFrameMatrix
  rw [hat_smul]

theorem exists_stableLattice_of_module [DecidableEq Ξ] (hstd : IsStandardFramedSetup K F) (hLL : ExistsStableLatticeForFlatConnection K F) (hDL : StableLatticeHasHomogeneousBasis K F)
    (D : TerminalCoordData k Ω Ξ) (hD : D.IsTerminalData F) (fr : TerminalFrame D) (hfr : fr.IsTerminalFrame F)
    (hphi : ∀ j, 0 ≤ derivationOrder (fr.scaledFrameAnchor F j))
    (c : Fin D.algebroid.ρ → Fin D.algebroid.ρ → Fin D.algebroid.ρ → Ω) (hc : ∀ i j l, ‖c i j l‖ ≤ 1)
    (hbr : ∀ i j, D.algebroid.bracket (fr.scaledFrameMatrix F i) (fr.scaledFrameMatrix F j) = ∑ l, c i j l • fr.scaledFrameMatrix F l)
    (N : AlgebroidModule D.algebroid) (hN : N.IsFlat) (hNK : ∀ j l l', N.connMatrix j l l' ∈ completionIn K) (degM : Fin N.rank → Ξ)
    (hNdeg : ∀ j l l', N.connMatrixAt (fr.scaledFrameMatrix F j) l l' ≠ 0 → degM l' = degM l + fr.frameDegree j)
    (hbas : ∀ j, ∃ P : Matrix (Fin N.rank) (Fin N.rank) Ω, IsUnit P.det ∧
      IsIntegralMatrix (Statement.gaugeTransform (fr.scaledFrameAnchor F j) (N.connMatrixAt (fr.scaledFrameMatrix F j)) P)) :
    ∃ (P T : Matrix (Fin N.rank) (Fin N.rank) Ω) (lam : Fin N.rank → ℝ), IsUnit P.det ∧ IsGaloisStableLattice K P ∧ IsGradedLattice degM P ∧
      (∀ j, IsIntegralMatrix (Statement.gaugeTransform (fr.scaledFrameAnchor F j) (N.connMatrixAt (fr.scaledFrameMatrix F j)) P)) ∧ (∀ i l, T i l ∈ henselizationField K) ∧
      (∀ i, ∃ χ : Ξ, ∀ l, degM l ≠ χ → T i l = 0) ∧ (∀ i, lam i ∈ divisibleValueGroup K) ∧
      SameRowLattice P (monomialDiagonal F lam * T) := by
  have hF := hstd.2
  have hs : ∀ j, F.valuePow (fr.frameExponent j) • fr.frameAnchor j = fr.scaledFrameAnchor F j := fun j => xpow_smul_frameAnchor_eq_scaledFrameAnchor D fr j
  have h1 : ∀ j, fr.frameExponent j ∈ divisibleValueGroup K ∧ fr.frameAnchor j ∈ Curves.Local.Derivations.boundedDerivations k Ω ∧ 0 ≤ derivationOrder (F.valuePow (fr.frameExponent j) • fr.frameAnchor j) ∧
      (fr.frameDegree j ≠ 0 → fr.frameAnchor j = 0) := by
    intro j
    refine ⟨hfr.frameExponent_mem_divisibleValueGroup j, ?_, by rw [hs j]; exact hphi j, fun hne => ?_⟩
    · unfold TerminalFrame.frameAnchor AlgebroidData.anchor
      exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hD.isAlgebroid.basisAnchor_mem l)
    · unfold TerminalFrame.frameAnchor AlgebroidData.anchor
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases h : fr.frameMatrix j l = 0
      · rw [h, zero_smul]
      · have hdl := hfr.frameMatrix_homogeneous j l h
        rw [(hD.anchor_eq_zero_of_degree_ne_zero l (by rw [hdl]; exact hne)).1, smul_zero]
  have h2 : ∀ j, ∀ σ ∈ decompositionGroup K, ∀ h h' : Ω, ContinuousExtensionMapsTo K σ h h' → ContinuousExtensionMapsTo K σ (fr.frameAnchor j h) (fr.frameAnchor j h') := by
    intro j σ hσ h h' hh
    rw [show fr.frameAnchor j = D.algebroid.anchor (fr.frameMatrix j) from rfl, hat_apply_eq_sum_anc, hat_apply_eq_sum_anc]
    exact gmaps_sum _ fun l _ => gmaps_mul (continuousExtensionMapsTo_self_of_mem hσ (hfr.frameMatrix_mem_field j l)) (hD.anchor_commutes_galois l σ hσ h h' hh)
  have h4 : ∀ i j, ⁅F.valuePow (fr.frameExponent i) • fr.frameAnchor i, F.valuePow (fr.frameExponent j) • fr.frameAnchor j⁆ =
      ∑ l, c i j l • (F.valuePow (fr.frameExponent l) • fr.frameAnchor l) := by
    intro i j
    simp only [hs]
    unfold TerminalFrame.scaledFrameAnchor
    rw [← hat_brk_eq_lie hD.isAlgebroid, hbr i j]
    exact hat_sum_smul D.algebroid (c i j) (fr.scaledFrameMatrix F)
  have h5 : ∀ i j, entrywiseDeriv (F.valuePow (fr.frameExponent i) • fr.frameAnchor i) (N.connMatrixAt (fr.scaledFrameMatrix F j)) -
      entrywiseDeriv (F.valuePow (fr.frameExponent j) • fr.frameAnchor j) (N.connMatrixAt (fr.scaledFrameMatrix F i)) + N.connMatrixAt (fr.scaledFrameMatrix F j) * N.connMatrixAt (fr.scaledFrameMatrix F i) -
      N.connMatrixAt (fr.scaledFrameMatrix F i) * N.connMatrixAt (fr.scaledFrameMatrix F j) = ∑ l, c i j l • N.connMatrixAt (fr.scaledFrameMatrix F l) := by
    intro i j
    simp only [hs]
    unfold TerminalFrame.scaledFrameAnchor
    rw [curvature_connMatrixAt_of_flat hD.isAlgebroid N hN, hbr i j]
    exact connMatrixAt_sum_smul N (c i j) (fr.scaledFrameMatrix F)
  have h6 : ∀ j l l', F.valuePow (-(fr.frameExponent j)) * N.connMatrixAt (fr.scaledFrameMatrix F j) l l' ∈ completionIn K := by
    intro j l l'
    rw [connMatrixAt_apply, Finset.mul_sum]
    refine khat_sum_mem _ fun m _ => ?_
    have e : F.valuePow (-(fr.frameExponent j)) * (fr.scaledFrameMatrix F j m * N.connMatrix m l l') = fr.frameMatrix j m * N.connMatrix m l l' := by
      show F.valuePow (-(fr.frameExponent j)) * ((F.valuePow (fr.frameExponent j) • fr.frameMatrix j) m * N.connMatrix m l l') = _
      rw [Pi.smul_apply, smul_eq_mul, xpow_neg hF (hfr.frameExponent_mem_divisibleValueGroup j)]
      have := hF.valuePow_ne_zero _ (hfr.frameExponent_mem_divisibleValueGroup j)
      field_simp
    rw [e]
    exact khat_mul_mem (subset_closure (hfr.frameMatrix_mem_field j m)) (hNK m l l')
  have h7 : ∀ j l l', degM l' ≠ degM l + fr.frameDegree j → N.connMatrixAt (fr.scaledFrameMatrix F j) l l' = 0 := by
    intro j l l' hne
    by_contra h
    exact hne (hNdeg j l l' h)
  have h8 : ∀ j, ∃ T : Matrix (Fin N.rank) (Fin N.rank) Ω, IsUnit T.det ∧
      IsIntegralMatrix (Statement.gaugeTransform (F.valuePow (fr.frameExponent j) • fr.frameAnchor j) (N.connMatrixAt (fr.scaledFrameMatrix F j)) T) := by
    intro j; rw [hs j]; exact hbas j
  obtain ⟨P, hPu, hPG, hPgr, hPnab⟩ := hLL hstd D.algebroid.ρ N.rank Ξ degM fr.frameDegree fr.frameExponent fr.frameAnchor c
    (fun j => N.connMatrixAt (fr.scaledFrameMatrix F j)) h1 h2 hc h4 h5 h6 h7 h8
  obtain ⟨T, lam, hTu, hTK, hTrow, hlam, hi1, hi2⟩ := hDL hstd N.rank Ξ degM P hPu hPG hPgr
  refine ⟨P, T, lam, hPu, hPG, hPgr, fun j => ?_, hTK, hTrow, hlam, ⟨?_, hi1, hi2⟩⟩
  · have := hPnab j
    rwa [hs j] at this
  · rw [Matrix.det_mul]; exact (isUnit_det_monomialDiagonal hF lam hlam).mul hTu

theorem stableLatticesWithHomogeneousBases (K : IntermediateField k Ω) (F : MonomialFrame K) (hL5 : LatticeBasisIntegral K F) (hL2 : ConnectionBasisBoundedByNorm K F)
    (hLL : ExistsStableLatticeForFlatConnection K F) (hDL : StableLatticeHasHomogeneousBasis K F) : StableLatticesExist K F := by
  intro hstd Ξ _ _ _ D hD fr hfr
  obtain ⟨hi, c, hc, hbr⟩ := hL5 hstd Ξ D hD (fr.scaledFrameMatrix F) hfr.scaledFrameMatrix_isLatticeBasis
  have hphi : ∀ j, 0 ≤ derivationOrder (fr.scaledFrameAnchor F j) := fun j => (hi j).2.1
  have hL2j : ∀ j, _ := fun j => hL2 hstd Ξ D hD (fr.scaledFrameMatrix F j) (row_ne_zero_of_isUnit_det hfr.scaledFrameMatrix_isLatticeBasis.1 j)
  have hbas1 : ∀ j, ∃ P : Matrix (Fin D.module₁.rank) (Fin D.module₁.rank) Ω, IsUnit P.det ∧
      IsIntegralMatrix (Statement.gaugeTransform (fr.scaledFrameAnchor F j) (D.module₁.connMatrixAt (fr.scaledFrameMatrix F j)) P) := by
    intro j
    obtain ⟨h1, -⟩ := hL2j j
    choose Pa hPa hGa using h1
    exact exists_integralBasis_of_turrittinDecomp D.decomp₁ hD.decomp₁_isTurrittin (fr.scaledFrameMatrix F j) Pa hPa fun a i l =>
      norm_le_one_of_nu_nonneg (by have := hGa a i l; rwa [(hi j).1] at this)
  have hbas2 : ∀ j, ∃ P : Matrix (Fin D.module₂.rank) (Fin D.module₂.rank) Ω, IsUnit P.det ∧
      IsIntegralMatrix (Statement.gaugeTransform (fr.scaledFrameAnchor F j) (D.module₂.connMatrixAt (fr.scaledFrameMatrix F j)) P) := by
    intro j
    obtain ⟨-, h2⟩ := hL2j j
    choose Pa hPa hGa using h2
    exact exists_integralBasis_of_turrittinDecomp D.decomp₂ hD.decomp₂_isTurrittin (fr.scaledFrameMatrix F j) Pa hPa fun a i l =>
      norm_le_one_of_nu_nonneg (by have := hGa a i l; rwa [(hi j).1] at this)
  have hterm : ∀ (N : AlgebroidModule D.algebroid) (j : Fin D.algebroid.ρ) (l l' : Fin N.rank), N.connMatrixAt (fr.scaledFrameMatrix F j) l l' ≠ 0 →
      ∃ m, fr.frameMatrix j m ≠ 0 ∧ N.connMatrix m l l' ≠ 0 := by
    intro N j l l' hne
    rw [connMatrixAt_apply] at hne
    obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    refine ⟨m, fun h0 => hm ?_, fun h0 => hm ?_⟩
    · show (F.valuePow (fr.frameExponent j) • fr.frameMatrix j) m * _ = 0
      rw [Pi.smul_apply, h0, smul_zero, MulZeroClass.zero_mul]
    · rw [h0, MulZeroClass.mul_zero]
  have hN1deg : ∀ j l l', D.module₁.connMatrixAt (fr.scaledFrameMatrix F j) l l' ≠ 0 → (fun _ => (0 : Ξ)) l' = (fun _ => (0 : Ξ)) l + fr.frameDegree j := by
    intro j l l' hne
    obtain ⟨m, hb, hB⟩ := hterm D.module₁ j l l' hne
    have hdm := hfr.frameMatrix_homogeneous j m hb
    by_contra hc'
    refine hB ?_
    rw [hD.connMatrix₁_eq_zero_of_degree_ne_zero m (by rw [hdm]; intro h0; apply hc'; simp [h0])]
    rfl
  have hN2deg : ∀ j l l', D.module₂.connMatrixAt (fr.scaledFrameMatrix F j) l l' ≠ 0 → D.degreeModule₂ l' = D.degreeModule₂ l + fr.frameDegree j := by
    intro j l l' hne
    obtain ⟨m, hb, hB⟩ := hterm D.module₂ j l l' hne
    rw [hD.connMatrix₂_homogeneous m l l' hB, hfr.frameMatrix_homogeneous j m hb]
  obtain ⟨P₁, T₁, lam₁, hP₁u, hP₁G, -, hP₁n, hT₁K, -, hlam₁, hdl₁⟩ :=
    exists_stableLattice_of_module hstd hLL hDL D hD fr hfr hphi c hc hbr D.module₁ hD.flat₁ hD.connMatrix₁_mem_khat (fun _ => (0 : Ξ)) hN1deg hbas1
  obtain ⟨P₂, T₂, lam₂, hP₂u, hP₂G, hP₂gr, hP₂n, hT₂K, hT₂row, hlam₂, hdl₂⟩ :=
    exists_stableLattice_of_module hstd hLL hDL D hD fr hfr hphi c hc hbr D.module₂ hD.flat₂ hD.connMatrix₂_mem_khat D.degreeModule₂ hN2deg hbas2
  choose degV hdegV using hT₂row
  exact ⟨⟨P₁, P₂, T₁, lam₁, T₂, lam₂, degV⟩,
    { latticeBasis₁_det_isUnit := hP₁u, latticeBasis₂_det_isUnit := hP₂u, latticeBasis₁_isGaloisStableLattice := hP₁G, latticeBasis₂_isGaloisStableLattice := hP₂G, latticeBasis₂_graded := hP₂gr, latticeBasis₁_connection_integral := hP₁n,
      latticeBasis₂_connection_integral := hP₂n, adaptedBasis₁_mem_kh := hT₁K, adaptedBasis₂_mem_kh := hT₂K,
      adaptedBasis₂_homogeneous := fun i l h => by by_contra hne; exact h (hdegV i l hne),
      adaptedExponent₁_mem_divisibleValueGroup := hlam₁, adaptedExponent₂_mem_divisibleValueGroup := hlam₂, latticeBasis₁_sameRowLattice_adapted := hdl₁, latticeBasis₂_sameRowLattice_adapted := hdl₂ }⟩

end Main

end Foliation.AllRanks.Local.TerminalCase
