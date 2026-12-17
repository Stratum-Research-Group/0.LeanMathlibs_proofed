import Foliation.AllRanks.Local.Splitting.TraceLatticeChange
import Foliation.AllRanks.Local.Splitting.SubmoduleSplittingFlatness

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open Curves.Local.Derivations DenseTowers SplittingOperator Local.Statement Splitting Matrix

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

noncomputable abbrev moduleChangeOfBasis {A : AlgebroidData k Ω} (M : AlgebroidModule A) (P : Matrix (Fin M.rank) (Fin M.rank) Ω) : AlgebroidModule A :=
  ⟨M.rank, fun j => Statement.gaugeTransform (A.basisAnchor j) (M.connMatrix j) P⟩

noncomputable def decompositionChangeOfBasis {A : AlgebroidData k Ω} {M : AlgebroidModule A} (T : TurrittinDecomp M) (P : Matrix (Fin M.rank) (Fin M.rank) Ω) :
    TurrittinDecomp (moduleChangeOfBasis M P) :=
  ⟨T.numPieces, T.pieceDim, fun a => T.pieceBasis a * P⁻¹, T.pieceMatrix, T.twistForm⟩

theorem matrix_mul_row_eq_vecMul {m n p : Type} [Fintype n] (A : Matrix m n Ω) (B : Matrix n p Ω) (i : m) :
    (A * B) i = A i ᵥ* B := by
  funext j; simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]

theorem decompositionChangeOfBasis_isTurrittin {K : IntermediateField k Ω} {F : MonomialFrame K} {A : AlgebroidData k Ω} {M : AlgebroidModule A} (T : TurrittinDecomp M)
    (P : Matrix (Fin M.rank) (Fin M.rank) Ω) (hP : IsUnit P.det) (hT : T.IsTurrittin F) : (decompositionChangeOfBasis T P).IsTurrittin F := by
  have h1 : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hP
  have h2 : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hP
  set f : (Fin M.rank → Ω) →ₗ[Ω] (Fin M.rank → Ω) := Matrix.vecMulLinear P⁻¹ with hf
  have hfun : (fun p : (Σ a : Fin (decompositionChangeOfBasis T P).numPieces, Fin ((decompositionChangeOfBasis T P).pieceDim a)) => (decompositionChangeOfBasis T P).pieceBasis p.1 p.2) =
      f ∘ (fun p : (Σ a : Fin T.numPieces, Fin (T.pieceDim a)) => T.pieceBasis p.1 p.2) := by
    funext p
    show (T.pieceBasis p.1 * P⁻¹) p.2 = T.pieceBasis p.1 p.2 ᵥ* P⁻¹
    exact matrix_mul_row_eq_vecMul _ _ _
  have hinj : Function.Injective f := by
    intro v w h
    have h' : v ᵥ* P⁻¹ ᵥ* P = w ᵥ* P⁻¹ ᵥ* P := by
      have : v ᵥ* P⁻¹ = w ᵥ* P⁻¹ := h
      rw [this]
    simpa [Matrix.vecMul_vecMul, h2] using h'
  have hsurj : Function.Surjective f := by
    intro w
    refine ⟨w ᵥ* P, ?_⟩
    show w ᵥ* P ᵥ* P⁻¹ = w
    simp [Matrix.vecMul_vecMul, h1]
  refine ⟨hT.pieceDim_pos, ?_, ?_, ?_, hT.trace_pieceMatrix, hT.cocycle, hT.piece_isFlat, hT.piece_not_sees⟩
  · rw [hfun]
    exact hT.linearIndependent.map' f (LinearMap.ker_eq_bot.2 hinj)
  · rw [eq_top_iff]
    rintro (w : Fin M.rank → Ω) -
    have hw : w ᵥ* P ∈ Submodule.span Ω (Set.range (fun p : (Σ a : Fin T.numPieces, Fin (T.pieceDim a)) => T.pieceBasis p.1 p.2)) := by
      rw [hT.span_eq_top]; trivial
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 hw
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨c, ?_⟩
    have hw' : w = f (w ᵥ* P) := by
      show w = w ᵥ* P ᵥ* P⁻¹
      simp [Matrix.vecMul_vecMul, h1]
    rw [hw', ← hc, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [_root_.map_smul]
    congr 1
  · intro a j
    show entrywiseDeriv (A.basisAnchor j) (T.pieceBasis a * P⁻¹) + T.pieceBasis a * P⁻¹ * Statement.gaugeTransform (A.basisAnchor j) (M.connMatrix j) P = T.pieceMatrix a j * (T.pieceBasis a * P⁻¹)
    have hg := gauge_factor (A.basisAnchor j) (M.connMatrix j) P hP (T.pieceBasis a * P⁻¹)
    have hEP : T.pieceBasis a * P⁻¹ * P = T.pieceBasis a := by rw [Matrix.mul_assoc, h2, Matrix.mul_one]
    rw [hEP, hT.nabla_pieceBasis a j] at hg
    rw [← hg, Matrix.mul_assoc]

theorem sum_smul_derivation_apply {ι : Type} [Fintype ι] (c : ι → Ω) (D : ι → Derivation k Ω Ω) (x : Ω) :
    (∑ i, c i • D i) x = ∑ i, c i * D i x := by
  show (Derivation.coeFnAddMonoidHom (∑ i, c i • D i)) x = _
  rw [map_sum, Finset.sum_apply]; rfl

theorem entrywiseDeriv_sum_smul {ι : Type} [Fintype ι] (c : ι → Ω) (D : ι → Derivation k Ω Ω) {m n : Type}
    (X : Matrix m n Ω) : entrywiseDeriv (∑ i, c i • D i) X = ∑ i, c i • entrywiseDeriv (D i) X := by
  ext a b
  simp [entrywiseDeriv, Matrix.sum_apply, sum_smul_derivation_apply]

theorem gauge_sum_smul {ι : Type} [Fintype ι] {q : ℕ} (c : ι → Ω) (D : ι → Derivation k Ω Ω)
    (B : ι → Matrix (Fin q) (Fin q) Ω) (P : Matrix (Fin q) (Fin q) Ω) :
    Statement.gaugeTransform (∑ i, c i • D i) (∑ i, c i • B i) P = ∑ i, c i • Statement.gaugeTransform (D i) (B i) P := by
  simp only [Statement.gaugeTransform, entrywiseDeriv_sum_smul, Matrix.mul_sum, Matrix.mul_smul, ← Finset.sum_add_distrib, ← smul_add,
    Matrix.sum_mul, Matrix.smul_mul]

theorem moduleChangeOfBasis_flat {A : AlgebroidData k Ω} (hA : ∀ a b, ⁅A.basisAnchor a, A.basisAnchor b⁆ = ∑ m, A.structConst a b m • A.basisAnchor m) (M : AlgebroidModule A)
    (hM : M.IsFlat) (P : Matrix (Fin M.rank) (Fin M.rank) Ω) (hP : IsUnit P.det) : (moduleChangeOfBasis M P).IsFlat := by
  intro a b
  have h1 : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hP
  have h2 : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hP
  have hc := curvature_gaugeTransform (k := k) (A.basisAnchor a) (A.basisAnchor b) ⁅A.basisAnchor a, A.basisAnchor b⁆ (M.connMatrix a) (M.connMatrix b) (∑ m, A.structConst a b m • M.connMatrix m) P P⁻¹
    h2 h1 (fun h => by rw [Derivation.commutator_apply]) (hM a b)
  show entrywiseDeriv (A.basisAnchor a) (Statement.gaugeTransform (A.basisAnchor b) (M.connMatrix b) P) - entrywiseDeriv (A.basisAnchor b) (Statement.gaugeTransform (A.basisAnchor a) (M.connMatrix a) P) +
      Statement.gaugeTransform (A.basisAnchor b) (M.connMatrix b) P * Statement.gaugeTransform (A.basisAnchor a) (M.connMatrix a) P - Statement.gaugeTransform (A.basisAnchor a) (M.connMatrix a) P * Statement.gaugeTransform (A.basisAnchor b) (M.connMatrix b) P =
      ∑ m, A.structConst a b m • Statement.gaugeTransform (A.basisAnchor m) (M.connMatrix m) P
  have e : ∀ (D : Derivation k Ω Ω) (B : Matrix (Fin M.rank) (Fin M.rank) Ω), Splitting.gaugeTransform D B P P⁻¹ = Statement.gaugeTransform D B P := fun _ _ => rfl
  rw [e, e, e, hA a b, gauge_sum_smul] at hc
  exact hc

end Foliation.AllRanks.Local.TerminalCase
