import Mathlib
import Foliation.AllRanks.Local.GoodLocus.ConormalBaseChange
import Foliation.AllRanks.Local.GoodLocus.NilpotentMemberAlgClosed

universe w u v

namespace Foliation.AllRanks.Local.GoodLocus

open IsLocalRing Statement.RationalCharts

def extendByZeroBlockMatrix {R : Type*} [Zero R] {c e : ℕ} (A : Fin c → Fin c → R) (G : Fin e → Fin c → R) :
    Fin (c + e) → Fin (c + e) → R :=
  fun i l => Sum.elim (fun i0 => Sum.elim (A i0) (fun _ => 0) (finSumFinEquiv.symm l))
    (fun t => Sum.elim (G t) (fun _ => 0) (finSumFinEquiv.symm l)) (finSumFinEquiv.symm i)

theorem sum_extendByZeroBlockMatrix_mul {R : Type*} [CommRing R] {c e : ℕ} (A : Fin c → Fin c → R) (G : Fin e → Fin c → R)
    (u : Fin c → R) (w : Fin e → R) (i : Fin (c + e)) :
    ∑ l, extendByZeroBlockMatrix A G i l * Sum.elim u w (finSumFinEquiv.symm l) =
      Sum.elim (fun i0 => ∑ l0, A i0 l0 * u l0) (fun t => ∑ l0, G t l0 * u l0) (finSumFinEquiv.symm i) := by
  rcases h : finSumFinEquiv.symm i with i0 | t
  · simp only [extendByZeroBlockMatrix, h, Sum.elim_inl]
    rw [sum_finSumFinEquiv_symm (fun x => Sum.elim (A i0) (fun _ => 0) x * Sum.elim u w x)]; simp
  · simp only [extendByZeroBlockMatrix, h, Sum.elim_inr]
    rw [sum_finSumFinEquiv_symm (fun x => Sum.elim (G t) (fun _ => 0) x * Sum.elim u w x)]; simp

theorem matrix_isNilpotent_reindex_iff {R : Type*} [CommRing R] {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (eq : m ≃ n) (M : Matrix m m R) : IsNilpotent (Matrix.reindex eq eq M) ↔ IsNilpotent M := by
  have := IsNilpotent.map_iff (f := (Matrix.reindexAlgEquiv R R eq : Matrix m m R →+* Matrix n n R))
    (r := M) (Matrix.reindexAlgEquiv R R eq).injective
  simpa [Matrix.reindexAlgEquiv_apply] using this

section Core

variable {k : Type*} [Field k] {O O' : Type*} [CommRing O] [CommRing O'] [Algebra k O] [Algebra k O']
  [Algebra O O'] [IsScalarTower k O O'] [IsRegularLocalRing O] [IsRegularLocalRing O']
  [IsLocalHom (algebraMap O O')] [Module.Flat O O']

theorem extendedDerivations_involutive {TT : Submodule O (Derivation k O O)} {ext : Derivation k O O → Derivation k O' O'}
    (hext : IsDerivationExtension TT ext) (hinv : ∀ X ∈ TT, ∀ Y ∈ TT, ⁅X, Y⁆ ∈ TT) :
    ∀ X ∈ extendedDerivations TT ext, ∀ Y ∈ extendedDerivations TT ext, ⁅X, Y⁆ ∈ extendedDerivations TT ext := by
  refine span_lie_closed_of_lie_mem_span _ fun X hX Y hY => ?_
  obtain ⟨X0, hX0, rfl⟩ := hX
  obtain ⟨Y0, hY0, rfl⟩ := hY
  rw [← hext.map_lie X0 hX0 Y0 hY0]
  exact Submodule.subset_span ⟨_, hinv X0 hX0 Y0 hY0, rfl⟩

theorem extendedDerivations_basis_linearIndependent_span (TT : Submodule O (Derivation k O O)) {ρ : ℕ} (Z : Module.Basis (Fin ρ) O TT)
    {ext : Derivation k O O → Derivation k O' O'} (hext : IsDerivationExtension TT ext) (hinv : ∀ X ∈ TT, ∀ Y ∈ TT, ⁅X, Y⁆ ∈ TT) :
    LinearIndependent O' (fun i => ext (Z i : Derivation k O O)) ∧
      Submodule.span O' (Set.range fun i => ext (Z i : Derivation k O O)) = extendedDerivations TT ext ∧
      ∀ X ∈ extendedDerivations TT ext, ∀ Y ∈ extendedDerivations TT ext, ⁅X, Y⁆ ∈ extendedDerivations TT ext :=
  ⟨isDerivationExtension_basis_linearIndependent TT Z hext, extendedDerivations_eq_span hext Z, extendedDerivations_involutive hext hinv⟩

theorem isStronglyGood_extendedDerivations_iff_of_regularFibre_free (hF : IsRegularLocalRing (O' ⧸ (maximalIdeal O).map (algebraMap O O')))
    (TT : Submodule O (Derivation k O O)) [Module.Free O TT] [Module.Finite O TT]
    (hinv : ∀ X ∈ TT, ∀ Y ∈ TT, ⁅X, Y⁆ ∈ TT)
    {ext : Derivation k O O → Derivation k O' O'} (hext : IsDerivationExtension TT ext) (hH : ExtensionMapsIntoMaximalIdeal TT ext) :
    IsStronglyGood (extendedDerivations TT ext) ↔ IsStronglyGood TT := by
  classical
  let Z := Module.finBasis O TT
  have hfg : TT.FG := Module.Finite.iff_fg.1 inferInstance
  have hfg' : (extendedDerivations TT ext).FG := by
    rw [← extendedDerivations_eq_span hext Z]; exact Submodule.fg_span (Set.finite_range _)
  have hinv' := extendedDerivations_involutive hext hinv
  obtain ⟨s, c, X, f, a, hX, hf, ha⟩ := exists_isotropyConormalData TT hfg hinv
  obtain ⟨e, g, hg⟩ := exists_isInvariantCotangentBasis_extendedDerivations_extending hF hext hf
  have hgt : ∀ t, conormalBasisAppend f g (finSumFinEquiv (Sum.inr t)) = g t := fun t => by simp [conormalBasisAppend]
  have hγ : ∀ j t, ∃ γ : Fin c → O', ext (X j) (g t) - ∑ l, γ l * algebraMap O O' (f l) ∈ maximalIdeal O' ^ 2 :=
    fun j t => exists_conormal_coeffs_of_isInvariantCotangentElt_extendedDerivations hext hf (hH _ (hX.1 j).1 (hX.1 j).2 _)
      (isInvariantCotangentElt_apply_of_isSingularDerivationIn_involutive hinv' (isSingularDerivationIn_extendedDerivations_of_extensionMapsIntoMaximalIdeal hH (hX.1 j)) (hgt t ▸ hg.1 (finSumFinEquiv (Sum.inr t))))
  choose γ hγ using hγ
  let a' : Fin s → Fin (c + e) → Fin (c + e) → O' := fun j => extendByZeroBlockMatrix (fun i0 l0 => algebraMap O O' (a j i0 l0)) (γ j)
  have ha' : ∀ j i, ext (X j) (conormalBasisAppend f g i) - ∑ l, a' j i l * conormalBasisAppend f g l ∈ maximalIdeal O' ^ 2 := by
    intro j i
    simp only [a', conormalBasisAppend]
    rw [sum_extendByZeroBlockMatrix_mul]
    rcases h : finSumFinEquiv.symm i with i0 | t
    · simp only [Sum.elim_inl, hext.apply_algebraMap _ (hX.1 j).1, ← map_mul, ← map_sum, ← map_sub]
      exact algebraMap_mem_maximalIdeal_sq_of_mem_sq (ha j i0)
    · simp only [Sum.elim_inr]; exact hγ j t
  have hd : IsIsotropyConormalData TT X f a := ⟨hX, hf, ha⟩
  have hd' : IsIsotropyConormalData (extendedDerivations TT ext) (fun j => ext (X j)) (conormalBasisAppend f g) a' := ⟨isSingularDerivationBasis_extendedDerivations hext hH Z hX, hg, ha'⟩
  suffices hNN : NoNilpotentIsotropyMatrix a' ↔ NoNilpotentIsotropyMatrix a by
    rw [isStronglyGood_iff_forall_isotropyConormalData _ hfg' hinv', isStronglyGood_iff_forall_isotropyConormalData _ hfg hinv]
    constructor
    · intro h s1 c1 X1 f1 a1 hd1; exact noNilpotentIsotropyMatrix_independent_of_data TT hd hd1 (hNN.1 (h _ _ _ _ _ hd'))
    · intro h s1 c1 X1 f1 a1 hd1; exact noNilpotentIsotropyMatrix_independent_of_data _ hd' hd1 (hNN.2 (h _ _ _ _ _ hd))

  let L := AlgebraicClosure (ResidueField O')
  letI : Algebra (ResidueField O) L :=
    ((algebraMap (ResidueField O') L).comp (algebraMap (ResidueField O) (ResidueField O'))).toAlgebra
  let Aκ : Fin s → Matrix (Fin c) (Fin c) (ResidueField O) := fun j => Matrix.of fun i l => residue O (a j i l)
  have hNB := exists_nonzero_nilpotent_combination_isAlgClosed_iff (ResidueField O) L s c Aκ
  have hblock : ∀ v : Fin s → L, (∑ j, v j • Matrix.of (fun i l : Fin (c + e) =>
      algebraMap (ResidueField O') L (residue O' (a' j i l)))) =
      Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (∑ j, v j • (Aκ j).map (algebraMap _ L))
        (0 : Matrix (Fin c) (Fin e) L)
        (∑ j, v j • Matrix.of (fun t l0 => algebraMap (ResidueField O') L (residue O' (γ j t l0))))
        (0 : Matrix (Fin e) (Fin e) L)) := by
    intro v
    ext i l
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, a', extendByZeroBlockMatrix]
    rcases finSumFinEquiv.symm i with i0 | t <;> rcases finSumFinEquiv.symm l with l0 | t' <;>
      simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.sum_apply, Aκ, RingHom.algebraMap_toAlgebra,
        ResidueField.algebraMap_residue]
  have hNN' : NoNilpotentIsotropyMatrix a' ↔ ∀ v : Fin s → L, v ≠ 0 → ¬ IsNilpotent (∑ j, v j • (Aκ j).map (algebraMap _ L)) := by
    refine forall_congr' fun v => imp_congr_right fun _ => not_congr ?_
    change IsNilpotent (∑ j, v j • Matrix.of (fun i l : Fin (c + e) =>
      algebraMap (ResidueField O') L (residue O' (a' j i l)))) ↔ _
    rw [hblock, matrix_isNilpotent_reindex_iff, isNilpotent_fromBlocks_zero_right_iff]
  have hNNa : NoNilpotentIsotropyMatrix a ↔ ∀ v : Fin s → AlgebraicClosure (ResidueField O), v ≠ 0 →
      ¬ IsNilpotent (∑ j, v j • (Aκ j).map (algebraMap _ (AlgebraicClosure (ResidueField O)))) := Iff.rfl
  rw [hNN', hNNa]
  constructor
  · intro h v hv hnil; exact h _ (hNB.1 ⟨v, hv, hnil⟩).choose_spec.1 (hNB.1 ⟨v, hv, hnil⟩).choose_spec.2
  · intro h v hv hnil; exact h _ (hNB.2 ⟨v, hv, hnil⟩).choose_spec.1 (hNB.2 ⟨v, hv, hnil⟩).choose_spec.2

end Core

end Foliation.AllRanks.Local.GoodLocus

namespace Foliation.AllRanks.Local.GoodLocus

theorem extendedDerivations_free_involutive : FlatExtensionFreeInvolutive.{w,u,v} := by
  intro k _ O O' _ _ _ _ _ _ _ _ _ _ TT ρ Z ext hext hinv
  exact extendedDerivations_basis_linearIndependent_span TT Z hext hinv

theorem isStronglyGood_extendedDerivations_iff_of_flat_regularFibre : FlatExtensionStronglyGoodIff.{w,u,v} := by
  intro k _ O O' _ _ _ _ _ _ _ _ _ _ hF TT hfree hfin hinv ext hext hH
  exact isStronglyGood_extendedDerivations_iff_of_regularFibre_free hF TT hinv hext hH

end Foliation.AllRanks.Local.GoodLocus
