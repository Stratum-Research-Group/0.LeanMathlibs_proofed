import Foliation.AllRanks.Local.GoodLocus.StronglyGoodIndependentOfBasis

namespace Foliation.AllRanks.Local.TerminalCase

open IsLocalRing Statement.RationalCharts GoodLocus Matrix

section Crit

variable {k : Type*} [Field k] {O : Type*} [CommRing O] [Algebra k O] [IsLocalRing O]

theorem derivation_sum_smul_apply_ring {ρ : ℕ} (b : Fin ρ → O) (D : Fin ρ → Derivation k O O) (f : O) :
    (∑ m, b m • D m) f = ∑ m, b m * D m f :=
  GoodLocus.derivation_sum_smul_apply b D f

theorem isStronglyGood_of_nonNilpotent_matrices [IsNoetherianRing O] {ρ c : ℕ} (D : Fin ρ → Derivation k O O) (p : Fin c → O)
    (hp : ∀ i, p i ∈ maximalIdeal O)
    (hspan : ∀ g ∈ maximalIdeal O, ∃ b : Fin c → O, g - ∑ i, b i * p i ∈ maximalIdeal O ^ 2)
    (hind : ∀ b : Fin c → O, ∑ i, b i * p i ∈ maximalIdeal O ^ 2 → ∀ i, b i ∈ maximalIdeal O)
    (hDp : ∀ m i, D m (p i) ∈ maximalIdeal O)
    (A : Fin ρ → Matrix (Fin c) (Fin c) O)
    (hA : ∀ m i, D m (p i) - ∑ l, A m i l * p l ∈ maximalIdeal O ^ 2)
    (hNN : ∀ w : Fin ρ → AlgebraicClosure (ResidueField O), w ≠ 0 →
      (∀ f : O, ∑ m, w m * residueToAlgClosure O (D m f) = 0) →
      ¬ IsNilpotent (∑ m, w m • matrixResidueAlgClosure (A m))) :
    IsStronglyGood (Submodule.span O (Set.range D)) := by
  classical
  set TT := Submodule.span O (Set.range D) with hTT
  have hfg : TT.FG := ⟨Finset.univ.image D, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]⟩
  have memTT : ∀ X ∈ TT, ∃ b : Fin ρ → O, ∑ m, b m • D m = X := fun X hX =>
    (Submodule.mem_span_range_iff_exists_fun O).1 hX
  obtain ⟨s, X, hX1, hX2, hX3⟩ := exists_basis_modulo_of_fg TT (isotropySubmodule TT) (maximalIdeal O • TT)
    (fun X hX => hX.1) le_rfl hfg
  have hXb : IsSingularDerivationBasis TT X := ⟨fun j => hX1 j, fun Y hY => hX2 Y hY, hX3⟩
  have hpb : IsInvariantCotangentBasis TT p := by
    refine ⟨fun i => ⟨hp i, fun Y hY => ?_⟩, fun g hg => hspan g hg.1, hind⟩
    obtain ⟨b, rfl⟩ := memTT Y hY
    rw [derivation_sum_smul_apply_ring]
    exact Ideal.sum_mem _ fun m _ => Ideal.mul_mem_left _ _ (hDp m i)
  have ha : ∀ j i, ∃ b : Fin c → O, X j (p i) - ∑ l, b l * p l ∈ maximalIdeal O ^ 2 := fun j i =>
    hspan _ ((hX1 j).2 (p i))
  choose a ha using ha
  refine ⟨s, c, X, p, a, hXb, hpb, ha, ?_⟩
  intro cv hcv hnil
  choose bX hbX using fun j => memTT (X j) (hX1 j).1

  have hres : ∀ j i l, residueToAlgClosure O (a j i l) = residueToAlgClosure O (∑ m, bX j m * A m i l) := by
    intro j i l
    apply residueToAlgClosure_eq_of_sub_mem
    have h1 : X j (p i) - ∑ l, (∑ m, bX j m * A m i l) * p l ∈ maximalIdeal O ^ 2 := by
      have e : X j (p i) - ∑ l, (∑ m, bX j m * A m i l) * p l =
          ∑ m, bX j m * (D m (p i) - ∑ l, A m i l * p l) := by
        rw [← hbX j, derivation_sum_smul_apply_ring]
        simp only [_root_.mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm (f := fun l m => bX j m * A m i l * p l)]
        congr 1
        exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => by ring
      rw [e]
      exact Ideal.sum_mem _ fun m _ => Ideal.mul_mem_left _ _ (hA m i)
    have h2 : ∑ l, (a j i l - ∑ m, bX j m * A m i l) * p l ∈ maximalIdeal O ^ 2 := by
      have e : ∑ l, (a j i l - ∑ m, bX j m * A m i l) * p l =
          (X j (p i) - ∑ l, (∑ m, bX j m * A m i l) * p l) - (X j (p i) - ∑ l, a j i l * p l) := by
        simp only [_root_.sub_mul, Finset.sum_sub_distrib]; ring
      rw [e]; exact Ideal.sub_mem _ h1 (ha j i)
    exact hind _ h2 l
  set w : Fin ρ → AlgebraicClosure (ResidueField O) := fun m => ∑ j, cv j * residueToAlgClosure O (bX j m) with hw
  have hmat : (∑ j, cv j • Matrix.of (fun i l : Fin c =>
      algebraMap (ResidueField O) (AlgebraicClosure (ResidueField O)) (residue O (a j i l)))) =
      ∑ m, w m • matrixResidueAlgClosure (A m) := by
    ext i l
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, hw]
    have : ∀ j, algebraMap (ResidueField O) (AlgebraicClosure (ResidueField O)) (residue O (a j i l)) =
        ∑ m, residueToAlgClosure O (bX j m) * residueToAlgClosure O (A m i l) := by
      intro j
      have := hres j i l
      simp only [residueToAlgClosure, RingHom.comp_apply] at this ⊢
      rw [this, map_sum, map_sum]
      exact Finset.sum_congr rfl fun m _ => by rw [_root_.map_mul, _root_.map_mul]
    simp only [this, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => by ring

  have hli : LinearIndependent (ResidueField O) (fun j => fun m => residue O (bX j m)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    choose g' hg' using fun j => residue_surjective (R := O) (g j)
    have hmem : ∀ m, ∑ j, g' j * bX j m ∈ maximalIdeal O := by
      intro m
      rw [← residue_eq_zero_iff, map_sum]
      have := congrFun hg m
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
      rw [← this]
      exact Finset.sum_congr rfl fun j _ => by rw [_root_.map_mul, hg']
    have hsum : ∑ j, g' j • X j ∈ maximalIdeal O • TT := by
      have e : ∑ j, g' j • X j = ∑ m, (∑ j, g' j * bX j m) • D m := by
        simp only [← hbX, Finset.smul_sum, smul_smul, Finset.sum_smul]
        rw [Finset.sum_comm]
      rw [e]
      exact Submodule.sum_mem _ fun m _ =>
        Submodule.smul_mem_smul (hmem m) (Submodule.subset_span (Set.mem_range_self m))
    have := hX3 g' hsum j
    rw [← hg', residue_eq_zero_iff]; exact this
  have hli' := (linearIndependent_algebraMap_comp_iff (S := AlgebraicClosure (ResidueField O))).2 hli
  have hw0 : w ≠ 0 := by
    intro h0
    apply hcv
    rw [Fintype.linearIndependent_iff] at hli'
    funext j
    refine hli' cv ?_ j
    funext m
    have := congrFun h0 m
    simp only [hw, Pi.zero_apply] at this
    simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul, Pi.zero_apply]
    rw [← this]
    rfl
  have hcond : ∀ f : O, ∑ m, w m * residueToAlgClosure O (D m f) = 0 := by
    intro f
    have hXf : ∀ j, ∑ m, residueToAlgClosure O (bX j m) * residueToAlgClosure O (D m f) = 0 := by
      intro j
      have : residueToAlgClosure O (X j f) = 0 := residueToAlgClosure_eq_zero ((hX1 j).2 f)
      rw [← this, ← hbX j, derivation_sum_smul_apply_ring, map_sum]
      exact Finset.sum_congr rfl fun m _ => by rw [_root_.map_mul]
    simp only [hw, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← MulZeroClass.mul_zero (cv j), ← hXf j, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by ring
  exact hNN w hw0 hcond (hmat ▸ hnil)

theorem nonNilpotent_of_algebraicClosure_map {ρ c : ℕ} (D : Fin ρ → Derivation k O O) (A : Fin ρ → Matrix (Fin c) (Fin c) O)
    {L : Type*} [Field L] (θ : O →+* L) (ψ : AlgebraicClosure (ResidueField O) →+* L)
    (hψθ : ∀ f, ψ (residueToAlgClosure O f) = θ f)
    (hL : ∀ w : Fin ρ → L, (∀ m, w m ∈ Set.range ψ) → w ≠ 0 →
      (∀ f : O, ∑ m, w m * θ (D m f) = 0) →
      ¬ IsNilpotent (∑ m, w m • (A m).map θ)) :
    ∀ w : Fin ρ → AlgebraicClosure (ResidueField O), w ≠ 0 →
      (∀ f : O, ∑ m, w m * residueToAlgClosure O (D m f) = 0) →
      ¬ IsNilpotent (∑ m, w m • matrixResidueAlgClosure (A m)) := by
  intro w hw hcond hnil
  have hinj : Function.Injective ψ := ψ.injective
  refine hL (fun m => ψ (w m)) (fun m => ⟨w m, rfl⟩) ?_ ?_ ?_
  · intro h; apply hw; funext m
    exact hinj (by rw [Pi.zero_apply, _root_.map_zero]; exact congrFun h m)
  · intro f
    have := congrArg ψ (hcond f)
    rw [map_sum, _root_.map_zero] at this
    rw [← this]
    exact Finset.sum_congr rfl fun m _ => by rw [_root_.map_mul, hψθ]
  · have e : (∑ m, (ψ (w m)) • (A m).map θ) = (∑ m, w m • matrixResidueAlgClosure (A m)).map ψ := by
      ext i l
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Matrix.of_apply,
        map_sum, _root_.map_mul, hψθ]
    rw [e]
    exact hnil.map (RingHom.mapMatrix ψ)

end Crit

section Block

variable {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]

theorem toSquareBlock_mul_of_blockTriangular (b : n → ℕ) {M N : Matrix n n R} (hM : M.BlockTriangular b)
    (hN : N.BlockTriangular b) (β : ℕ) :
    (M * N).toSquareBlock b β = M.toSquareBlock b β * N.toSquareBlock b β := by
  classical
  ext ⟨i, hi⟩ ⟨j, hj⟩
  simp only [Matrix.toSquareBlock_def, Matrix.of_apply, Matrix.mul_apply]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (fun l => b l = β)))]
  · rw [Finset.sum_subtype (Finset.univ.filter (fun l => b l = β)) (p := fun l => b l = β)
      (fun l => by simp)]
  · intro l _ hl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
    rcases lt_or_gt_of_ne hl with h | h
    · rw [hM (by omega), MulZeroClass.zero_mul]
    · rw [hN (by omega), MulZeroClass.mul_zero]

theorem toSquareBlock_pow_of_blockTriangular (b : n → ℕ) {M : Matrix n n R} (hM : M.BlockTriangular b)
    (β : ℕ) (e : ℕ) : (M ^ e).toSquareBlock b β = (M.toSquareBlock b β) ^ e := by
  induction e with
  | zero =>
    ext ⟨i, hi⟩ ⟨j, hj⟩
    simp [Matrix.toSquareBlock_def, Matrix.one_apply, Subtype.ext_iff]
  | succ e ih =>
    rw [pow_succ, toSquareBlock_mul_of_blockTriangular b (hM.pow e) hM, ih, pow_succ]

theorem not_isNilpotent_of_block (b : n → ℕ) {M : Matrix n n R} (hM : M.BlockTriangular b) (β : ℕ)
    (h : ¬ IsNilpotent (M.toSquareBlock b β)) : ¬ IsNilpotent M := by
  rintro ⟨e, he⟩
  apply h
  refine ⟨e, ?_⟩
  rw [← toSquareBlock_pow_of_blockTriangular b hM, he]
  ext ⟨i, _⟩ ⟨j, _⟩
  simp [Matrix.toSquareBlock_def]

end Block

end Foliation.AllRanks.Local.TerminalCase
