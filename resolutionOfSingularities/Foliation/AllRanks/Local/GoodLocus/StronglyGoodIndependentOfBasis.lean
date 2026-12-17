import Mathlib
import Foliation.Statement.RationalCharts
import Foliation.AllRanks.Local.GoodLocus.ResidueExtensionLinearAlgebra

namespace Foliation.AllRanks.Local.GoodLocus

open IsLocalRing Statement.RationalCharts

variable {k : Type*} [Field k] {O : Type*} [CommRing O] [Algebra k O] [IsLocalRing O]

def IsIsotropyConormalData (TT : Submodule O (Derivation k O O)) {s c : ℕ} (X : Fin s → Derivation k O O) (f : Fin c → O)
    (a : Fin s → Fin c → Fin c → O) : Prop :=
  IsSingularDerivationBasis TT X ∧ IsInvariantCotangentBasis TT f ∧ ∀ j i, X j (f i) - ∑ l, a j i l * f l ∈ maximalIdeal O ^ 2

def NoNilpotentIsotropyMatrix {s c : ℕ} (a : Fin s → Fin c → Fin c → O) : Prop :=
  ∀ cv : Fin s → AlgebraicClosure (ResidueField O), cv ≠ 0 →
    ¬ IsNilpotent (∑ j, cv j • Matrix.of (fun i l : Fin c =>
      algebraMap (ResidueField O) (AlgebraicClosure (ResidueField O)) (residue O (a j i l))))

theorem isStronglyGood_iff_exists_isotropyConormalData (TT : Submodule O (Derivation k O O)) :
    IsStronglyGood TT ↔ ∃ (s c : ℕ) (X : Fin s → Derivation k O O) (f : Fin c → O) (a : Fin s → Fin c → Fin c → O),
      IsIsotropyConormalData TT X f a ∧ NoNilpotentIsotropyMatrix a := by
  constructor
  · rintro ⟨s, c, X, f, a, h1, h2, h3, h4⟩; exact ⟨s, c, X, f, a, ⟨h1, h2, h3⟩, h4⟩
  · rintro ⟨s, c, X, f, a, ⟨h1, h2, h3⟩, h4⟩; exact ⟨s, c, X, f, a, h1, h2, h3, h4⟩

theorem derivation_apply_mem_sq_of_apply_mem_maximalIdeal {X : Derivation k O O} (hX : ∀ f, X f ∈ maximalIdeal O) {r : O}
    (hr : r ∈ maximalIdeal O ^ 2) : X r ∈ maximalIdeal O ^ 2 := by
  rw [sq] at hr ⊢
  refine Submodule.mul_induction_on hr (fun u hu v hv => ?_) (fun x y hx hy => ?_)
  · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (by first | exact Ideal.mul_mem_mul hu (hX v) | exact Ideal.mul_mem_mul (hX v) hu)
      (by first | exact Ideal.mul_mem_mul hv (hX u) | exact Ideal.mul_mem_mul (hX u) hv)
  · rw [map_add]; exact add_mem hx hy

theorem mem_maximalIdeal_smul_apply_isInvariantCotangentElt_mem_sq {TT : Submodule O (Derivation k O O)} {Y : Derivation k O O}
    (hY : Y ∈ maximalIdeal O • TT) {f : O} (hf : IsInvariantCotangentElt TT f) : Y f ∈ maximalIdeal O ^ 2 := by
  refine Submodule.smul_induction_on hY (fun r hr Z hZ => ?_) (fun x y hx hy => ?_)
  · rw [Derivation.smul_apply, smul_eq_mul, sq]; exact Ideal.mul_mem_mul hr (hf.2 Z hZ)
  · rw [Derivation.add_apply]; exact add_mem hx hy

noncomputable abbrev residueToAlgClosure (O : Type*) [CommRing O] [IsLocalRing O] : O →+* AlgebraicClosure (ResidueField O) :=
  (algebraMap (ResidueField O) (AlgebraicClosure (ResidueField O))).comp (residue O)

theorem residueToAlgClosure_eq_zero {x : O} (hx : x ∈ maximalIdeal O) : residueToAlgClosure O x = 0 := by
  simp [(residue_eq_zero_iff x).2 hx]

theorem residueToAlgClosure_eq_of_sub_mem {x y : O} (h : x - y ∈ maximalIdeal O) : residueToAlgClosure O x = residueToAlgClosure O y := by
  rw [← sub_eq_zero, ← map_sub]; exact residueToAlgClosure_eq_zero h

noncomputable abbrev matrixResidueAlgClosure {m n : Type*} (M : m → n → O) : Matrix m n (AlgebraicClosure (ResidueField O)) :=
  Matrix.of fun i l => residueToAlgClosure O (M i l)

theorem coeff_mem_maximalIdeal_of_sum_mem_sq_isInvariantCotangentBasis {TT : Submodule O (Derivation k O O)} {c : ℕ} {f : Fin c → O} (hf : IsInvariantCotangentBasis TT f)
    (b : Fin c → O) (h : ∑ i, b i * f i ∈ maximalIdeal O ^ 2) (i : Fin c) : b i ∈ maximalIdeal O :=
  hf.2.2 b h i

theorem derivation_finset_sum_apply {ι : Type*} (s : Finset ι) (X : ι → Derivation k O O) (g : O) :
    (∑ i ∈ s, X i) g = ∑ i ∈ s, X i g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]

theorem derivation_sum_smul_apply {s : ℕ} (P : Fin s → O) (X : Fin s → Derivation k O O) (g : O) :
    (∑ j, P j • X j) g = ∑ j, P j * X j g := by
  rw [derivation_finset_sum_apply]; rfl

theorem finset_sum_comm_three {α β γ M : Type*} [AddCommMonoid M] (s : Finset α) (t : Finset β) (u : Finset γ)
    (F : α → β → γ → M) : ∑ p ∈ s, ∑ l ∈ t, ∑ q ∈ u, F p l q = ∑ l ∈ t, ∑ q ∈ u, ∑ p ∈ s, F p l q := by
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem noNilpotentIsotropyMatrix_independent_of_data (TT : Submodule O (Derivation k O O)) {s c s' c' : ℕ}
    {X : Fin s → Derivation k O O} {f : Fin c → O} {a : Fin s → Fin c → Fin c → O}
    {X' : Fin s' → Derivation k O O} {f' : Fin c' → O} {a' : Fin s' → Fin c' → Fin c' → O}
    (h : IsIsotropyConormalData TT X f a) (h' : IsIsotropyConormalData TT X' f' a') (hNN : NoNilpotentIsotropyMatrix a) : NoNilpotentIsotropyMatrix a' := by
  classical
  obtain ⟨hX, hf, ha⟩ := h
  obtain ⟨hX', hf', ha'⟩ := h'
  choose P hP using fun j => hX.2.1 (X' j) (hX'.1 j)
  choose P2 hP2 using fun j => hX'.2.1 (X j) (hX.1 j)
  choose Q hQ using fun i => hf.2.1 (f' i) (hf'.1 i)
  choose Q2 hQ2 using fun i => hf'.2.1 (f i) (hf.1 i)
  have hPP : ∀ j i, (∑ k, P j k * P2 k i) - (if j = i then 1 else 0) ∈ maximalIdeal O := by
    intro j
    refine hX'.2.2 _ ?_
    have e : ∑ i, ((∑ k, P j k * P2 k i) - (if j = i then 1 else 0)) • X' i =
        -(X' j - ∑ k, P j k • X k) - ∑ k, P j k • (X k - ∑ i, P2 k i • X' i) := by
      simp only [sub_smul, Finset.sum_sub_distrib, Finset.sum_smul, smul_sub, Finset.smul_sum, smul_smul,
        ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [Finset.sum_comm (f := fun i k => (P j k * P2 k i) • X' i)]; abel
    rw [e]
    exact sub_mem (neg_mem (hP j)) (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hP2 k))
  have hQQ : ∀ i p, (∑ l, Q i l * Q2 l p) - (if i = p then 1 else 0) ∈ maximalIdeal O := by
    intro i
    refine hf'.2.2 _ ?_
    have e : ∑ p, ((∑ l, Q i l * Q2 l p) - (if i = p then 1 else 0)) * f' p =
        -(f' i - ∑ l, Q i l * f l) - ∑ l, Q i l * (f l - ∑ p, Q2 l p * f' p) := by
      simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, mul_assoc, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_sub]
      rw [Finset.sum_comm (f := fun p l => Q i l * (Q2 l p * f' p))]; ring
    rw [e]
    exact sub_mem (neg_mem (hQ i)) (Submodule.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ (hQ2 l))
  have hQQ2 : ∀ l q, (∑ p, Q2 l p * Q p q) - (if l = q then 1 else 0) ∈ maximalIdeal O := by
    intro l
    refine hf.2.2 _ ?_
    have e : ∑ q, ((∑ p, Q2 l p * Q p q) - (if l = q then 1 else 0)) * f q =
        -(f l - ∑ p, Q2 l p * f' p) - ∑ p, Q2 l p * (f' p - ∑ q, Q p q * f q) := by
      simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, mul_assoc, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_sub]
      rw [Finset.sum_comm (f := fun q p => Q2 l p * (Q p q * f q))]; ring
    rw [e]
    exact sub_mem (neg_mem (hQ2 l)) (Submodule.sum_mem _ fun p _ => Ideal.mul_mem_left _ _ (hQ p))
  have hrel : ∀ j i p, (∑ l, a' j i l * Q l p) - ∑ l, Q i l * ∑ k, P j k * a k l p ∈ maximalIdeal O := by
    intro j i
    refine hf.2.2 _ ?_
    have hXii : ∀ g, X' j g ∈ maximalIdeal O := (hX'.1 j).2
    have s1 : X' j (f' i) - ∑ l, Q i l * X' j (f l) ∈ maximalIdeal O ^ 2 := by
      have e : X' j (f' i) - ∑ l, Q i l * X' j (f l) =
          X' j (f' i - ∑ l, Q i l * f l) + ∑ l, f l * X' j (Q i l) := by
        simp only [map_sub, map_sum, Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib]; ring
      rw [e]
      refine add_mem (derivation_apply_mem_sq_of_apply_mem_maximalIdeal hXii (hQ i)) (Submodule.sum_mem _ fun l _ => ?_)
      rw [sq]; exact Ideal.mul_mem_mul (hf.1 l).1 (hXii _)
    have s2 : ∀ l, X' j (f l) - ∑ k, P j k * X k (f l) ∈ maximalIdeal O ^ 2 := by
      intro l
      have := mem_maximalIdeal_smul_apply_isInvariantCotangentElt_mem_sq (hP j) (hf.1 l)
      rwa [Derivation.sub_apply, derivation_sum_smul_apply] at this
    have t2 : X' j (f' i) - ∑ l, Q i l * ∑ k, P j k * ∑ p, a k l p * f p ∈ maximalIdeal O ^ 2 := by
      have e : X' j (f' i) - ∑ l, Q i l * ∑ k, P j k * ∑ p, a k l p * f p =
          (X' j (f' i) - ∑ l, Q i l * X' j (f l)) + ∑ l, Q i l * (X' j (f l) - ∑ k, P j k * X k (f l))
          + ∑ l, Q i l * ∑ k, P j k * (X k (f l) - ∑ p, a k l p * f p) := by
        simp only [mul_sub, Finset.sum_sub_distrib]; ring
      rw [e]
      refine add_mem (add_mem s1 (Submodule.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ (s2 l)))
        (Submodule.sum_mem _ fun l _ => Ideal.mul_mem_left _ _
          (Submodule.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (ha k l)))
    have t1 : X' j (f' i) - ∑ l, a' j i l * ∑ p, Q l p * f p ∈ maximalIdeal O ^ 2 := by
      have e : X' j (f' i) - ∑ l, a' j i l * ∑ p, Q l p * f p =
          (X' j (f' i) - ∑ l, a' j i l * f' l) + ∑ l, a' j i l * (f' l - ∑ p, Q l p * f p) := by
        simp only [mul_sub, Finset.sum_sub_distrib]; ring
      rw [e]; exact add_mem (ha' j i) (Submodule.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ (hQ l))
    have := sub_mem t2 t1
    have e : (X' j (f' i) - ∑ l, Q i l * ∑ k, P j k * ∑ p, a k l p * f p) -
        (X' j (f' i) - ∑ l, a' j i l * ∑ p, Q l p * f p) =
        ∑ p, ((∑ l, a' j i l * Q l p) - ∑ l, Q i l * ∑ k, P j k * a k l p) * f p := by
      have e1 : ∑ l, a' j i l * ∑ p, Q l p * f p = ∑ p, (∑ l, a' j i l * Q l p) * f p := by
        simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
      have e2 : ∑ l, Q i l * ∑ k, P j k * ∑ p, a k l p * f p =
          ∑ p, (∑ l, Q i l * ∑ k, P j k * a k l p) * f p := by
        simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact (finset_sum_comm_three _ _ _ _).symm
      rw [e1, e2]; simp only [sub_mul, Finset.sum_sub_distrib]; ring
    rwa [e] at this

  intro v hv hnil
  set w : Fin s → AlgebraicClosure (ResidueField O) := fun k => ∑ j, v j * residueToAlgClosure O (P j k) with hw
  have hw0 : w ≠ 0 := by
    intro h0
    apply hv
    funext i
    have hd : ∀ j, residueToAlgClosure O (∑ k, P j k * P2 k i) = if j = i then 1 else 0 := fun j => by
      rw [residueToAlgClosure_eq_of_sub_mem (hPP j i)]; split_ifs <;> simp
    have hi : v i = ∑ j, v j * residueToAlgClosure O (∑ k, P j k * P2 k i) := by
      simp only [hd, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [hi]
    have : ∑ j, v j * residueToAlgClosure O (∑ k, P j k * P2 k i) = ∑ k, w k * residueToAlgClosure O (P2 k i) := by
      simp only [hw, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
    rw [this, h0]; simp
  refine hNN w hw0 ?_
  have hQm : matrixResidueAlgClosure Q * matrixResidueAlgClosure Q2 = (1 : Matrix (Fin c') (Fin c') _) := by
    ext i p
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, ← map_mul, ← map_sum]
    rw [residueToAlgClosure_eq_of_sub_mem (hQQ i p)]; split_ifs <;> simp
  have hQm2 : matrixResidueAlgClosure Q2 * matrixResidueAlgClosure Q = (1 : Matrix (Fin c) (Fin c) _) := by
    ext i p
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, ← map_mul, ← map_sum]
    rw [residueToAlgClosure_eq_of_sub_mem (hQQ2 i p)]; split_ifs <;> simp
  have hrelM : ∀ j, matrixResidueAlgClosure (a' j) * matrixResidueAlgClosure Q = matrixResidueAlgClosure Q * ∑ k, residueToAlgClosure O (P j k) • matrixResidueAlgClosure (a k) := by
    intro j; ext i p
    have := residueToAlgClosure_eq_of_sub_mem (hrel j i p)
    simp only [map_sum, map_mul] at this
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [this]
  set M' : Matrix (Fin c') (Fin c') (AlgebraicClosure (ResidueField O)) := ∑ j, v j • matrixResidueAlgClosure (a' j) with hM'
  set N : Matrix (Fin c) (Fin c) (AlgebraicClosure (ResidueField O)) := ∑ k, w k • matrixResidueAlgClosure (a k) with hN
  have hMN : M' * matrixResidueAlgClosure Q = matrixResidueAlgClosure Q * N := by
    rw [Matrix.sum_mul, Matrix.mul_sum]
    simp only [Matrix.smul_mul, hrelM, Matrix.mul_sum, Matrix.mul_smul, Finset.smul_sum, smul_smul, hw,
      Finset.sum_smul]
    exact Finset.sum_comm
  have hNe : N = matrixResidueAlgClosure Q2 * M' * matrixResidueAlgClosure Q := by
    rw [Matrix.mul_assoc, hMN, ← Matrix.mul_assoc, hQm2, Matrix.one_mul]
  have hpow : ∀ n : ℕ, N ^ n = matrixResidueAlgClosure Q2 * M' ^ n * matrixResidueAlgClosure Q := by
    intro n
    induction n with
    | zero => rw [pow_zero, pow_zero, Matrix.mul_one, hQm2]
    | succ n ih =>
      rw [pow_succ, ih, hNe, pow_succ]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (matrixResidueAlgClosure Q) (matrixResidueAlgClosure Q2), hQm, Matrix.one_mul]
  obtain ⟨n, hn⟩ := hnil
  exact ⟨n, by
    change N ^ n = 0
    rw [hpow, show M' ^ n = 0 from hn, Matrix.mul_zero, Matrix.zero_mul]⟩

theorem noNilpotentIsotropyMatrix_of_isStronglyGood {TT : Submodule O (Derivation k O O)} (hSG : IsStronglyGood TT) {s c : ℕ} {X : Fin s → Derivation k O O}
    {f : Fin c → O} {a : Fin s → Fin c → Fin c → O} (h : IsIsotropyConormalData TT X f a) : NoNilpotentIsotropyMatrix a := by
  obtain ⟨s0, c0, X0, f0, a0, h0, hNN⟩ := (isStronglyGood_iff_exists_isotropyConormalData TT).1 hSG
  exact noNilpotentIsotropyMatrix_independent_of_data TT h0 h hNN

theorem isStronglyGood_of_noNilpotentIsotropyMatrix {TT : Submodule O (Derivation k O O)} {s c : ℕ} {X : Fin s → Derivation k O O}
    {f : Fin c → O} {a : Fin s → Fin c → Fin c → O} (h : IsIsotropyConormalData TT X f a) (hNN : NoNilpotentIsotropyMatrix a) : IsStronglyGood TT :=
  (isStronglyGood_iff_exists_isotropyConormalData TT).2 ⟨s, c, X, f, a, h, hNN⟩

def isotropySubmodule (TT : Submodule O (Derivation k O O)) : Submodule O (Derivation k O O) where
  carrier := {X | X ∈ TT ∧ ∀ f, X f ∈ maximalIdeal O}
  add_mem' := fun hX hY => ⟨TT.add_mem hX.1 hY.1, fun f => by
    rw [Derivation.add_apply]; exact add_mem (hX.2 f) (hY.2 f)⟩
  zero_mem' := ⟨TT.zero_mem, fun f => by simp⟩
  smul_mem' := fun r X hX => ⟨TT.smul_mem r hX.1, fun f => by
    rw [Derivation.smul_apply, smul_eq_mul]; exact Ideal.mul_mem_left _ _ (hX.2 f)⟩

def conormalIdeal (TT : Submodule O (Derivation k O O)) : Submodule O O where
  carrier := {f | f ∈ maximalIdeal O ∧ ∀ X ∈ TT, X f ∈ maximalIdeal O}
  add_mem' := fun hf hg => ⟨add_mem hf.1 hg.1, fun X hX => by
    rw [map_add]; exact add_mem (hf.2 X hX) (hg.2 X hX)⟩
  zero_mem' := ⟨zero_mem _, fun X _ => by simp⟩
  smul_mem' := fun r f hf => ⟨Ideal.mul_mem_left _ _ hf.1, fun X hX => by
    rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (Ideal.mul_mem_left _ _ (hf.2 X hX)) (Ideal.mul_mem_right _ _ hf.1)⟩

theorem isInvariantCotangentElt_apply_of_isSingularDerivationIn_involutive {TT : Submodule O (Derivation k O O)} (hinv : ∀ X ∈ TT, ∀ Y ∈ TT, ⁅X, Y⁆ ∈ TT)
    {X : Derivation k O O} (hX : IsSingularDerivationIn TT X) {f : O} (hf : IsInvariantCotangentElt TT f) : IsInvariantCotangentElt TT (X f) := by
  refine ⟨hX.2 f, fun Y hY => ?_⟩
  have e : Y (X f) = ⁅Y, X⁆ f + X (Y f) := by rw [Derivation.commutator_apply]; ring
  rw [e]; exact add_mem (hf.2 _ (hinv Y hY X hX.1)) (hX.2 _)

theorem exists_isotropyConormalData [IsNoetherianRing O] (TT : Submodule O (Derivation k O O)) (hfin : TT.FG)
    (hinv : ∀ X ∈ TT, ∀ Y ∈ TT, ⁅X, Y⁆ ∈ TT) :
    ∃ (s c : ℕ) (X : Fin s → Derivation k O O) (f : Fin c → O) (a : Fin s → Fin c → Fin c → O),
      IsIsotropyConormalData TT X f a := by
  obtain ⟨s, X, hX1, hX2, hX3⟩ := exists_basis_modulo_of_fg TT (isotropySubmodule TT) (maximalIdeal O • TT)
    (fun X hX => hX.1) le_rfl hfin
  have hmm : maximalIdeal O • (maximalIdeal O : Submodule O O) ≤ maximalIdeal O ^ 2 := by
    rw [Ideal.smul_eq_mul, sq]
  obtain ⟨c, f, hf1, hf2, hf3⟩ := exists_basis_modulo_of_fg (maximalIdeal O : Submodule O O) (conormalIdeal TT)
    (maximalIdeal O ^ 2) (fun f hf => hf.1) hmm (IsNoetherian.noetherian _)
  have hXb : IsSingularDerivationBasis TT X := ⟨fun j => hX1 j, fun Y hY => hX2 Y hY, hX3⟩
  have hfb : IsInvariantCotangentBasis TT f := ⟨fun i => hf1 i, fun g hg => by simpa [smul_eq_mul] using hf2 g hg,
    fun b hb => hf3 b (by simpa [smul_eq_mul] using hb)⟩
  have ha : ∀ j i, ∃ b : Fin c → O, X j (f i) - ∑ l, b l * f l ∈ maximalIdeal O ^ 2 := fun j i =>
    hfb.2.1 _ (isInvariantCotangentElt_apply_of_isSingularDerivationIn_involutive hinv (hXb.1 j) (hfb.1 i))
  choose a ha using ha
  exact ⟨s, c, X, f, a, hXb, hfb, ha⟩

theorem isStronglyGood_iff_forall_isotropyConormalData [IsNoetherianRing O] (TT : Submodule O (Derivation k O O)) (hfin : TT.FG)
    (hinv : ∀ X ∈ TT, ∀ Y ∈ TT, ⁅X, Y⁆ ∈ TT) :
    IsStronglyGood TT ↔ ∀ (s c : ℕ) (X : Fin s → Derivation k O O) (f : Fin c → O) (a : Fin s → Fin c → Fin c → O),
      IsIsotropyConormalData TT X f a → NoNilpotentIsotropyMatrix a := by
  refine ⟨fun h s c X f a hd => noNilpotentIsotropyMatrix_of_isStronglyGood h hd, fun h => ?_⟩
  obtain ⟨s, c, X, f, a, hd⟩ := exists_isotropyConormalData TT hfin hinv
  exact isStronglyGood_of_noNilpotentIsotropyMatrix hd (h s c X f a hd)

end Foliation.AllRanks.Local.GoodLocus
