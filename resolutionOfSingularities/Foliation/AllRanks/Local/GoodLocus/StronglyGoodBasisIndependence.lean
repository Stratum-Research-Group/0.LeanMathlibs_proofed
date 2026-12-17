import Mathlib
import Foliation.Statement.RationalCharts

universe u v

namespace Foliation.AllRanks.Local.GoodLocus

open IsLocalRing Statement.RationalCharts

noncomputable section

variable {k : Type*} [Field k] {O : Type*} [CommRing O] [Algebra k O] [IsLocalRing O]

def residueActionMatrix {s c : ℕ} (a : Fin s → Fin c → Fin c → O) (cv : Fin s → AlgebraicClosure (ResidueField O)) :
    Matrix (Fin c) (Fin c) (AlgebraicClosure (ResidueField O)) :=
  ∑ j, cv j • Matrix.of (fun i l : Fin c =>
    algebraMap (ResidueField O) (AlgebraicClosure (ResidueField O)) (residue O (a j i l)))

def ActionMatricesNonNilpotent {s c : ℕ} (a : Fin s → Fin c → Fin c → O) : Prop :=
  ∀ cv : Fin s → AlgebraicClosure (ResidueField O), cv ≠ 0 → ¬ IsNilpotent (residueActionMatrix a cv)

def IsActionWitness (TT : Submodule O (Derivation k O O)) {s c : ℕ} (X : Fin s → Derivation k O O) (f : Fin c → O)
    (a : Fin s → Fin c → Fin c → O) : Prop :=
  IsSingularDerivationBasis TT X ∧ IsInvariantCotangentBasis TT f ∧ ∀ j i, X j (f i) - ∑ l, a j i l * f l ∈ maximalIdeal O ^ 2

theorem isStronglyGood_iff_exists_isActionWitness (TT : Submodule O (Derivation k O O)) :
    IsStronglyGood TT ↔ ∃ (s c : ℕ) (X : Fin s → Derivation k O O) (f : Fin c → O) (a : Fin s → Fin c → Fin c → O),
      IsActionWitness TT X f a ∧ ActionMatricesNonNilpotent a := by
  constructor
  · rintro ⟨s, c, X, f, a, h1, h2, h3, h4⟩
    exact ⟨s, c, X, f, a, ⟨h1, h2, h3⟩, h4⟩
  · rintro ⟨s, c, X, f, a, ⟨h1, h2, h3⟩, h4⟩
    exact ⟨s, c, X, f, a, h1, h2, h3, h4⟩

theorem derivation_apply_mem_maximalIdeal_sq {X : Derivation k O O} (hX : ∀ g, X g ∈ maximalIdeal O) :
    ∀ f ∈ maximalIdeal O ^ 2, X f ∈ maximalIdeal O ^ 2 := by
  intro f hf
  rw [pow_two] at hf ⊢
  refine Submodule.mul_induction_on hf ?_ ?_
  · intro a ha b hb
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (Ideal.mul_mem_mul ha (hX b)) (Ideal.mul_mem_mul hb (hX a))
  · intro x y hx hy
    rw [map_add]
    exact add_mem hx hy

theorem maximalIdeal_smul_apply_mem_sq_of_isInvariantCotangentElt' {TT : Submodule O (Derivation k O O)} {Z : Derivation k O O}
    (hZ : Z ∈ maximalIdeal O • TT) {f : O} (hf : IsInvariantCotangentElt TT f) : Z f ∈ maximalIdeal O ^ 2 := by
  refine Submodule.smul_induction_on (p := fun Z => Z f ∈ maximalIdeal O ^ 2) hZ ?_ ?_
  · intro r hr T hT
    rw [Derivation.smul_apply, smul_eq_mul, pow_two]
    exact Ideal.mul_mem_mul hr (hf.2 T hT)
  · intro x y hx hy
    rw [Derivation.add_apply]
    exact add_mem hx hy

theorem derivation_finsetSum_apply {ι : Type*} (s : Finset ι) (D : ι → Derivation k O O) (a : O) :
    (∑ j ∈ s, D j) a = ∑ j ∈ s, D j a := by
  rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]; rfl

abbrev residueMapToAlgClosure (O : Type*) [CommRing O] [IsLocalRing O] : O →+* AlgebraicClosure (ResidueField O) :=
  (algebraMap (ResidueField O) (AlgebraicClosure (ResidueField O))).comp (residue O)

theorem residueMapToAlgClosure_eq_zero_of_mem {x : O} (hx : x ∈ maximalIdeal O) : residueMapToAlgClosure O x = 0 := by
  simp [residueMapToAlgClosure, (residue_eq_zero_iff x).2 hx]

theorem residueActionMatrix_apply {s c : ℕ} (a : Fin s → Fin c → Fin c → O) (cv : Fin s → AlgebraicClosure (ResidueField O))
    (i l : Fin c) : residueActionMatrix a cv i l = ∑ j, cv j * residueMapToAlgClosure O (a j i l) := by
  simp [residueActionMatrix, Matrix.sum_apply, residueMapToAlgClosure]

theorem singularBasisChange_residue_mul_eq_one {TT : Submodule O (Derivation k O O)} {s s' : ℕ}
    {X : Fin s → Derivation k O O} {X' : Fin s' → Derivation k O O} (hX' : IsSingularDerivationBasis TT X')
    (P : Fin s' → Fin s → O) (P' : Fin s → Fin s' → O)
    (hP : ∀ j, X' j - ∑ k, P j k • X k ∈ maximalIdeal O • TT)
    (hP' : ∀ k, X k - ∑ l, P' k l • X' l ∈ maximalIdeal O • TT) (j l : Fin s') :
    ∑ k, residueMapToAlgClosure O (P j k) * residueMapToAlgClosure O (P' k l) = if j = l then 1 else 0 := by
  set β : Fin s' → O := fun l => (if j = l then 1 else 0) - ∑ k, P j k * P' k l with hβ
  have hmem : ∑ l, β l • X' l ∈ maximalIdeal O • TT := by
    have e : ∑ l, β l • X' l = (X' j - ∑ k, P j k • X k) + ∑ k, P j k • (X k - ∑ l, P' k l • X' l) := by
      simp only [hβ, sub_smul, Finset.sum_sub_distrib, smul_sub, Finset.smul_sum, smul_smul, Finset.sum_smul,
        ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [Finset.sum_comm (f := fun x y => (P j y * P' y x) • X' x)]
      abel
    rw [e]
    exact add_mem (hP j) (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hP' k))
  have h := residueMapToAlgClosure_eq_zero_of_mem (hX'.2.2 β hmem l)
  simp only [hβ, map_sub, map_sum, map_mul, sub_eq_zero] at h
  rw [← h]
  split_ifs <;> simp

theorem cotangentBasisChange_residue_mul_eq_one {TT : Submodule O (Derivation k O O)} {c c' : ℕ} {f : Fin c → O} {f' : Fin c' → O}
    (hf : IsInvariantCotangentBasis TT f) (Q : Fin c' → Fin c → O) (Q' : Fin c → Fin c' → O)
    (hQ : ∀ i, f' i - ∑ m, Q i m * f m ∈ maximalIdeal O ^ 2)
    (hQ' : ∀ l, f l - ∑ i, Q' l i * f' i ∈ maximalIdeal O ^ 2) (l m : Fin c) :
    ∑ i, residueMapToAlgClosure O (Q' l i) * residueMapToAlgClosure O (Q i m) = if l = m then 1 else 0 := by
  set β : Fin c → O := fun m => (if l = m then 1 else 0) - ∑ i, Q' l i * Q i m with hβ
  have hmem : ∑ m, β m * f m ∈ maximalIdeal O ^ 2 := by
    have e : ∑ m, β m * f m = (f l - ∑ i, Q' l i * f' i) + ∑ i, Q' l i * (f' i - ∑ m, Q i m * f m) := by
      simp only [hβ, sub_mul, Finset.sum_sub_distrib, mul_sub, Finset.mul_sum, Finset.sum_mul, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, mul_assoc]
      rw [Finset.sum_comm (f := fun x y => Q' l y * (Q y x * f x))]
      abel
    rw [e]
    exact add_mem (hQ' l) (Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hQ i))
  have h := residueMapToAlgClosure_eq_zero_of_mem (hf.2.2 β hmem m)
  simp only [hβ, map_sub, map_sum, map_mul, sub_eq_zero] at h
  rw [← h]
  split_ifs <;> simp

theorem actionMatrix_basisChange_sub_mem_maximalIdeal {TT : Submodule O (Derivation k O O)} {s c s' c' : ℕ}
    {X : Fin s → Derivation k O O} {f : Fin c → O} {a : Fin s → Fin c → Fin c → O}
    {X' : Fin s' → Derivation k O O} {f' : Fin c' → O} {a' : Fin s' → Fin c' → Fin c' → O}
    (hw : IsActionWitness TT X f a) (hw' : IsActionWitness TT X' f' a')
    (P : Fin s' → Fin s → O) (Q : Fin c' → Fin c → O)
    (hP : ∀ j, X' j - ∑ k, P j k • X k ∈ maximalIdeal O • TT)
    (hQ : ∀ i, f' i - ∑ m, Q i m * f m ∈ maximalIdeal O ^ 2) (j : Fin s') (i : Fin c') (m : Fin c) :
    ∑ l, a' j i l * Q l m - ∑ l, Q i l * ∑ k, P j k * a k l m ∈ maximalIdeal O := by
  obtain ⟨hX, hf, ha⟩ := hw
  obtain ⟨hX', hf', ha'⟩ := hw'
  set π := Ideal.Quotient.mk (maximalIdeal O ^ 2) with hπ
  have q0 : ∀ x, x ∈ maximalIdeal O ^ 2 → π x = 0 := fun x hx => Ideal.Quotient.eq_zero_iff_mem.2 hx
  have qeq : ∀ x y, x - y ∈ maximalIdeal O ^ 2 → π x = π y := fun x y h => by
    rw [← sub_eq_zero, ← map_sub]; exact q0 _ h
  have sq : ∀ x y, x ∈ maximalIdeal O → y ∈ maximalIdeal O → x * y ∈ maximalIdeal O ^ 2 := fun x y hx hy => by
    rw [pow_two]; exact Ideal.mul_mem_mul hx hy

  have e1 : π (X' j (f' i)) = ∑ l, π (a' j i l) * π (f' l) := by
    rw [qeq _ _ (ha' j i)]; simp
  have e2 : ∀ l, π (f' l) = ∑ m, π (Q l m) * π (f m) := fun l => by
    rw [qeq _ _ (hQ l)]; simp
  have e3 : π (X' j (f' i)) = ∑ l, π (Q i l) * π (X' j (f l)) := by
    have h1 : X' j (f' i) - X' j (∑ l, Q i l * f l) ∈ maximalIdeal O ^ 2 := by
      rw [← map_sub]; exact derivation_apply_mem_maximalIdeal_sq (hX'.1 j).2 _ (hQ i)
    rw [qeq _ _ h1, map_sum]
    simp only [Derivation.leibniz, smul_eq_mul, map_sum, map_add, map_mul]
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun l _ => ?_
    have h0 : π (f l) * π (X' j (Q i l)) = 0 := by
      rw [← map_mul]; exact q0 _ (sq _ _ (hf.1 l).1 ((hX'.1 j).2 _))
    rw [h0, add_zero, sub_self]
  have e4 : ∀ l, π (X' j (f l)) = ∑ k, π (P j k) * π (X k (f l)) := fun l => by
    have h1 : X' j (f l) - (∑ k, P j k • X k) (f l) ∈ maximalIdeal O ^ 2 := by
      rw [← Derivation.sub_apply]; exact maximalIdeal_smul_apply_mem_sq_of_isInvariantCotangentElt' (hP j) (hf.1 l)
    rw [qeq _ _ h1, derivation_finsetSum_apply, map_sum]
    simp [Derivation.smul_apply]
  have e5 : ∀ k l, π (X k (f l)) = ∑ m, π (a k l m) * π (f m) := fun k l => by
    rw [qeq _ _ (ha k l)]; simp

  set d : Fin c → O := fun m => ∑ l, a' j i l * Q l m - ∑ l, Q i l * ∑ k, P j k * a k l m with hd
  have hmem : ∑ m, d m * f m ∈ maximalIdeal O ^ 2 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change π _ = 0
    have lhs : π (∑ m, d m * f m) = π (X' j (f' i)) - π (X' j (f' i)) := by
      conv_rhs => arg 1; rw [e1]
      conv_rhs => arg 2; rw [e3]
      simp only [e2, e4, e5, hd, map_sum, map_sub, map_mul, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum,
        Finset.sum_mul, mul_assoc]
      congr 1
      · rw [Finset.sum_comm]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_comm]
    rw [lhs, sub_self]
  exact hf.2.2 d hmem m

theorem actionMatricesNonNilpotent_of_isActionWitness {TT : Submodule O (Derivation k O O)} {s c s' c' : ℕ}
    {X : Fin s → Derivation k O O} {f : Fin c → O} {a : Fin s → Fin c → Fin c → O}
    {X' : Fin s' → Derivation k O O} {f' : Fin c' → O} {a' : Fin s' → Fin c' → Fin c' → O}
    (hw : IsActionWitness TT X f a) (hw' : IsActionWitness TT X' f' a') (h : ActionMatricesNonNilpotent a) : ActionMatricesNonNilpotent a' := by
  have hP : ∀ j, ∃ p : Fin s → O, X' j - ∑ k, p k • X k ∈ maximalIdeal O • TT := fun j =>
    hw.1.2.1 _ (hw'.1.1 j)
  choose P hP using hP
  have hP' : ∀ k, ∃ p : Fin s' → O, X k - ∑ l, p l • X' l ∈ maximalIdeal O • TT := fun k =>
    hw'.1.2.1 _ (hw.1.1 k)
  choose P' hP' using hP'
  have hQ : ∀ i, ∃ q : Fin c → O, f' i - ∑ l, q l * f l ∈ maximalIdeal O ^ 2 := fun i => hw.2.1.2.1 _ (hw'.2.1.1 i)
  choose Q hQ using hQ
  have hQ' : ∀ l, ∃ q : Fin c' → O, f l - ∑ i, q i * f' i ∈ maximalIdeal O ^ 2 := fun l =>
    hw'.2.1.2.1 _ (hw.2.1.1 l)
  choose Q' hQ' using hQ'
  have hPP := singularBasisChange_residue_mul_eq_one hw'.1 P P' hP hP'
  have hQQ := cotangentBasisChange_residue_mul_eq_one hw.2.1 Q Q' hQ hQ'
  have hrel : ∀ j i m, ∑ l, residueMapToAlgClosure O (a' j i l) * residueMapToAlgClosure O (Q l m) =
      ∑ l, residueMapToAlgClosure O (Q i l) * ∑ k, residueMapToAlgClosure O (P j k) * residueMapToAlgClosure O (a k l m) := fun j i m => by
    have := residueMapToAlgClosure_eq_zero_of_mem (actionMatrix_basisChange_sub_mem_maximalIdeal hw hw' P Q hP hQ j i m)
    simpa [map_sub, map_sum, map_mul, sub_eq_zero] using this
  intro cv' hcv' hnil
  set cv : Fin s → AlgebraicClosure (ResidueField O) := fun k => ∑ j, cv' j * residueMapToAlgClosure O (P j k) with hcv
  have hcv0 : cv ≠ 0 := by
    intro h0
    apply hcv'
    funext l
    have : ∑ k, cv k * residueMapToAlgClosure O (P' k l) = cv' l := by
      simp only [hcv, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, hPP, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [← this, h0]
    simp
  set Qb : Matrix (Fin c') (Fin c) (AlgebraicClosure (ResidueField O)) := Matrix.of fun i m => residueMapToAlgClosure O (Q i m)
  set Qb' : Matrix (Fin c) (Fin c') (AlgebraicClosure (ResidueField O)) := Matrix.of fun l i => residueMapToAlgClosure O (Q' l i)
  have hQQb : Qb' * Qb = 1 := by
    ext l m
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact hQQ l m
  have hcomm : residueActionMatrix a' cv' * Qb = Qb * residueActionMatrix a cv := by
    ext i m
    have lhs : (residueActionMatrix a' cv' * Qb) i m = ∑ j, cv' j * ∑ l, residueMapToAlgClosure O (a' j i l) * residueMapToAlgClosure O (Q l m) := by
      simp only [Matrix.mul_apply, residueActionMatrix_apply, Qb, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    have rhs : (Qb * residueActionMatrix a cv) i m =
        ∑ l, ∑ k, ∑ j, cv' j * (residueMapToAlgClosure O (Q i l) * (residueMapToAlgClosure O (P j k) * residueMapToAlgClosure O (a k l m))) := by
      simp only [Matrix.mul_apply, residueActionMatrix_apply, Qb, Matrix.of_apply, hcv, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
    have mid : ∑ j, cv' j * ∑ l, residueMapToAlgClosure O (a' j i l) * residueMapToAlgClosure O (Q l m) =
        ∑ j, ∑ l, ∑ k, cv' j * (residueMapToAlgClosure O (Q i l) * (residueMapToAlgClosure O (P j k) * residueMapToAlgClosure O (a k l m))) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hrel j i m, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [Finset.mul_sum, Finset.mul_sum]
    rw [lhs, rhs, mid, Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_comm
  obtain ⟨n, hn⟩ := hnil
  have hpow : ∀ n : ℕ, residueActionMatrix a' cv' ^ n * Qb = Qb * residueActionMatrix a cv ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, Matrix.mul_assoc, hcomm, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, ← pow_succ]
  apply h cv hcv0
  refine ⟨n, ?_⟩
  have h1 : Qb * residueActionMatrix a cv ^ n = 0 := by rw [← hpow, hn, Matrix.zero_mul]
  calc residueActionMatrix a cv ^ n = (Qb' * Qb) * residueActionMatrix a cv ^ n := by rw [hQQb, one_mul]
    _ = 0 := by rw [Matrix.mul_assoc, h1, Matrix.mul_zero]

theorem isStronglyGood_iff_actionMatricesNonNilpotent {TT : Submodule O (Derivation k O O)} {s c : ℕ}
    {X : Fin s → Derivation k O O} {f : Fin c → O} {a : Fin s → Fin c → Fin c → O}
    (hw : IsActionWitness TT X f a) : IsStronglyGood TT ↔ ActionMatricesNonNilpotent a := by
  rw [isStronglyGood_iff_exists_isActionWitness]
  constructor
  · rintro ⟨s', c', X', f', a', hw', h⟩
    exact actionMatricesNonNilpotent_of_isActionWitness hw' hw h
  · intro h
    exact ⟨s, c, X, f, a, hw, h⟩

section KForm

variable {K : Type*} [Field K] [IsAlgClosed K] [Algebra K O]

theorem residueMapToAlgClosure_comp_algebraMap_bijective (hsurj : Function.Surjective ((residue O).comp (algebraMap K O))) :
    Function.Bijective ((residueMapToAlgClosure O).comp (algebraMap K O)) := by
  apply IsAlgClosed.ringHom_bijective_of_isIntegral
  have h1 : ((residue O).comp (algebraMap K O)).IsIntegral := RingHom.isIntegral_of_surjective _ hsurj
  have h2 : (algebraMap (ResidueField O) (AlgebraicClosure (ResidueField O))).IsIntegral := fun x =>
    Algebra.IsIntegral.isIntegral x
  change ((algebraMap (ResidueField O) (AlgebraicClosure (ResidueField O))).comp
    ((residue O).comp (algebraMap K O))).IsIntegral
  exact RingHom.IsIntegral.trans _ _ h1 h2

theorem matrix_isNilpotent_map_iff {L : Type*} [Field L] {c : ℕ} (ψ : K →+* L) (M : Matrix (Fin c) (Fin c) K) :
    IsNilpotent (M.map ψ) ↔ IsNilpotent M := by
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have : (M ^ n).map ψ = 0 := by rw [← RingHom.mapMatrix_apply, map_pow, RingHom.mapMatrix_apply, hn]
    ext i l
    have := congrFun (congrFun this i) l
    simpa using this
  · rintro ⟨n, hn⟩
    exact ⟨n, by rw [← RingHom.mapMatrix_apply, ← map_pow, hn, map_zero]⟩

theorem actionMatricesNonNilpotent_iff_of_residueField_isAlgClosed (hsurj : Function.Surjective ((residue O).comp (algebraMap K O))) {s c : ℕ}
    (a : Fin s → Fin c → Fin c → O) (A : Fin s → Matrix (Fin c) (Fin c) K)
    (ha : ∀ j i l, a j i l - algebraMap K O (A j i l) ∈ maximalIdeal O) :
    ActionMatricesNonNilpotent a ↔ ∀ cv : Fin s → K, cv ≠ 0 → ¬ IsNilpotent (∑ j, cv j • A j) := by
  set ψ : K →+* AlgebraicClosure (ResidueField O) := (residueMapToAlgClosure O).comp (algebraMap K O) with hψ
  have hbij := residueMapToAlgClosure_comp_algebraMap_bijective (O := O) hsurj
  have hφa : ∀ j i l, residueMapToAlgClosure O (a j i l) = ψ (A j i l) := fun j i l => by
    have := residueMapToAlgClosure_eq_zero_of_mem (ha j i l)
    rw [map_sub, sub_eq_zero] at this
    simpa [hψ] using this
  have hmat : ∀ cv : Fin s → K, residueActionMatrix a (fun j => ψ (cv j)) = (∑ j, cv j • A j).map ψ := by
    intro cv
    ext i l
    rw [residueActionMatrix_apply, Matrix.map_apply, Matrix.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hφa, Matrix.smul_apply, smul_eq_mul, map_mul]
  constructor
  · intro h cv hcv hnil
    apply h (fun j => ψ (cv j))
    · intro h0
      apply hcv
      funext j
      have := congrFun h0 j
      exact hbij.1 (by simpa using this)
    · rw [hmat]; exact (matrix_isNilpotent_map_iff ψ _).2 hnil
  · intro h cv' hcv' hnil
    choose cv hcv using fun j => hbij.2 (cv' j)
    have hcv'eq : cv' = fun j => ψ (cv j) := funext fun j => (hcv j).symm
    subst hcv'eq
    apply h cv
    · intro h0
      apply hcv'
      funext j
      simp [h0]
    · rw [hmat] at hnil; exact (matrix_isNilpotent_map_iff ψ _).1 hnil

theorem isStronglyGood_iff_of_residueField_isAlgClosed {TT : Submodule O (Derivation k O O)}
    (hsurj : Function.Surjective ((residue O).comp (algebraMap K O))) {s c : ℕ}
    {X : Fin s → Derivation k O O} {f : Fin c → O} (A : Fin s → Matrix (Fin c) (Fin c) K)
    (hw : IsActionWitness TT X f (fun j i l => algebraMap K O (A j i l))) :
    IsStronglyGood TT ↔ ∀ cv : Fin s → K, cv ≠ 0 → ¬ IsNilpotent (∑ j, cv j • A j) := by
  rw [isStronglyGood_iff_actionMatricesNonNilpotent hw]
  exact actionMatricesNonNilpotent_iff_of_residueField_isAlgClosed hsurj _ A fun j i l => by simp

end KForm

end

end Foliation.AllRanks.Local.GoodLocus
