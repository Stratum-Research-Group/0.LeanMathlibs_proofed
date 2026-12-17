import Mathlib
import Foliation.AllRanks.Local.GoodLocus.IsotropyActionMatrices

namespace Foliation.AllRanks.Local.GoodLocus

open IsLocalRing Statement.RationalCharts

section Intertwine

theorem isNilpotent_iff_of_intertwine {F : Type*} [CommRing F] {c c' : ℕ} {A : Matrix (Fin c) (Fin c) F}
    {A' : Matrix (Fin c') (Fin c') F} {P : Matrix (Fin c') (Fin c) F} {R Q : Matrix (Fin c) (Fin c') F}
    (hPR : P * R = 1) (hint : A' * P = P * A) (hQ : A = Q * P) : IsNilpotent A ↔ IsNilpotent A' := by
  have hpow : ∀ n : ℕ, A' ^ n * P = P * A ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Matrix.mul_assoc, hint, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, ← pow_succ]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    calc A' ^ n = A' ^ n * (P * R) := by rw [hPR, Matrix.mul_one]
      _ = (A' ^ n * P) * R := by rw [Matrix.mul_assoc]
      _ = 0 := by rw [hpow, hn, Matrix.mul_zero, Matrix.zero_mul]
  · rintro ⟨n, hn⟩
    refine ⟨n + 1, ?_⟩
    calc A ^ (n + 1) = (Q * P) * A ^ n := by rw [pow_succ', hQ]
      _ = Q * (A' ^ n * P) := by rw [Matrix.mul_assoc, hpow]
      _ = 0 := by rw [hn, Matrix.zero_mul, Matrix.mul_zero]

end Intertwine

variable {k : Type*} [Field k] {O : Type*} [CommRing O] [Algebra k O] [IsLocalRing O]

theorem residue_smul_cotangentSpace (a : O) (x : CotangentSpace O) : residue O a • x = a • x := by
  rw [← ResidueField.algebraMap_eq, algebraMap_smul]

def conormalSpace (TT : Submodule O (Derivation k O O)) :
    Submodule (ResidueField O) (CotangentSpace O) where
  carrier := {w | ∃ x : maximalIdeal O, IsInvariantCotangentElt TT (x : O) ∧ (maximalIdeal O).toCotangent x = w}
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    refine ⟨x + y, ⟨add_mem hx.1 hy.1, fun X hX => ?_⟩, map_add _ _ _⟩
    simp only [Submodule.coe_add, map_add]; exact add_mem (hx.2 X hX) (hy.2 X hX)
  zero_mem' := ⟨0, ⟨zero_mem _, fun X _ => by simp⟩, map_zero _⟩
  smul_mem' := by
    rintro r _ ⟨x, hx, rfl⟩
    obtain ⟨r0, rfl⟩ := residue_surjective r
    refine ⟨r0 • x, ⟨Ideal.mul_mem_left _ _ hx.1, fun X hX => ?_⟩, ?_⟩
    · simp only [Submodule.coe_smul, smul_eq_mul, Derivation.leibniz]
      exact add_mem (Ideal.mul_mem_left _ _ (hx.2 X hX)) (Ideal.mul_mem_right _ _ hx.1)
    · rw [map_smul, residue_smul_cotangentSpace]

theorem exists_isInvariantCotangentBasis [IsNoetherianRing O] (TT : Submodule O (Derivation k O O)) :
    ∃ (c : ℕ) (f : Fin c → O), IsInvariantCotangentBasis TT f := by
  classical
  let W := conormalSpace TT
  let B := Module.finBasis (ResidueField O) W
  have hB : ∀ i, ∃ x : maximalIdeal O, IsInvariantCotangentElt TT (x : O) ∧
      (maximalIdeal O).toCotangent x = (B i : CotangentSpace O) := fun i => (B i).2
  choose x hx hxB using hB
  refine ⟨_, fun i => (x i : O), fun i => hx i, ?_, ?_⟩
  · intro g hg
    have hw : (maximalIdeal O).toCotangent ⟨g, hg.1⟩ ∈ W := ⟨⟨g, hg.1⟩, hg, rfl⟩
    let w : W := ⟨_, hw⟩
    choose b hb using fun i => residue_surjective (B.repr w i)
    refine ⟨b, ?_⟩
    have hmem : g - ∑ i, b i * (x i : O) ∈ maximalIdeal O :=
      sub_mem hg.1 (sum_mem fun i _ => Ideal.mul_mem_left _ _ (x i).2)
    have h0 : (maximalIdeal O).toCotangent ⟨_, hmem⟩ = 0 := by
      have e : (⟨_, hmem⟩ : maximalIdeal O) = ⟨g, hg.1⟩ - ∑ i, b i • x i := by ext; simp
      rw [e, map_sub, map_sum]
      simp only [map_smul, ← residue_smul_cotangentSpace, hb, hxB]
      have := congrArg Subtype.val (B.sum_repr w)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at this
      rw [this]; exact sub_self _
    exact (Ideal.toCotangent_eq_zero _ _).mp h0
  · intro b hb i
    have hmem : ∑ i, b i * (x i : O) ∈ maximalIdeal O :=
      sum_mem fun i _ => Ideal.mul_mem_left _ _ (x i).2
    have h0 : (maximalIdeal O).toCotangent ⟨_, hmem⟩ = 0 := (Ideal.toCotangent_eq_zero _ _).mpr hb
    have e : (⟨_, hmem⟩ : maximalIdeal O) = ∑ i, b i • x i := by ext; simp
    rw [e, map_sum] at h0
    simp only [map_smul, ← residue_smul_cotangentSpace, hxB] at h0
    have h1 : ∑ i, residue O (b i) • B i = 0 := by
      apply Subtype.ext
      simpa [Submodule.coe_sum] using h0
    have := (Fintype.linearIndependent_iff.mp B.linearIndependent) _ h1 i
    exact (residue_eq_zero_iff _).mp this

theorem residue_coeff_eq_of_isSingularDerivationBasis {TT : Submodule O (Derivation k O O)} {s : ℕ} {X : Fin s → Derivation k O O}
    (hX : IsSingularDerivationBasis TT X) {b b' : Fin s → O}
    (h : ∑ l, b l • X l - ∑ l, b' l • X l ∈ maximalIdeal O • TT) :
    ∀ l, residue O (b l) = residue O (b' l) := by
  intro l
  apply residue_eq_of_sub_mem_maximalIdeal
  have h2 : ∑ l, (b - b') l • X l ∈ maximalIdeal O • TT := by
    have : ∑ l, (b - b') l • X l = ∑ l, b l • X l - ∑ l, b' l • X l := by
      simp [sub_smul, Finset.sum_sub_distrib]
    rw [this]; exact h
  exact hX.2.2 _ h2 l

theorem isActionMatrix_subst {c c0 : ℕ} {f : Fin c → O} {f0 : Fin c0 → O} {Y : Derivation k O O}
    {M : Matrix (Fin c) (Fin c) O} (hM : IsActionMatrix f Y M) {P : Matrix (Fin c) (Fin c0) O}
    (hP : ∀ i, f i - ∑ l, P i l * f0 l ∈ maximalIdeal O ^ 2) :
    ∀ i, Y (f i) - ∑ m, (M * P) i m * f0 m ∈ maximalIdeal O ^ 2 := by
  intro i
  have e : Y (f i) - ∑ m, (M * P) i m * f0 m =
      (Y (f i) - ∑ l, M i l * f l) + ∑ l, M i l * (f l - ∑ m, P l m * f0 m) := by
    simp only [Matrix.mul_apply, mul_sub, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib, mul_assoc]
    rw [Finset.sum_comm (f := fun x y => M i y * (P y x * f0 x))]
    ring
  rw [e]; exact add_mem (hM i) (sum_mem fun l _ => Ideal.mul_mem_left _ _ (hP l))

theorem isActionMatrix_apply_subst {c c0 : ℕ} {f : Fin c → O} {f0 : Fin c0 → O} {Y : Derivation k O O}
    (hY : ∀ g, Y g ∈ maximalIdeal O) (hf0 : ∀ l, f0 l ∈ maximalIdeal O) {M0 : Matrix (Fin c0) (Fin c0) O}
    (hM : IsActionMatrix f0 Y M0) {P : Matrix (Fin c) (Fin c0) O}
    (hP : ∀ i, f i - ∑ l, P i l * f0 l ∈ maximalIdeal O ^ 2) :
    ∀ i, Y (f i) - ∑ m, (P * M0) i m * f0 m ∈ maximalIdeal O ^ 2 := by
  intro i
  have e : Y (f i) - ∑ m, (P * M0) i m * f0 m =
      Y (f i - ∑ l, P i l * f0 l) + ∑ l, (Y (P i l * f0 l) - P i l * Y (f0 l)) +
        ∑ l, P i l * (Y (f0 l) - ∑ m, M0 l m * f0 m) := by
    simp only [map_sub, map_sum, Matrix.mul_apply, mul_sub, Finset.mul_sum, Finset.sum_mul,
      Finset.sum_sub_distrib, mul_assoc]
    rw [Finset.sum_comm (f := fun x y => P i y * (M0 y x * f0 x))]
    ring
  rw [e]
  refine add_mem (add_mem (derivation_mem_sq_of_mem_sq_of_maps_to_maximalIdeal Y hY (hP i)) (sum_mem fun l _ => ?_))
    (sum_mem fun l _ => Ideal.mul_mem_left _ _ (hM l))
  exact derivation_mul_sub_mul_mem_sq Y hY _ (hf0 l)

theorem isInvariantCotangentBasis_change_residue_inverse {TT : Submodule O (Derivation k O O)} {c c0 : ℕ} {f : Fin c → O} {f0 : Fin c0 → O}
    (hf : IsInvariantCotangentBasis TT f) {P : Matrix (Fin c) (Fin c0) O} {R : Matrix (Fin c0) (Fin c) O}
    (hP : ∀ i, f i - ∑ l, P i l * f0 l ∈ maximalIdeal O ^ 2)
    (hR : ∀ l, f0 l - ∑ m, R l m * f m ∈ maximalIdeal O ^ 2) :
    ∀ i m, residue O ((P * R) i m) = residue O ((1 : Matrix (Fin c) (Fin c) O) i m) := by
  intro i
  refine residue_coeff_eq_of_isInvariantCotangentBasis hf ?_
  have h1 : f i - ∑ m, (P * R) i m * f m ∈ maximalIdeal O ^ 2 := by
    have e : f i - ∑ m, (P * R) i m * f m =
        (f i - ∑ l, P i l * f0 l) + ∑ l, P i l * (f0 l - ∑ m, R l m * f m) := by
      simp only [Matrix.mul_apply, mul_sub, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib, mul_assoc]
      rw [Finset.sum_comm (f := fun x y => P i y * (R y x * f x))]
      ring
    rw [e]; exact add_mem (hP i) (sum_mem fun l _ => Ideal.mul_mem_left _ _ (hR l))
  have h2 : ∑ m, (1 : Matrix (Fin c) (Fin c) O) i m * f m = f i := by
    simp [Matrix.one_apply]
  have := h1
  rw [← h2] at this
  have e : ∑ m, (P * R) i m * f m - ∑ m, (1 : Matrix (Fin c) (Fin c) O) i m * f m =
      -(∑ m, (1 : Matrix (Fin c) (Fin c) O) i m * f m - ∑ m, (P * R) i m * f m) := by ring
  rw [e]; exact neg_mem this

theorem isSingularDerivationBasis_change_residue_inverse {TT : Submodule O (Derivation k O O)} {s s0 : ℕ} {X : Fin s → Derivation k O O}
    {X0 : Fin s0 → Derivation k O O} (hX : IsSingularDerivationBasis TT X) {U : Matrix (Fin s) (Fin s0) O}
    {V : Matrix (Fin s0) (Fin s) O}
    (hU : ∀ j, X j - ∑ k, U j k • X0 k ∈ maximalIdeal O • TT)
    (hV : ∀ k, X0 k - ∑ j, V k j • X j ∈ maximalIdeal O • TT) :
    ∀ j i, residue O ((U * V) j i) = residue O ((1 : Matrix (Fin s) (Fin s) O) j i) := by
  intro j
  refine residue_coeff_eq_of_isSingularDerivationBasis hX ?_
  have h1 : X j - ∑ i, (U * V) j i • X i ∈ maximalIdeal O • TT := by
    have e : X j - ∑ i, (U * V) j i • X i =
        (X j - ∑ k, U j k • X0 k) + ∑ k, U j k • (X0 k - ∑ i, V k i • X i) := by
      simp only [Matrix.mul_apply, smul_sub, Finset.smul_sum, Finset.sum_smul, Finset.sum_sub_distrib, smul_smul]
      rw [Finset.sum_comm (f := fun x y => (U j y * V y x) • X x)]
      abel
    rw [e]; exact add_mem (hU j) (sum_mem fun k _ => Submodule.smul_mem _ _ (hV k))
  have h2 : ∑ i, (1 : Matrix (Fin s) (Fin s) O) j i • X i = X j := by
    simp [Matrix.one_apply]
  rw [← h2] at h1
  have e : ∑ i, (U * V) j i • X i - ∑ i, (1 : Matrix (Fin s) (Fin s) O) j i • X i =
      -(∑ i, (1 : Matrix (Fin s) (Fin s) O) j i • X i - ∑ i, (U * V) j i • X i) := by abel
  rw [e]; exact neg_mem h1

theorem isStronglyGood_forall_bases {TT : Submodule O (Derivation k O O)} (hSG : IsStronglyGood TT) {s c : ℕ}
    {X : Fin s → Derivation k O O} {f : Fin c → O} {a : Fin s → Fin c → Fin c → O}
    (hX : IsSingularDerivationBasis TT X) (hf : IsInvariantCotangentBasis TT f)
    (ha : ∀ j i, X j (f i) - ∑ l, a j i l * f l ∈ maximalIdeal O ^ 2) :
    ∀ cv : Fin s → AlgebraicClosure (ResidueField O), cv ≠ 0 →
      ¬ IsNilpotent (∑ j, cv j • Matrix.of (fun i l : Fin c =>
        algebraMap (ResidueField O) (AlgebraicClosure (ResidueField O)) (residue O (a j i l)))) := by
  obtain ⟨s0, c0, X0, f0, a0, hX0, hf0, ha0, hN0⟩ := hSG
  choose U hU using fun j => hX0.2.1 _ (hX.1 j)
  choose V hV using fun k => hX.2.1 _ (hX0.1 k)
  choose P hP using fun i => hf0.2.1 _ (hf.1 i)
  choose R hR using fun l => hf.2.1 _ (hf0.1 l)
  let ψ : O →+* AlgebraicClosure (ResidueField O) := (algebraMap _ _).comp (residue O)
  let Um : Matrix (Fin s) (Fin s0) O := Matrix.of U
  let Vm : Matrix (Fin s0) (Fin s) O := Matrix.of V
  let Pm : Matrix (Fin c) (Fin c0) O := Matrix.of P
  let Rm : Matrix (Fin c0) (Fin c) O := Matrix.of R
  let A : Fin s → Matrix (Fin c) (Fin c) O := fun j => Matrix.of (a j)
  let A0 : Fin s0 → Matrix (Fin c0) (Fin c0) O := fun k => Matrix.of (a0 k)
  let B : Fin s → Matrix (Fin c0) (Fin c0) O := fun j => ∑ k, U j k • A0 k
  have hψ : ∀ x y : O, residue O x = residue O y → ψ x = ψ y := fun x y h => by
    simp only [ψ, RingHom.comp_apply, h]
  have hmap1 : ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) O),
      (∀ i m, residue O (M i m) = residue O ((1 : Matrix (Fin n) (Fin n) O) i m)) → M.map ψ = 1 := by
    intro n M h; ext i m
    rw [Matrix.map_apply, hψ _ _ (h i m)]
    by_cases him : i = m <;> simp [Matrix.one_apply, him]
  have hUV : (Um * Vm).map ψ = 1 := hmap1 _ (isSingularDerivationBasis_change_residue_inverse (U := Um) (V := Vm) hX hU hV)
  have hPR : (Pm * Rm).map ψ = 1 := hmap1 _ (isInvariantCotangentBasis_change_residue_inverse (P := Pm) (R := Rm) hf hP hR)
  have hRP : (Rm * Pm).map ψ = 1 := hmap1 _ (isInvariantCotangentBasis_change_residue_inverse (P := Rm) (R := Pm) hf0 hR hP)
  have hA0 : ∀ k, IsActionMatrix f0 (X0 k) (A0 k) := fun k i => by simpa [A0] using ha0 k i
  have hA : ∀ j, IsActionMatrix f (X j) (A j) := fun j i => by simpa [A] using ha j i
  have hB : ∀ j, IsActionMatrix f0 (X j) (B j) := by
    intro j
    have h1 : IsActionMatrix f0 (∑ k, U j k • X0 k) (B j) := isActionMatrix_sum _ fun k _ => isActionMatrix_smul (hA0 k) (U j k)
    exact isActionMatrix_congr TT hf0.1 h1 (hU j)
  have hint : ∀ j, (A j * Pm).map ψ = (Pm * B j).map ψ := by
    intro j; ext i m
    have h1 := isActionMatrix_subst (P := Pm) (hA j) hP i
    have h2 := isActionMatrix_apply_subst (P := Pm) (hX.1 j).2 (fun l => (hf0.1 l).1) (hB j) hP i
    have h3 := sub_mem h2 h1
    have e : X j (f i) - ∑ m, (Pm * B j) i m * f0 m - (X j (f i) - ∑ m, (A j * Pm) i m * f0 m) =
        ∑ m, (A j * Pm) i m * f0 m - ∑ m, (Pm * B j) i m * f0 m := by ring
    rw [e] at h3
    rw [Matrix.map_apply, Matrix.map_apply]
    exact hψ _ _ (residue_coeff_eq_of_isInvariantCotangentBasis hf0 h3 m)
  intro cv hcv hnil
  let cv0 : Fin s0 → AlgebraicClosure (ResidueField O) := fun k => ∑ j, cv j * ψ (U j k)
  have hcv0 : cv0 ≠ 0 := by
    intro h0; apply hcv; funext i
    have h1 : ∀ j, ((Um * Vm).map ψ) j i = ∑ k, ψ (U j k) * ψ (V k i) := by
      intro j; simp [Matrix.map_apply, Matrix.mul_apply, Um, Vm, map_sum]
    have e : cv i = ∑ k, cv0 k * ψ (V k i) := by
      calc cv i = ∑ j, cv j * (1 : Matrix (Fin s) (Fin s) (AlgebraicClosure (ResidueField O))) j i := by
            simp [Matrix.one_apply]
        _ = ∑ j, cv j * ((Um * Vm).map ψ) j i := by rw [hUV]
        _ = ∑ k, cv0 k * ψ (V k i) := by
            simp only [h1, cv0, Finset.mul_sum, Finset.sum_mul, mul_assoc]
            rw [Finset.sum_comm]
    rw [e]; simp [h0]
  apply hN0 cv0 hcv0
  let M' : Matrix (Fin c) (Fin c) (AlgebraicClosure (ResidueField O)) := ∑ j, cv j • (A j).map ψ
  let M : Matrix (Fin c0) (Fin c0) (AlgebraicClosure (ResidueField O)) := ∑ j, cv j • (B j).map ψ
  have hM'eq : (∑ j, cv j • Matrix.of fun i l : Fin c =>
      algebraMap (ResidueField O) (AlgebraicClosure (ResidueField O)) (residue O (a j i l))) = M' := rfl
  have hmapsum : ∀ j, (B j).map ψ = ∑ k, ψ (U j k) • (A0 k).map ψ := by
    intro j; ext i l; simp [B, Matrix.sum_apply, map_sum]
  have hMeq : M = ∑ k, cv0 k • (A0 k).map ψ := by
    simp only [M, hmapsum, cv0, Finset.smul_sum, smul_smul, Finset.sum_smul]
    rw [Finset.sum_comm]
  have hint' : M' * Pm.map ψ = Pm.map ψ * M := by
    simp only [M', M, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.map_mul, hint]
  have hQ : M = (M * Rm.map ψ) * Pm.map ψ := by
    rw [Matrix.mul_assoc, ← Matrix.map_mul, hRP, Matrix.mul_one]
  have hPR' : Pm.map ψ * Rm.map ψ = 1 := by rw [← Matrix.map_mul]; exact hPR
  have key := (isNilpotent_iff_of_intertwine hPR' hint' hQ).mpr (hM'eq ▸ hnil)
  rw [hMeq] at key
  exact key

end Foliation.AllRanks.Local.GoodLocus
