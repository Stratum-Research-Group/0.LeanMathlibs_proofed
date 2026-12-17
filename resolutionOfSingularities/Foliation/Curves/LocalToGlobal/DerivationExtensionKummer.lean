import Mathlib
import Foliation.Curves.LocalToGlobal.KummerRootsInertia
import Foliation.Algebra.DerivationAlgebraicExtension

namespace Foliation.Curves.LocalToGlobal

open LocalToGlobal

section Field

variable {k K L : Type*} [Field k] [Field K] [Field L] [Algebra k K] [Algebra K L] [Algebra k L]
  [IsScalarTower k K L] [CharZero K]

theorem existsUnique_derivation_extension_of_algebraic [Algebra.IsAlgebraic K L] (D : Derivation k K K) :
    ∃! D' : Derivation k L L, ∀ c : K, D' (algebraMap K L c) = algebraMap K L (D c) := by
  obtain ⟨D', hD', huniq⟩ := Algebra.derivationExtendsUniquelyAlgebraic k K L L ((Algebra.linearMap K L).compDer D)
  refine ⟨D', fun c => ?_, fun D'' h => huniq D'' ?_⟩
  · have := congrArg (fun E : Derivation k K L => E c) hD'
    simpa using this
  · ext c
    simpa using h c

theorem derivation_apply_root_eq (D : Derivation k K K) (D' : Derivation k L L)
    (hD' : ∀ c : K, D' (algebraMap K L c) = algebraMap K L (D c)) {m : ℕ} (hm : m ≠ 0)
    {y : L} (hy : y ≠ 0) {g : K} (hyg : y ^ m = algebraMap K L g) :
    D' y = algebraMap K L (D g / (m * g)) * y := by
  have hg : g ≠ 0 := by
    rintro rfl
    rw [map_zero] at hyg
    exact hy (pow_eq_zero_iff hm |>.mp hyg)
  have h := D'.leibniz_pow y m
  rw [hyg, hD'] at h
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have hmL : ((m' + 1 : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.mpr hm
  have hgL : algebraMap K L g ≠ 0 := (map_ne_zero _).mpr hg
  rw [map_div₀, map_mul, map_natCast, h, ← hyg]
  simp only [Nat.succ_sub_one, nsmul_eq_mul, smul_eq_mul]
  field_simp
  rw [pow_succ]
  ring

def zpowProd {r : ℕ} (G : Fin r → K) (a : Fin r → ℤ) : K := ∏ i, G i ^ a i

theorem kummerMonomial_pow_eq_algebraMap_zpowProd {r : ℕ} (n : Fin r → L) (G : Fin r → K) (m : ℕ)
    (hnm : ∀ i, n i ^ m = algebraMap K L (G i)) (a : Fin r → ℤ) :
    kummerMonomial n a ^ m = algebraMap K L (zpowProd G a) := by
  simp only [kummerMonomial, zpowProd, map_prod, map_zpow₀, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← hnm i, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]

theorem derivation_apply_smul_kummerMonomial (D : Derivation k K K) (D' : Derivation k L L)
    (hD' : ∀ c : K, D' (algebraMap K L c) = algebraMap K L (D c)) {m : ℕ} (hm : m ≠ 0)
    {r : ℕ} (n : Fin r → L) (hn0 : ∀ i, n i ≠ 0) (G : Fin r → K)
    (hnm : ∀ i, n i ^ m = algebraMap K L (G i)) (c : K) (a : Fin r → ℤ) :
    D' (algebraMap K L c * kummerMonomial n a) =
      algebraMap K L (D c + c * (D (zpowProd G a) / (m * zpowProd G a))) * kummerMonomial n a := by
  rw [Derivation.leibniz, hD', derivation_apply_root_eq D D' hD' hm (kummerMonomial_ne_zero hn0 a) (kummerMonomial_pow_eq_algebraMap_zpowProd n G m hnm a),
    smul_eq_mul, smul_eq_mul, map_add, map_mul]
  ring

theorem shifted_derivation_homogeneous (D : Derivation k K K) (D' : Derivation k L L)
    (hD' : ∀ c : K, D' (algebraMap K L c) = algebraMap K L (D c)) {m : ℕ} (hm : m ≠ 0)
    {r : ℕ} (n : Fin r → L) (hn0 : ∀ i, n i ≠ 0) (G : Fin r → K)
    (hnm : ∀ i, n i ^ m = algebraMap K L (G i)) (c0 : Fin r → ℤ) (c : K) (a : Fin r → ℤ) :
    ∃ c' : K, (kummerMonomial n (-c0) • D') (algebraMap K L c * kummerMonomial n a) =
      algebraMap K L c' * kummerMonomial n (a - c0) := by
  refine ⟨D c + c * (D (zpowProd G a) / (m * zpowProd G a)), ?_⟩
  rw [Derivation.smul_apply, derivation_apply_smul_kummerMonomial D D' hD' hm n hn0 G hnm, smul_eq_mul, sub_eq_add_neg,
    kummerMonomial_add hn0]
  ring

theorem derivation_mem_adjoin_roots (D : Derivation k K K) (D' : Derivation k L L)
    (hD' : ∀ c : K, D' (algebraMap K L c) = algebraMap K L (D c)) {m : ℕ} (hm : m ≠ 0)
    {r : ℕ} (n : Fin r → L) (hn0 : ∀ i, n i ≠ 0) (G : Fin r → K)
    (hnm : ∀ i, n i ^ m = algebraMap K L (G i)) {x : L}
    (hx : x ∈ IntermediateField.adjoin K (Set.range n)) :
    D' x ∈ IntermediateField.adjoin K (Set.range n) := by
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [derivation_apply_root_eq D D' hD' hm (hn0 i) (hnm i)]
    exact mul_mem (IntermediateField.algebraMap_mem _ _)
      (IntermediateField.subset_adjoin K (Set.range n) ⟨i, rfl⟩)
  | algebraMap c =>
    rw [hD']
    exact IntermediateField.algebraMap_mem _ _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | inv x hx' hx =>
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem hx') 2)) hx
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)

theorem kummerMonomial_mem_adjoin {r : ℕ} (n : Fin r → L) (a : Fin r → ℤ) :
    kummerMonomial n a ∈ IntermediateField.adjoin K (Set.range n) :=
  prod_mem fun i _ => zpow_mem (IntermediateField.subset_adjoin K (Set.range n) ⟨i, rfl⟩) _

theorem shifted_derivation_preserves_normalization (D : Derivation k K K) (D' : Derivation k L L)
    (hD' : ∀ c : K, D' (algebraMap K L c) = algebraMap K L (D c)) {m : ℕ} (hm : m ≠ 0)
    {r : ℕ} (n : Fin r → L) (hn0 : ∀ i, n i ≠ 0) (G : Fin r → K)
    (hnm : ∀ i, n i ^ m = algebraMap K L (G i)) (c0 : Fin r → ℤ) (Ot Os : Subring L)
    (hOt : ∀ x ∈ Ot, (kummerMonomial n (-c0) • D') x ∈ Ot)
    (hcap : ∀ x, x ∈ Os ↔ x ∈ Ot ∧ x ∈ IntermediateField.adjoin K (Set.range n)) :
    (∀ x ∈ Os, (kummerMonomial n (-c0) • D') x ∈ Os) ∧
    ((∀ i, ∃ g ∈ Ot, (kummerMonomial n (-c0) • D') (n i) = n i * g) →
      ∀ i, ∃ g ∈ Os, (kummerMonomial n (-c0) • D') (n i) = n i * g) := by
  have hK : ∀ x ∈ IntermediateField.adjoin K (Set.range n),
      (kummerMonomial n (-c0) • D') x ∈ IntermediateField.adjoin K (Set.range n) := by
    intro x hx
    rw [Derivation.smul_apply, smul_eq_mul]
    exact mul_mem (kummerMonomial_mem_adjoin n _) (derivation_mem_adjoin_roots D D' hD' hm n hn0 G hnm hx)
  refine ⟨fun x hx => ?_, fun hlog i => ?_⟩
  · obtain ⟨h1, h2⟩ := (hcap x).mp hx
    exact (hcap _).mpr ⟨hOt x h1, hK x h2⟩
  · obtain ⟨g, hg, he⟩ := hlog i
    refine ⟨g, (hcap g).mpr ⟨hg, ?_⟩, he⟩
    have hni : n i ∈ IntermediateField.adjoin K (Set.range n) :=
      IntermediateField.subset_adjoin K (Set.range n) ⟨i, rfl⟩
    have : g = (kummerMonomial n (-c0) • D') (n i) / n i := by
      rw [he, mul_div_cancel_left₀ _ (hn0 i)]
    rw [this]
    exact div_mem (hK _ hni) hni

end Field

end Foliation.Curves.LocalToGlobal
