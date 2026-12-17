import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.TraceWeight
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.FieldDecomposition
open Polynomial

namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.WeightFiniteness

variable {κ : Type*} [Field κ] {m : ℕ} {p : ℕ} [Fact p.Prime] [CharP κ p]

theorem finite_of_weightBound {r : ℕ} (bb : Fin r → κ)
    (hspan : ∀ x : κ, ∃ c : Fin r → κ, x = ∑ i, bb i * c i ^ p)
    {K E : Type*} [Field K] [Field E] [Algebra (MvPolynomial (Fin m) κ) K]
    [IsFractionRing (MvPolynomial (Fin m) κ) K] [Algebra K E] [FiniteDimensional K E]
    [Algebra (MvPolynomial (Fin m) κ) E] [IsScalarTower (MvPolynomial (Fin m) κ) K E] [CharP K p] :
    ∃ (n : ℕ) (ε : Module.Basis (Fin n) K E) (Δ : MvPolynomial (Fin m) κ) (c : ℕ), Δ ≠ 0 ∧
      ∀ (N : ℕ) (a : E), weight (κ := κ) (σ := Fin m) N a → ∀ l, ∃ g : MvPolynomial (Fin m) κ,
        algebraMap _ K g = algebraMap _ K Δ * ε.repr a l ∧ g.totalDegree ≤ N + c := by
  classical
  have hp := (Fact.out : p.Prime)
  let L := separableClosure K E
  letI : Algebra (MvPolynomial (Fin m) κ) L :=
    ((algebraMap K L).comp (algebraMap (MvPolynomial (Fin m) κ) K)).toAlgebra
  haveI : IsScalarTower (MvPolynomial (Fin m) κ) K L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : FiniteDimensional K L :=
    Module.Finite.of_injective (L.val.toLinearMap) Subtype.val_injective
  haveI : CharP E p := charP_of_injective_algebraMap (algebraMap K E).injective p
  haveI : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  haveI : ExpChar L p := ExpChar.prime hp
  obtain ⟨n', fb, cs, hcs⟩ := separable_case (κ := κ) (m := m) (K := K) (L := L)
  let ε := Module.finBasis K E
  have hexp : ∀ l, ∃ k, ε l ^ p ^ k ∈ (algebraMap L E).range :=
    fun l => IsPurelyInseparable.pow_mem L p (ε l)
  choose kk hkk using hexp
  let D := Finset.univ.sup kk
  have hq : ∀ l, ∃ t : L, algebraMap L E t = ε l ^ p ^ D := by
    intro l
    obtain ⟨t, ht⟩ := hkk l
    refine ⟨t ^ p ^ (D - kk l), ?_⟩
    rw [map_pow, ht, ← pow_mul, ← pow_add, Nat.add_sub_cancel' (Finset.le_sup (Finset.mem_univ l))]
  choose t ht using hq
  have hfrob : ∀ y : Fin (Module.finrank K E) → K,
      (∑ l, y l • ε l) ^ p ^ D = algebraMap L E (∑ l, y l ^ p ^ D • t l) := by
    intro y
    rw [sum_pow_char_pow, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [_root_.smul_pow, Algebra.smul_def, Algebra.smul_def (y l ^ p ^ D), map_mul, ht l,
      ← IsScalarTower.algebraMap_apply]
  let Am : Fin (Module.finrank K E) → Fin n' → K := fun l j => fb.repr (t l) j
  have hrow : ∀ (y : Fin (Module.finrank K E) → K) j,
      ∑ l, Am l j * y l ^ p ^ D = fb.repr (∑ l, y l ^ p ^ D • t l) j := by
    intro y j
    simp [Am, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, mul_comm]
  have hinj : ∀ y : Fin (Module.finrank K E) → K, (∀ j, ∑ l, Am l j * y l ^ p ^ D = 0) → y = 0 := by
    intro y hy
    have h0 : fb.repr (∑ l, y l ^ p ^ D • t l) = 0 := by
      ext j; rw [← hrow]; exact hy j
    have h1 : ∑ l, y l ^ p ^ D • t l = 0 := fb.repr.injective (h0.trans (map_zero _).symm)
    have h2 : (∑ l, y l • ε l) ^ p ^ D = 0 := by rw [hfrob, h1, map_zero]
    have h3 : ∑ l, y l • ε l = 0 := pow_eq_zero_iff (pow_ne_zero _ hp.ne_zero) |>.1 h2
    funext l
    exact Fintype.linearIndependent_iff.1 ε.linearIndependent y h3 l
  obtain ⟨J, _, b, hb⟩ := Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GradedFiniteGeneration.decompose_degree (ι := Fin r) bb hspan m D
  obtain ⟨Δ, C, hΔ, hbd⟩ := Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GradedFiniteGeneration.denominator_bound (F := K) b D hb Am hinj
  refine ⟨_, ε, Δ, cs + C, hΔ, ?_⟩
  intro N a ha l
  let y := fun l => ε.repr a l
  have hsum : ∑ l, y l • ε l = a := ε.sum_repr a
  have hR : ∀ g : MvPolynomial (Fin m) κ,
      algebraMap L E (algebraMap (MvPolynomial (Fin m) κ) L g) = algebraMap _ E g := by
    intro g
    rw [IsScalarTower.algebraMap_apply (MvPolynomial (Fin m) κ) K E]
    change algebraMap L E (algebraMap K L _) = _
    rw [← IsScalarTower.algebraMap_apply]
  have hwt : weight (κ := κ) (σ := Fin m) (p ^ D * N) (∑ l, y l ^ p ^ D • t l) := by
    obtain ⟨s, f, hf, heq⟩ := ha
    refine ⟨s, fun i => f i ^ p ^ D, fun i => ?_, ?_⟩
    · refine (MvPolynomial.totalDegree_pow _ _).trans ?_
      calc p ^ D * (f i).totalDegree ≤ p ^ D * ((s - i) * N) := Nat.mul_le_mul_left _ (hf i)
        _ = (s - i) * (p ^ D * N) := by ring
    · have hl : algebraMap L E (∑ l, y l ^ p ^ D • t l) = a ^ p ^ D := by rw [← hfrob, hsum]
      apply (algebraMap L E).injective
      rw [map_zero, map_add, map_pow, hl, map_sum]
      simp_rw [map_mul, map_pow, hR, hl]
      rw [pow_right_comm a (p ^ D) s]
      simp_rw [pow_right_comm a (p ^ D), ← mul_pow]
      rw [← sum_pow_char_pow, ← add_pow_char_pow, heq, zero_pow (pow_ne_zero _ hp.ne_zero)]
  choose g hg hgd using hcs (p ^ D * N) _ hwt
  obtain ⟨q', hq', hq'd⟩ := hbd (N + cs) y g (fun j => by rw [hrow, hg j])
    (fun j => (hgd j).trans (by
      have : 1 ≤ p ^ D := Nat.one_le_pow _ _ hp.pos
      have : cs ≤ p ^ D * cs := Nat.le_mul_of_pos_left _ this
      rw [Nat.mul_add]; omega)) l
  exact ⟨q', hq', by rw [← add_assoc]; exact hq'd⟩

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.WeightFiniteness
