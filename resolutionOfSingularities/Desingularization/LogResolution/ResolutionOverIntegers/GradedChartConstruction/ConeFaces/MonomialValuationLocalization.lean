import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.ConeFaces.ToricNormalityDefs
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialValuation
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.ToricNormality
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.NonnegOrthant
universe u

namespace MonomialLocalization
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem unitMonomial_add {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : unitMonomial e (a + b) = unitMonomial e a * unitMonomial e b := by
  unfold unitMonomial; simp [zpow_add, Finset.prod_mul_distrib]

theorem unitMonomial_single {r : ℕ} (e : Fin r → Kˣ) (i : Fin r) : unitMonomial e (Pi.single i 1) = (e i : K) := by
  unfold unitMonomial
  rw [Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simp

theorem isUnitIn_mul {R : Subalgebra k K} {x y : K} (hx : IsUnitIn R x) (hy : IsUnitIn R y) : IsUnitIn R (x * y) :=
  ⟨R.mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact R.mul_mem hx.2.2 hy.2.2⟩

theorem isUnitIn_one (R : Subalgebra k K) : IsUnitIn R 1 := ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

theorem isUnitIn_pow {R : Subalgebra k K} {x : K} (hx : IsUnitIn R x) (n : ℕ) : IsUnitIn R (x ^ n) := by
  induction n with
  | zero => simpa using isUnitIn_one R
  | succ n ih => rw [pow_succ]; exact isUnitIn_mul ih hx

theorem unitMonomial_eq_prod_pow_of_mem_nonnegOrthant {r : ℕ} (e : Fin r → Kˣ) {q : Fin r → ℤ} (hq : q ∈ nonnegOrthant r) :
    unitMonomial e q = ∏ i, (e i : K) ^ (q i).toNat := by
  unfold unitMonomial
  rw [Units.coe_prod]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [Units.val_zpow_eq_zpow_val, ← zpow_natCast, Int.toNat_of_nonneg (hq i)]

theorem isUnitIn_unitMonomial {R : Subalgebra k K} {r : ℕ} (e : Fin r → Kˣ) {q : Fin r → ℤ} (hq : q ∈ nonnegOrthant r)
    (h : ∀ i, 0 < q i → IsUnitIn R (e i : K)) : IsUnitIn R (unitMonomial e q) := by
  rw [unitMonomial_eq_prod_pow_of_mem_nonnegOrthant e hq]
  refine Finset.prod_induction _ (IsUnitIn R) (fun a b => isUnitIn_mul) (isUnitIn_one R) (fun i _ => ?_)
  rcases (hq i).lt_or_eq with h1 | h1
  · exact isUnitIn_pow (h i h1) _
  · rw [← h1]; simpa using isUnitIn_one R

theorem addMonoidHom_apply_eq_sum_mul_single {r : ℕ} (lam : (Fin r → ℤ) →+ ℤ) (q : Fin r → ℤ) :
    lam q = ∑ i, q i * lam (Pi.single i 1) := by
  have hq : q = ∑ i, q i • (Pi.single i 1 : Fin r → ℤ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hq]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, smul_eq_mul]

theorem coe_ne_zero_of_not_mem {A : Subalgebra k K} {P : Ideal A} {b : A} (hb : b ∉ P) : (b : K) ≠ 0 :=
  fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact zero_mem _)

theorem le_localizationAt (A : Subalgebra k K) (P : Ideal A) : A ≤ localizationAt A P := fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem exists_eq_div_of_mem_localizationAt {A : Subalgebra k K} {P : Ideal A} (hp : P.IsPrime) {x : K} :
    x ∈ localizationAt A P → ∃ a b : A, b ∉ P ∧ x = a / b := by
  have h1 : (1 : A) ∉ P := (Ideal.ne_top_iff_one P).1 hp.ne_top
  intro hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨b, hb, rfl⟩
    · exact ⟨⟨x, hx⟩, 1, h1, by simp⟩
    · exact ⟨1, b, hb, by simp⟩
  | algebraMap r => exact ⟨algebraMap k A r, 1, h1, by simp⟩
  | add x y _ _ a b =>
    obtain ⟨a, s, hs, rfl⟩ := a; obtain ⟨b, t, ht, rfl⟩ := b
    exact ⟨a * t + s * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, by
      push_cast; rw [div_add_div _ _ (coe_ne_zero_of_not_mem hs) (coe_ne_zero_of_not_mem ht)]⟩
  | mul x y _ _ a b =>
    obtain ⟨a, s, hs, rfl⟩ := a; obtain ⟨b, t, ht, rfl⟩ := b
    exact ⟨a * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, by push_cast; rw [div_mul_div_comm]⟩

theorem isUnitIn_localizationAt_of_not_mem {A : Subalgebra k K} {P : Ideal A} {b : A} (hb : b ∉ P) : IsUnitIn (localizationAt A P) (b : K) :=
  ⟨le_localizationAt A P b.2, coe_ne_zero_of_not_mem hb, Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)⟩

theorem not_isUnitIn_localizationAt_of_memIdeal {A : Subalgebra k K} {P : Ideal A} (hP : P.IsPrime) {x : K} (hx : MemIdeal P x) :
    ¬ IsUnitIn (localizationAt A P) x := by
  obtain ⟨hxA, hxP⟩ := hx
  rintro ⟨-, h0, hinv⟩
  obtain ⟨a, b, hb, hab⟩ := exists_eq_div_of_mem_localizationAt hP hinv
  apply hb
  have hb0 : (b : K) ≠ 0 := coe_ne_zero_of_not_mem hb
  have : b = a * ⟨x, hxA⟩ := Subtype.ext (by
    show (b : K) = a * x
    rw [eq_div_iff hb0] at hab
    rw [← hab]; field_simp)
  rw [this]; exact P.mul_mem_left _ hxP

end MonomialLocalization

end Desingularization.LogResolution.ExistenceOfResolution.Denominators.ToricNormality
