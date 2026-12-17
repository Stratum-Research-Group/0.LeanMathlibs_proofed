import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ValuationOverBlowupPoint
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorWeightZeroRange
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionNormalization
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

namespace FractionSubalgebraValuation
section
variable {k L : Type u} [CommRing k] [Field L] [Algebra k L]

theorem isIntegral_of_pow_mem {S : Subalgebra k L} {g a : L} {n : ℕ} (hn : 0 < n) (ha : a ∈ S) (h : g ^ n = a) :
    IsIntegral S g := by
  refine ⟨Polynomial.X ^ n - Polynomial.C (⟨a, ha⟩ : S), Polynomial.monic_X_pow_sub_C _ hn.ne', ?_⟩
  simp [h]

def fractionSubalgebra (C : Subalgebra k L) : Subalgebra k L where
  carrier := {x | ∃ a ∈ C, ∃ b ∈ C, b ≠ 0 ∧ x = a / b}
  mul_mem' := by
    rintro _ _ ⟨a, ha, b, hb, hb0, rfl⟩ ⟨a', ha', b', hb', hb0', rfl⟩
    exact ⟨a * a', mul_mem ha ha', b * b', mul_mem hb hb', mul_ne_zero hb0 hb0', by rw [div_mul_div_comm]⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, b, hb, hb0, rfl⟩ ⟨a', ha', b', hb', hb0', rfl⟩
    refine ⟨a * b' + a' * b, add_mem (mul_mem ha hb') (mul_mem ha' hb), b * b', mul_mem hb hb',
      mul_ne_zero hb0 hb0', ?_⟩
    rw [div_add_div _ _ hb0 hb0']; ring
  algebraMap_mem' c := ⟨algebraMap k L c, C.algebraMap_mem c, 1, one_mem _, one_ne_zero, by rw [div_one]⟩

theorem div_mem_fractionSubalgebra {C : Subalgebra k L} {x y : L} (hx : x ∈ fractionSubalgebra C) (hy : y ∈ fractionSubalgebra C) : x / y ∈ fractionSubalgebra C := by
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hx
  obtain ⟨a', ha', b', hb', hb0', rfl⟩ := hy
  by_cases ha0 : a' = 0
  · exact ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by simp [ha0]⟩
  · refine ⟨a * b', mul_mem ha hb', b * a', mul_mem hb ha', mul_ne_zero hb0 ha0, ?_⟩
    field_simp
end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [Algebra K K'] [IsScalarTower k K K']

def WeightZeroInBase {j : ℕ} (G' : TorusGrading k K' (j + 1)) : Prop :=
  ∀ (l : Fin (j + 1) → ℤ) (x : K'), x ∈ G'.pc l → l (Fin.last j) = 0 → ∃ c : K, x = algebraMap K K' c

theorem exists_generators_pow_eq_algebraMap_mul_pow (hG : GradingProperties k) {j : ℕ} {G' : TorusGrading k K' (j + 1)} (hW : WeightZeroInBase (K := K) G') {B : Subalgebra k K'}
    (hBc : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart B) (hBi : G'.IsHomogeneous B) {u : K'} (hu : IsUnitIn B u) {du : Fin (j + 1) → ℤ} (hdu : u ∈ G'.pc du)
    {n : ℕ} (hn : du (Fin.last j) = n) :
    ∃ Tg : Set K', Tg.Finite ∧ B = Algebra.adjoin k Tg ∧ ∀ g ∈ Tg, ∃ c : K, ∃ e : ℤ,
      algebraMap K K' c ∈ B ∧ g ^ n = algebraMap K K' c * u ^ e := by
  have : FaithfulSMul k K' := RadiusTorsor.faithfulSMul_of_faithfulSMul (k := k) (K := K) (K' := K')
  obtain ⟨Tg, hfin, hhom, hBeq⟩ := hG.gens hBi hBc.1
  refine ⟨Tg, hfin, hBeq, fun g hg => ?_⟩
  obtain ⟨l, hl⟩ := hhom g hg
  have hy : g ^ n * u ^ (-(l (Fin.last j))) ∈ G'.pc (n • l + (-(l (Fin.last j))) • du) :=
    G'.mul _ _ _ _ (TorsorBlowupDescent.pow_mem_piece G' hl n) (TorsorBlowupDescent.zpow_mem_piece G' hdu _)
  obtain ⟨c, hc⟩ := hW _ _ hy (by simp [hn]; ring)
  have hu0 : u ≠ 0 := hu.2.1
  have hgB : g ∈ B := by rw [hBeq]; exact Algebra.subset_adjoin hg
  refine ⟨c, l (Fin.last j), ?_, ?_⟩
  · rw [← hc]; exact mul_mem (pow_mem hgB n) (TorsorBlowupDescent.zpow_mem_of_inv_mem hu.1 hu.2.2 _)
  · rw [← hc, mul_assoc, ← zpow_add₀ hu0]; simp

theorem adjoin_le_isValuationSubalgebra_of_pow_eq (hB : ChartAxioms k) {B O' : Subalgebra k K'} {Tg : Set K'} (hBeq : B = Algebra.adjoin k Tg) {u : K'}
    {n : ℕ} (hn : 0 < n) {cf : K' → K} {ef : K' → ℤ} (hcf : ∀ g ∈ Tg, g ^ n = algebraMap K K' (cf g) * u ^ ef g)
    (hO' : IsValuationSubalgebra O') (hu1 : u ∈ O') (hu2 : u⁻¹ ∈ O') (hc : ∀ g ∈ Tg, algebraMap K K' (cf g) ∈ O') : B ≤ O' := by
  have : FaithfulSMul k K' := RadiusTorsor.faithfulSMul_of_faithfulSMul (k := k) (K := K) (K' := K')
  rw [hBeq]; apply Algebra.adjoin_le; intro g hg
  exact (hB.val hO').2.1 g (isIntegral_of_pow_mem hn (mul_mem (hc g hg) (TorsorBlowupDescent.zpow_mem_of_inv_mem hu1 hu2 _)) (hcf g hg))

theorem mem_fractionSubalgebra_comapBase (hB : ChartAxioms k) (hG : GradingProperties k) {j : ℕ} (G : TorusGrading k K j) {G' : TorusGrading k K' (j + 1)}
    (hW : WeightZeroInBase (K := K) G') (hKm : ∀ l f, f ∈ G.pc l → algebraMap K K' f ∈ G'.pc (Fin.snoc l 0))
    {B : Subalgebra k K'} (hBc : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart B) (hBi : G'.IsHomogeneous B) {u : K'} (hu : IsUnitIn B u) {du : Fin (j + 1) → ℤ}
    (hdu : u ∈ G'.pc du) {n : ℕ} (hn : du (Fin.last j) = n) (hn0 : 0 < n) :
    ∀ x : K, x ∈ fractionSubalgebra (comapBase (K := K) B) := by
  have : FaithfulSMul k K' := RadiusTorsor.faithfulSMul_of_faithfulSMul (k := k) (K := K) (K' := K')
  have hcomp : ∀ l (y : K), y ∈ G.pc l → y ∈ fractionSubalgebra (comapBase (K := K) B) := by
    intro l y hy
    have hy' := hKm l y hy
    have htop : (⊤ : Subalgebra k K') ∈ spec B := hB.top hBc.2.1
    obtain ⟨h, hhB, ⟨M, hM⟩, hhU, hhy⟩ := hG.denom (S := {1}) hBi htop
      (by rintro f rfl; exact ⟨0, G'.one⟩) ⟨_, hy'⟩ (TorsorBlowupDescent.mem_spanIn_one Algebra.mem_top)
    have hhy' : h * algebraMap K K' y ∈ B := TorsorBlowupDescent.mem_of_mem_spanIn_one hhy
    have hz : h ^ n * u ^ (-(M (Fin.last j))) ∈ G'.pc (n • M + (-(M (Fin.last j))) • du) :=
      G'.mul _ _ _ _ (TorsorBlowupDescent.pow_mem_piece G' hM n) (TorsorBlowupDescent.zpow_mem_piece G' hdu _)
    obtain ⟨z, hzc⟩ := hW _ _ hz (by simp [hn]; ring)
    have hzB : algebraMap K K' z ∈ B := by
      rw [← hzc]; exact mul_mem (pow_mem hhB n) (TorsorBlowupDescent.zpow_mem_of_inv_mem hu.1 hu.2.2 _)
    have hz0 : z ≠ 0 := by
      intro h0; rw [h0, map_zero] at hzc
      exact (mul_ne_zero (pow_ne_zero n hhU.2.1) (zpow_ne_zero _ hu.2.1)) hzc
    have hzy : algebraMap K K' (z * y) ∈ B := by
      rw [map_mul, ← hzc]
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have e : h ^ (m + 1) * u ^ (-(M (Fin.last j))) * algebraMap K K' y =
          h ^ m * u ^ (-(M (Fin.last j))) * (h * algebraMap K K' y) := by ring
      rw [e]; exact mul_mem (mul_mem (pow_mem hhB _) (TorsorBlowupDescent.zpow_mem_of_inv_mem hu.1 hu.2.2 _)) hhy'
    exact ⟨z * y, hzy, z, hzB, hz0, by field_simp⟩
  have hsum : ∀ y ∈ ⨆ l, G.pc l, y ∈ fractionSubalgebra (comapBase (K := K) B) := fun y hy =>
    Submodule.iSup_induction (motive := fun y => y ∈ fractionSubalgebra (comapBase (K := K) B)) _ hy
      (fun l y hy => hcomp l y hy) (zero_mem _) (fun _ _ ha hb => add_mem ha hb)
  intro x
  obtain ⟨a, ha, b, hb, -, rfl⟩ := G.frac x
  exact div_mem_fractionSubalgebra (hsum a ha) (hsum b hb)
end
end FractionSubalgebraValuation
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
