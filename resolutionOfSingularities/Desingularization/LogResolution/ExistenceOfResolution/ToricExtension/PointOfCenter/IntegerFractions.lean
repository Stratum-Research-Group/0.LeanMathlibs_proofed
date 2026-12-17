import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.TrivialPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointOfCenter.IntegerFractions
section
universe u
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K]
variable (M : Submonoid ℤ) [IsLocalization M k]

omit [FaithfulSMul k K] in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointOfCenter.algebraMap_intCast (m : ℤ) : algebraMap k K (algebraMap ℤ k m) = (m : K) := by simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointOfCenter.exists_mul_mem_adjoin_int {t : Set K} {a : K} (ha : a ∈ Algebra.adjoin k t) :
    ∃ a₀ ∈ Algebra.adjoin ℤ t, ∃ m ∈ M, a * (m : K) = a₀ := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx => exact ⟨x, Algebra.subset_adjoin hx, 1, M.one_mem, by simp⟩
  | algebraMap c =>
    obtain ⟨⟨n, m⟩, h⟩ := IsLocalization.surj M c
    refine ⟨(n : K), intCast_mem _ n, m, m.2, ?_⟩
    have := congrArg (algebraMap k K) h
    rw [map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointOfCenter.algebraMap_intCast (k := k), _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointOfCenter.algebraMap_intCast (k := k)] at this
    exact this
  | add x y _ _ hx hy =>
    obtain ⟨a1, h1, m1, hm1, e1⟩ := hx
    obtain ⟨a2, h2, m2, hm2, e2⟩ := hy
    refine ⟨a1 * m2 + a2 * m1, add_mem (mul_mem h1 (intCast_mem _ _)) (mul_mem h2 (intCast_mem _ _)),
      m1 * m2, mul_mem hm1 hm2, ?_⟩
    rw [← e1, ← e2]; push_cast; ring
  | mul x y _ _ hx hy =>
    obtain ⟨a1, h1, m1, hm1, e1⟩ := hx
    obtain ⟨a2, h2, m2, hm2, e2⟩ := hy
    refine ⟨a1 * a2, mul_mem h1 h2, m1 * m2, mul_mem hm1 hm2, ?_⟩
    rw [← e1, ← e2]; push_cast; ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointOfCenter.isUnitIn_intCast (w : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm k K) {m : ℤ} (hm : m ∈ M) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn w.R (m : K) := by
  obtain ⟨u, hu⟩ := IsLocalization.map_units k (⟨m, hm⟩ : M)
  have e : (m : K) * algebraMap k K (↑u⁻¹ : k) = 1 := by
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointOfCenter.algebraMap_intCast (k := k), ← hu, ← map_mul, Units.mul_inv, map_one]
  have h0 : (m : K) ≠ 0 := left_ne_zero_of_mul_eq_one e
  refine ⟨?_, h0, ?_⟩
  · rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointOfCenter.algebraMap_intCast (k := k)]; exact w.R.algebraMap_mem _
  · rw [inv_eq_of_mul_eq_one_right e]; exact w.R.algebraMap_mem _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointOfCenter.valuation_intCast_ne_zero (w : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm k K) {m : ℤ} (hm : m ∈ M) : w.v (m : K) ≠ 0 := fun h =>
  ((w.supp _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointOfCenter.isUnitIn_intCast M w hm).1).1 h) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointOfCenter.isUnitIn_intCast M w hm)

include M in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointOfCenter.exists_finset_adjoin_int_fractions {W : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K} (hW : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalVariety W) (w : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm k K) (hwW : w.R ∈ W) {Rc : Subalgebra k K}
    (hRc : Rc ∈ W) (c : w.IsCentredAt Rc) : ∃ t : Finset K,
      (∀ a ∈ Algebra.adjoin ℤ (t : Set K), a ∈ w.R ∧ w.v a ≤ 1) ∧
      ∀ x ∈ w.R, ∃ a ∈ Algebra.adjoin ℤ (t : Set K), ∃ b ∈ Algebra.adjoin ℤ (t : Set K),
        w.v b ≠ 0 ∧ x = a / b := by
  obtain ⟨A, hA, AR, A1, hx⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointOfCenter.exists_isNormalAffineChart_localization_of_isCentredAt hW w hwW hRc c
  obtain ⟨t, ht⟩ := hA.1
  have sub : ∀ a ∈ Algebra.adjoin ℤ (t : Set K), a ∈ A := by
    have : Algebra.adjoin ℤ (t : Set K) ≤ (Algebra.adjoin k (t : Set K)).restrictScalars ℤ :=
      Algebra.adjoin_le Algebra.subset_adjoin
    intro a ha; rw [← ht]; exact this ha
  refine ⟨t, fun a ha => ⟨AR (sub a ha), A1 a (sub a ha)⟩, fun x hxR => ?_⟩
  obtain ⟨a, ha, b, hb, hbv, rfl⟩ := hx x hxR
  rw [← ht] at ha hb
  obtain ⟨a0, ha0, m1, hm1, e1⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointOfCenter.exists_mul_mem_adjoin_int M ha
  obtain ⟨b0, hb0, m2, hm2, e2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointOfCenter.exists_mul_mem_adjoin_int M hb
  have hbR : b ∈ w.R := AR (ht ▸ hb)
  have b0' : b ≠ 0 := (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointOfCenter.isUnitIn_of_toFun_ne_zero hbR hbv).2.1
  have m1' : (m1 : K) ≠ 0 := (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointOfCenter.isUnitIn_intCast M w hm1).2.1
  have m2' : (m2 : K) ≠ 0 := (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointOfCenter.isUnitIn_intCast M w hm2).2.1
  refine ⟨a0 * m2, mul_mem ha0 (intCast_mem _ _), b0 * m1, mul_mem hb0 (intCast_mem _ _), ?_, ?_⟩
  · rw [← e2, w.mul _ (mul_mem hbR (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointOfCenter.isUnitIn_intCast M w hm2).1) _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointOfCenter.isUnitIn_intCast M w hm1).1,
      w.mul _ hbR _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointOfCenter.isUnitIn_intCast M w hm2).1]
    exact mul_ne_zero (mul_ne_zero hbv (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointOfCenter.valuation_intCast_ne_zero M w hm2)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointOfCenter.valuation_intCast_ne_zero M w hm1)
  · rw [← e1, ← e2]; field_simp

end

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointOfCenter.IntegerFractions
