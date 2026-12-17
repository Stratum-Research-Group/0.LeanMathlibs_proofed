import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.GaussNormNonarchimedean
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussNorm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.MonomialExpansion Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.StratumLocalization
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isNonarchimedeanNormOn_le_of_mem_spanIn {R : Subalgebra k K} {N : K → ℝ} (hN : IsNonarchimedeanNormOn R N) {S : Set K} (hS : S ⊆ R) {t : ℝ}
    (ht : 0 ≤ t) (hSt : ∀ s ∈ S, N s ≤ t) : ∀ f ∈ spanIn R S, N f ≤ t := by
  intro f hf
  have key : f ∈ R ∧ N f ≤ t := by
    unfold spanIn at hf
    induction hf using Submodule.span_induction with
    | mem x hx => exact ⟨hS hx, hSt x hx⟩
    | zero => exact ⟨R.zero_mem, by rw [hN.zero]; exact ht⟩
    | add x y _ _ h1 h2 => exact ⟨R.add_mem h1.1 h2.1, (hN.add _ h1.1 _ h2.1).trans (max_le h1.2 h2.2)⟩
    | smul a x _ h1 =>
      refine ⟨R.mul_mem a.2 h1.1, ?_⟩
      show N ((a : K) * x) ≤ t
      rw [hN.mul _ a.2 _ h1.1]
      calc N a * N x ≤ 1 * t := mul_le_mul (hN.le_one _ a.2) h1.2 (hN.nonneg x) zero_le_one
        _ = t := one_mul t
  exact key.2

theorem toFun_unitMonomial_pos {π : IdealSheaf k K} {R : Subalgebra k K} (C : LogCoordinates R (π R)) (hπR : π R ⊆ R) {w : LocalSeminorm k K}
    (hc : w.IsCentredAt R) {g : K} (hgπ : g ∈ π R) (hg : 0 < w.v g) {q : Fin C.r → ℤ} (hq : q ∈ C.Q) :
    0 < w.v (unitMonomial C.e q) := by
  obtain ⟨n, hn⟩ := exists_pow_mem_spanIn_boundaryExponent C hπR hgπ
  obtain ⟨a, ha, hae⟩ := mem_spanIn_singleton.1 hn
  obtain ⟨N, hN⟩ := exists_pow_boundaryExponent_mem_spanIn C hq
  obtain ⟨b, hb, hbe⟩ := mem_spanIn_singleton.1 hN
  have hm0R := unitMonomial_mem_of_mem_monoid C (boundaryExponent_mem C)
  have h1 : w.v (g ^ n) = w.v g ^ n := toFun_pow w (hc.1 (hπR hgπ)) n
  rw [hae, w.mul _ (hc.1 ha) _ (hc.1 hm0R)] at h1
  have hm0 : 0 < w.v (unitMonomial C.e (boundaryExponent C)) := by
    rcases (w.nonneg (unitMonomial C.e (boundaryExponent C))).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at h1; exact absurd h1.symm (pow_pos hg n).ne'
  have h2 : w.v (unitMonomial C.e (boundaryExponent C) ^ N) = w.v (unitMonomial C.e (boundaryExponent C)) ^ N := toFun_pow w (hc.1 hm0R) N
  rw [hbe, w.mul _ (hc.1 hb) _ (hc.1 (unitMonomial_mem_of_mem_monoid C hq))] at h2
  rcases (w.nonneg (unitMonomial C.e q)).lt_or_eq with h | h
  · exact h
  · rw [← h, mul_zero] at h2; exact absurd h2.symm (pow_pos hm0 N).ne'

theorem isMonomialWeight_toFun_unitMonomial {π : IdealSheaf k K} {R : Subalgebra k K} (C : LogCoordinates R (π R)) {w : LocalSeminorm k K} (hc : w.IsCentredAt R)
    (hpos : ∀ q ∈ C.Q, 0 < w.v (unitMonomial C.e q)) : IsMonomialWeight R C.Q C.e (fun q => w.v (unitMonomial C.e q)) where
  pos := hpos
  le1 := fun q hq => (hc.2 _ (unitMonomial_mem_of_mem_monoid C hq)).1
  unit := fun q _ hu => toFun_eq_one_of_isUnitIn hc hu
  mul := fun a ha b hb => by
    show w.v (unitMonomial C.e (a + b)) = w.v (unitMonomial C.e a) * w.v (unitMonomial C.e b)
    rw [unitMonomial_add]; exact w.mul _ (hc.1 (unitMonomial_mem_of_mem_monoid C ha)) _ (hc.1 (unitMonomial_mem_of_mem_monoid C hb))

theorem gaussNorm_eq_toFun_of_mem_boundaryMonoid {π : IdealSheaf k K} {R : Subalgebra k K} (C : LogCoordinates R (π R)) (hR : HasMonomialExpansions R C.Q C.e) {w : LocalSeminorm k K}
    (hc : w.IsCentredAt R) (hW : IsMonomialWeight R C.Q C.e (fun q => w.v (unitMonomial C.e q))) {t : K} (ht : t ∈ boundaryMonoid π R) :
    gaussNorm hR (fun q => w.v (unitMonomial C.e q)) t = w.v t := by
  obtain ⟨a, ha, u, hu, rfl⟩ := C.mono t ht.1 ht.2.1 ht.2.2
  have hN := isNonarchimedeanNormOn_gaussNorm hR hW
  change gaussNorm hR _ (u * unitMonomial C.e a) = w.v (u * unitMonomial C.e a)
  rw [gaussNorm_mul hR hW hu.1 (unitMonomial_mem_of_mem_monoid C ha), hN.eq_one_of_isUnitIn hu, one_mul, gaussNorm_unitMonomial hR hW ha, toFun_unit_mul hc hu (unitMonomial_mem_of_mem_monoid C ha)]
end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.GaussNorm
