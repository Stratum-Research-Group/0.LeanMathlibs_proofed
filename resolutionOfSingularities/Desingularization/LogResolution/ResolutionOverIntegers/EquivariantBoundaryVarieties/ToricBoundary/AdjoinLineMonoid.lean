import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LogCoordinatesUnit
open scoped BigOperators

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation

universe u

theorem isInterior_saturation_of_forall_nsmul_sub_mem {d : ℕ} {M : AddSubmonoid (Fin d → ℤ)} {a : Fin d → ℤ} (ha : a ∈ M)
    (h : ∀ x ∈ M, ∃ n : ℕ, n • a - x ∈ M) : IsInterior (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation M) a := by
  refine ⟨Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.le_saturation _ ha, fun x hx => ?_⟩
  obtain ⟨N, hN, hNx⟩ := Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.mem_saturation.1 hx
  obtain ⟨n, hn⟩ := h _ hNx
  refine ⟨n, Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.mem_saturation.2 ⟨N, hN, ?_⟩⟩
  have key : N • (n • a - x) = (n • a - N • x) + ((N - 1) * n) • a := by
    obtain ⟨K, rfl⟩ : ∃ K, N = K + 1 := ⟨N - 1, by omega⟩
    rw [Nat.add_sub_cancel, smul_sub, smul_smul, show (K + 1) * n = n + K * n by ring, add_nsmul]
    abel
  rw [key]
  exact AddSubmonoid.add_mem _ hn (AddSubmonoid.nsmul_mem _ ha _)

def adjoinLineMonoid {d : ℕ} (Q : AddSubmonoid (Fin d → ℤ)) (v : Fin (d + 1) → ℤ) : AddSubmonoid (Fin (d + 1) → ℤ) :=
  AddSubmonoid.closure (((Q.map (extendByZero d)) : Set (Fin (d + 1) → ℤ)) ∪ {v, -v})

theorem adjoinLineMonoid_fg {d : ℕ} {Q : AddSubmonoid (Fin d → ℤ)} (hQ : Q.FG) (v : Fin (d + 1) → ℤ) : (adjoinLineMonoid Q v).FG :=
  fg_closure_union_of_finite (hQ.map _) (Set.toFinite _)

theorem extendByZero_mem_adjoinLineMonoid {d : ℕ} {Q : AddSubmonoid (Fin d → ℤ)} {v : Fin (d + 1) → ℤ} {q : Fin d → ℤ} (hq : q ∈ Q) :
    extendByZero d q ∈ adjoinLineMonoid Q v :=
  AddSubmonoid.subset_closure (Or.inl ⟨q, hq, rfl⟩)

theorem mem_adjoinLineMonoid_self {d : ℕ} (Q : AddSubmonoid (Fin d → ℤ)) (v : Fin (d + 1) → ℤ) : v ∈ adjoinLineMonoid Q v :=
  AddSubmonoid.subset_closure (Or.inr (Or.inl rfl))

theorem neg_mem_adjoinLineMonoid {d : ℕ} (Q : AddSubmonoid (Fin d → ℤ)) (v : Fin (d + 1) → ℤ) : -v ∈ adjoinLineMonoid Q v :=
  AddSubmonoid.subset_closure (Or.inr (Or.inr rfl))

theorem zsmul_mem_adjoinLineMonoid {d : ℕ} (Q : AddSubmonoid (Fin d → ℤ)) (v : Fin (d + 1) → ℤ) (n : ℤ) : n • v ∈ adjoinLineMonoid Q v := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [natCast_zsmul]
    exact AddSubmonoid.nsmul_mem _ (mem_adjoinLineMonoid_self Q v) m
  · rw [neg_smul, natCast_zsmul, ← smul_neg]
    exact AddSubmonoid.nsmul_mem _ (neg_mem_adjoinLineMonoid Q v) m

theorem isInterior_saturation_adjoinLineMonoid {d : ℕ} {Q : AddSubmonoid (Fin d → ℤ)} {α : Fin d → ℤ} (hα : IsInterior Q α)
    (v : Fin (d + 1) → ℤ) : IsInterior (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation (adjoinLineMonoid Q v)) (extendByZero d α) := by
  refine isInterior_saturation_of_forall_nsmul_sub_mem (extendByZero_mem_adjoinLineMonoid hα.1) fun x hx => ?_
  induction hx using AddSubmonoid.closure_induction with
  | mem x hx =>
    rcases hx with ⟨q, hq, rfl⟩ | hx | hx
    · obtain ⟨n, hn⟩ := hα.2 q hq
      exact ⟨n, by rw [← map_nsmul, ← map_sub]; exact extendByZero_mem_adjoinLineMonoid hn⟩
    · rw [Set.mem_singleton_iff.1 hx]
      exact ⟨0, by rw [zero_smul, zero_sub]; exact neg_mem_adjoinLineMonoid Q v⟩
    · rw [Set.mem_singleton_iff.1 hx]
      exact ⟨0, by rw [zero_smul, zero_sub, neg_neg]; exact mem_adjoinLineMonoid_self Q v⟩
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨n₁, h₁⟩ := hx
    obtain ⟨n₂, h₂⟩ := hy
    refine ⟨n₁ + n₂, ?_⟩
    have e : (n₁ + n₂) • extendByZero d α - (x + y) = (n₁ • extendByZero d α - x) + (n₂ • extendByZero d α - y) := by
      rw [add_nsmul]; abel
    rw [e]
    exact AddSubmonoid.add_mem _ h₁ h₂

theorem isToric_saturation_adjoinLineMonoid {d : ℕ} {Q : AddSubmonoid (Fin d → ℤ)} (hQ : IsToric Q) {α : Fin d → ℤ}
    (hα : IsInterior Q α) {r : ℕ} (hr : 0 < r) (q₁ : Fin d → ℤ) :
    IsToric (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation (adjoinLineMonoid Q (r • lastBasisVector d - extendByZero d q₁))) := by
  set v := r • lastBasisVector d - extendByZero d q₁ with hv
  refine ⟨Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.fg_saturation _ (adjoinLineMonoid_fg hQ.1 v), Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.mem_saturation_of_nsmul_mem _, ?_⟩
  rw [eq_top_iff]
  intro x _
  obtain ⟨x₀, xT, rfl⟩ : ∃ (x₀ : Fin d → ℤ) (xT : ℤ), x = extendByZero d x₀ + xT • lastBasisVector d := ⟨_, _, eq_extendByZero_add_smul_lastBasisVector x⟩
  obtain ⟨c₁, hc₁, c₂, hc₂, hy⟩ := exists_eq_sub_of_closure_eq_top hQ.2.2 (r • x₀ + xT • q₁)
  obtain ⟨N, hN⟩ := hα.2 c₂ hc₂
  have key : r • extendByZero d x₀ = extendByZero d c₁ - extendByZero d c₂ - xT • extendByZero d q₁ := by
    rw [← map_nsmul, show r • x₀ = c₁ - c₂ - xT • q₁ by rw [← hy]; abel, map_sub, map_sub, map_zsmul]
  obtain ⟨M, hM⟩ : ∃ M, r * N = M + N :=
    ⟨r * N - N, (Nat.sub_add_cancel (Nat.le_mul_of_pos_left N hr)).symm⟩
  have hz : N • extendByZero d α + (extendByZero d x₀ + xT • lastBasisVector d) ∈ Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation (adjoinLineMonoid Q v) := by
    refine Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.mem_saturation.2 ⟨r, hr, ?_⟩
    have e1 : r • (N • extendByZero d α + (extendByZero d x₀ + xT • lastBasisVector d)) =
        extendByZero d (M • α + (c₁ + (N • α - c₂))) + xT • v := by
      rw [map_add, map_add, map_sub, map_nsmul, map_nsmul, hv, smul_add, smul_add, smul_smul, key, hM,
        add_nsmul]
      simp only [← natCast_zsmul]
      module
    rw [e1]
    refine AddSubmonoid.add_mem _ (extendByZero_mem_adjoinLineMonoid ?_) (zsmul_mem_adjoinLineMonoid Q v xT)
    exact Q.add_mem (Q.nsmul_mem hα.1 _) (Q.add_mem hc₁ hN)
  have hN' : N • extendByZero d α ∈ Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation (adjoinLineMonoid Q v) :=
    AddSubmonoid.nsmul_mem _ (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.le_saturation _ (extendByZero_mem_adjoinLineMonoid hα.1)) N
  have e2 : extendByZero d x₀ + xT • lastBasisVector d = (N • extendByZero d α + (extendByZero d x₀ + xT • lastBasisVector d)) - N • extendByZero d α := by abel
  rw [e2]
  exact AddSubgroup.sub_mem _ (AddSubgroup.subset_closure hz) (AddSubgroup.subset_closure hN')

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid
