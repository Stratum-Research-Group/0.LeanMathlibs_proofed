import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionLocalChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricChartProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.AwayNormalization
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation

def extendByZero (r : ℕ) : (Fin r → ℤ) →+ (Fin (r + 1) → ℤ) where
  toFun q := Fin.append q (0 : Fin 1 → ℤ)
  map_zero' := by
    funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [Fin.append_left, Fin.append_right]
  map_add' a b := by
    funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [Fin.append_left, Fin.append_right]

def lastBasisVector (r : ℕ) : Fin (r + 1) → ℤ := Fin.append (0 : Fin r → ℤ) (fun _ => 1)

theorem extendByZero_eq_append {r : ℕ} (q : Fin r → ℤ) : extendByZero r q = Fin.append q (0 : Fin 1 → ℤ) := rfl

theorem eq_extendByZero_add_smul_lastBasisVector {r : ℕ} (x : Fin (r + 1) → ℤ) :
    x = extendByZero r (fun i => x (Fin.castAdd 1 i)) + x (Fin.natAdd r 0) • lastBasisVector r := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [extendByZero_eq_append, lastBasisVector, Fin.append_left]
  · have hj : j = 0 := Subsingleton.elim _ _
    subst hj
    simp [extendByZero_eq_append, lastBasisVector, Fin.append_right]

def cubeMonoid {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (α : Fin r → ℤ) (c₀ : ℕ) : AddSubmonoid (Fin (r + 1) → ℤ) :=
  AddSubmonoid.closure (((Q.map (extendByZero r)) : Set (Fin (r + 1) → ℤ)) ∪ {lastBasisVector r, c₀ • extendByZero r α - lastBasisVector r})

theorem cubeMonoid_fg {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} (hQ : Q.FG) (α : Fin r → ℤ) (c₀ : ℕ) :
    (cubeMonoid Q α c₀).FG :=
  fg_closure_union_of_finite (hQ.map _) (Set.toFinite _)

theorem extendByZero_mem_cubeMonoid {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {α : Fin r → ℤ} {c₀ : ℕ} {q : Fin r → ℤ} (hq : q ∈ Q) :
    extendByZero r q ∈ cubeMonoid Q α c₀ :=
  AddSubmonoid.subset_closure (Or.inl ⟨q, hq, rfl⟩)

theorem lastBasisVector_mem_cubeMonoid {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (α : Fin r → ℤ) (c₀ : ℕ) : lastBasisVector r ∈ cubeMonoid Q α c₀ :=
  AddSubmonoid.subset_closure (Or.inr (Or.inl rfl))

theorem nsmul_extendByZero_sub_lastBasisVector_mem_cubeMonoid {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (α : Fin r → ℤ) (c₀ : ℕ) :
    c₀ • extendByZero r α - lastBasisVector r ∈ cubeMonoid Q α c₀ :=
  AddSubmonoid.subset_closure (Or.inr (Or.inr rfl))

theorem exists_nsmul_extendByZero_sub_mem_cubeMonoid {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {α : Fin r → ℤ} (hα : IsInterior Q α) (c₀ : ℕ) :
    ∀ x ∈ cubeMonoid Q α c₀, ∃ n : ℕ, n • extendByZero r α - x ∈ cubeMonoid Q α c₀ := by
  intro x hx
  induction hx using AddSubmonoid.closure_induction with
  | mem x hx =>
    rcases hx with ⟨q, hq, rfl⟩ | hx | hx
    · obtain ⟨n, hn⟩ := hα.2 q hq
      exact ⟨n, by rw [← map_nsmul, ← map_sub]; exact extendByZero_mem_cubeMonoid hn⟩
    · rw [Set.mem_singleton_iff.1 hx]; exact ⟨c₀, nsmul_extendByZero_sub_lastBasisVector_mem_cubeMonoid Q α c₀⟩
    · rw [Set.mem_singleton_iff.1 hx]; exact ⟨c₀, by rw [sub_sub_cancel]; exact lastBasisVector_mem_cubeMonoid Q α c₀⟩
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨n₁, h₁⟩ := hx
    obtain ⟨n₂, h₂⟩ := hy
    refine ⟨n₁ + n₂, ?_⟩
    have : (n₁ + n₂) • extendByZero r α - (x + y) = (n₁ • extendByZero r α - x) + (n₂ • extendByZero r α - y) := by
      rw [add_nsmul]; abel
    rw [this]; exact AddSubmonoid.add_mem _ h₁ h₂

theorem isToric_saturation_cubeMonoid {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} (hQ : IsToric Q) (α : Fin r → ℤ) (c₀ : ℕ) :
    IsToric (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation (cubeMonoid Q α c₀)) := by
  refine ⟨Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.fg_saturation _ (cubeMonoid_fg hQ.1 α c₀), Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.mem_saturation_of_nsmul_mem _, ?_⟩
  rw [eq_top_iff]
  intro x _
  rw [eq_extendByZero_add_smul_lastBasisVector x]
  refine AddSubgroup.add_mem _ ?_
    (AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.le_saturation _ (lastBasisVector_mem_cubeMonoid Q α c₀))) _)
  have ha : (fun i => x (Fin.castAdd 1 i)) ∈ AddSubgroup.closure (Q : Set (Fin r → ℤ)) := by
    rw [hQ.2.2]; trivial
  have hmap := AddSubgroup.mem_map_of_mem (extendByZero r).toIntLinearMap.toAddMonoidHom ha
  rw [AddMonoidHom.map_closure] at hmap
  refine AddSubgroup.closure_mono ?_ hmap
  rintro _ ⟨q, hq, rfl⟩
  exact Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.le_saturation _ (extendByZero_mem_cubeMonoid hq)

theorem isInterior_saturation_cubeMonoid {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {α : Fin r → ℤ} (hα : IsInterior Q α) (c₀ : ℕ) :
    IsInterior (Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.saturation (cubeMonoid Q α c₀)) (extendByZero r α) := by
  refine ⟨Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.le_saturation _ (extendByZero_mem_cubeMonoid hα.1), fun x hx => ?_⟩
  obtain ⟨N, hN, hNx⟩ := Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.mem_saturation.1 hx
  obtain ⟨n, hn⟩ := exists_nsmul_extendByZero_sub_mem_cubeMonoid hα c₀ _ hNx
  refine ⟨n, Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.MonoidSaturation.mem_saturation.2 ⟨N, hN, ?_⟩⟩
  have : N • (n • extendByZero r α - x) = (n • extendByZero r α - N • x) + ((N - 1) * n) • extendByZero r α := by
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    rw [Nat.add_sub_cancel, smul_sub, smul_smul, show (M + 1) * n = n + M * n by ring, add_nsmul]
    abel
  rw [this]
  exact AddSubmonoid.add_mem _ hn (AddSubmonoid.nsmul_mem _ (extendByZero_mem_cubeMonoid hα.1) _)

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.CubeMonoid
