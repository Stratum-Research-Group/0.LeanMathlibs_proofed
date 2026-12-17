import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.MonomiallyBounded
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereGermAxioms
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Set
open scoped Pointwise
universe u

section
variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K]

theorem setOf_exists_mul_eq_mul (A B : Set K) : {f | ∃ x ∈ A, ∃ y ∈ B, f = x * y} = A * B := by
  ext f
  simp only [Set.mem_ofPred_eq, Set.mem_mul]
  constructor <;> rintro ⟨x, hx, y, hy, h⟩ <;> exact ⟨x, hx, y, hy, h.symm⟩

theorem idealMul_comm (a b : IdealSheaf Λ K) : idealMul a b = idealMul b a := by
  funext R
  unfold idealMul
  rw [setOf_exists_mul_eq_mul, setOf_exists_mul_eq_mul, mul_comm (a R) (b R)]

theorem idealPow_add_two (a : IdealSheaf Λ K) (n : ℕ) : idealPow a (n + 2) = idealMul (idealPow a (n + 1)) a := by
  funext R
  unfold idealMul idealPow spanIn
  rw [setOf_exists_mul_eq_mul, ← Submodule.span_mul_span, Submodule.span_eq, pow_succ]

theorem idealPow_one_subset (a : IdealSheaf Λ K) (R : Subalgebra Λ K) : idealPow a 1 R ⊆ spanIn R (a R) := by
  intro x hx
  unfold idealPow at hx
  rw [pow_one] at hx
  exact hx

theorem subset_idealPow_one (a : IdealSheaf Λ K) (R : Subalgebra Λ K) : a R ⊆ spanIn R (idealPow a 1 R) := by
  intro x hx
  refine Submodule.subset_span ?_
  unfold idealPow
  rw [pow_one]
  exact Submodule.subset_span hx

variable [FaithfulSMul Λ K]

theorem isMonomiallyBoundedAt_of_subset_of_subset {F : EquivariantBoundaryVariety Λ K 0} {s : StableModel F} {J1 J2 : IdealSheaf Λ K} {w : NormSphere F}
    (h21 : ∀ R0 ∈ F.X, J2 R0 ⊆ spanIn R0 (J1 R0)) (h12 : ∀ R0 ∈ F.X, J1 R0 ⊆ spanIn R0 (J2 R0))
    (h2 : ∀ R0 ∈ F.X, J2 R0 ⊆ R0) (h : IsMonomiallyBoundedAt s J1 w) : IsMonomiallyBoundedAt s J2 w := by
  obtain ⟨R, hR, hc, T, hT, hp, hv⟩ := h
  exact ⟨R, hR, hc, T, hT, fun x hx => hp (pullback_subset_pullback h21 R hx),
    fun m hm => le_trans (hv m hm) (idealNorm_le_of_subset_spanIn h2 h12 w.1)⟩

theorem mem_of_mem_span_pow_succ (a : IdealSheaf Λ K) {R0 : Subalgebra Λ K} (ha : a R0 ⊆ R0) :
    ∀ m : ℕ, ∀ x ∈ (Submodule.span R0 (a R0)) ^ (m + 1), x ∈ R0
  | 0, x, hx => by rw [pow_one] at hx; exact EmptyNormSphere.mem_of_mem_spanIn ha hx
  | m + 1, x, hx => by
    rw [pow_succ] at hx
    exact Submodule.mul_induction_on hx (fun y hy z hz => R0.mul_mem (mem_of_mem_span_pow_succ a ha m y hy)
      (EmptyNormSphere.mem_of_mem_spanIn ha hz)) (fun y z hy hz => R0.add_mem hy hz)

theorem idealPow_subset_self (a : IdealSheaf Λ K) {X : PointSpace Λ K} (ha : ∀ R0 ∈ X, a R0 ⊆ R0) (n : ℕ) (hn : 0 < n) :
    ∀ R0 ∈ X, idealPow a n R0 ⊆ R0 := by
  intro R0 hR0 x hx
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact mem_of_mem_span_pow_succ a (ha R0 hR0) m x hx
end

section
variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K]

theorem isAdmissibleIdeal_idealPow (hM : ModelProperties Λ) (F : EquivariantBoundaryVariety Λ K 0) {a : IdealSheaf Λ K} (ha : F.IsAdmissibleIdeal F.X a) (n : ℕ) :
    F.IsAdmissibleIdeal F.X (idealPow a n) :=
  (hM.qops (hM.self F).1 (isOpenSubspace_self F.var) ha ha).2.2.1 n

theorem isMonomiallyBoundedAt_idealPow_iff_of_mul_iff (hM : ModelProperties Λ) (F : EquivariantBoundaryVariety Λ K 0) (s : StableModel F) (w : NormSphere F)
    (hmul : ∀ a b : IdealSheaf Λ K, F.IsAdmissibleIdeal F.X a → F.IsAdmissibleIdeal F.X b → (IsMonomiallyBoundedAt s (idealMul a b) w ↔ IsMonomiallyBoundedAt s a w ∧ IsMonomiallyBoundedAt s b w))
    (a : IdealSheaf Λ K) (n : ℕ) (ha : F.IsAdmissibleIdeal F.X a) (hn : 0 < n) : IsMonomiallyBoundedAt s (idealPow a n) w ↔ IsMonomiallyBoundedAt s a w := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  clear hn
  induction m with
  | zero =>
    exact ⟨isMonomiallyBoundedAt_of_subset_of_subset (fun R0 _ => subset_idealPow_one a R0) (fun R0 _ => idealPow_one_subset a R0) (subset_of_isAdmissibleIdeal ha),
      isMonomiallyBoundedAt_of_subset_of_subset (fun R0 _ => idealPow_one_subset a R0) (fun R0 _ => subset_idealPow_one a R0)
        (idealPow_subset_self a (subset_of_isAdmissibleIdeal ha) 1 one_pos)⟩
  | succ m ih =>
    rw [idealPow_add_two, hmul _ _ (isAdmissibleIdeal_idealPow hM F ha (m + 1)) ha, ih]
    exact and_self_iff
end

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereGermAxioms
