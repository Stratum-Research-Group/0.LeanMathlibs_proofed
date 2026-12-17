import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WeightedHomogeneousSubmodule
open scoped BigOperators

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.WeightedProductChart
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras MvPolynomial

universe u

variable {k Kb K : Type u} [Field k] [Field Kb] [Algebra k Kb] [Field K] [Algebra k K] {N j : ℕ}

def weightComponent (ι : Kb →ₐ[k] K) (β : Fin N → K) (G : TorusGrading k Kb j) (w : Fin N → Fin j → ℤ) (l : Fin j → ℤ) :
    Submodule k K where
  carrier := {x | ∃ l₁ l₂ P Q, P ∈ weightedHomogeneousSubmodule G w l₁ ∧ Q ∈ weightedHomogeneousSubmodule G w l₂ ∧ evalVars ι β Q ≠ 0 ∧ l₁ - l₂ = l ∧
    x = evalVars ι β P / evalVars ι β Q}
  zero_mem' := ⟨l, 0, 0, 1, zero_mem _, one_mem_weightedHomogeneousSubmodule G w, by simp, by simp, by simp⟩
  add_mem' := by
    rintro x y ⟨a, b, P, Q, hP, hQ, hQ0, hab, rfl⟩ ⟨a', b', P', Q', hP', hQ', hQ0', hab', rfl⟩
    have he : a' + b = a + b' := sub_eq_sub_iff_add_eq_add.1 (hab'.trans hab.symm)
    refine ⟨a + b', b + b', P * Q' + P' * Q, Q * Q', add_mem (mul_mem_weightedHomogeneousSubmodule hP hQ') (weightedHomogeneousSubmodule_congr he (mul_mem_weightedHomogeneousSubmodule hP' hQ)),
      mul_mem_weightedHomogeneousSubmodule hQ hQ', by rw [map_mul]; exact mul_ne_zero hQ0 hQ0', by rw [← hab]; abel, ?_⟩
    simp only [map_add, map_mul]
    field_simp
  smul_mem' := by
    rintro c x ⟨a, b, P, Q, hP, hQ, hQ0, hab, rfl⟩
    have hc : algebraMap k Kb c ∈ G.pc 0 := by
      rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ c G.one
    refine ⟨0 + a, b, C (algebraMap k Kb c) * P, Q, mul_mem_weightedHomogeneousSubmodule (C_mem_weightedHomogeneousSubmodule w hc) hP, hQ, hQ0, by rw [zero_add, hab], ?_⟩
    change c • (evalVars ι β P / evalVars ι β Q) = _
    rw [map_mul, evalVars_C, AlgHom.commutes, Algebra.smul_def, mul_div_assoc]

theorem mem_weightComponent {ι : Kb →ₐ[k] K} {β : Fin N → K} {G : TorusGrading k Kb j} {w : Fin N → Fin j → ℤ} {l : Fin j → ℤ}
    {x : K} : x ∈ weightComponent ι β G w l ↔ ∃ l₁ l₂ P Q, P ∈ weightedHomogeneousSubmodule G w l₁ ∧ Q ∈ weightedHomogeneousSubmodule G w l₂ ∧ evalVars ι β Q ≠ 0 ∧ l₁ - l₂ = l ∧
      x = evalVars ι β P / evalVars ι β Q := Iff.rfl

theorem evalVars_mem_weightComponent (ι : Kb →ₐ[k] K) (β : Fin N → K) {G : TorusGrading k Kb j} {w : Fin N → Fin j → ℤ} {l : Fin j → ℤ}
    {P : MvPolynomial (Fin N) Kb} (hP : P ∈ weightedHomogeneousSubmodule G w l) : evalVars ι β P ∈ weightComponent ι β G w l :=
  ⟨l, 0, P, 1, hP, one_mem_weightedHomogeneousSubmodule G w, by simp, by simp, by simp⟩

theorem map_mem_weightComponent (ι : Kb →ₐ[k] K) (β : Fin N → K) {G : TorusGrading k Kb j} (w : Fin N → Fin j → ℤ)
    {l : Fin j → ℤ} {f : Kb} (hf : f ∈ G.pc l) : ι f ∈ weightComponent ι β G w l := by
  simpa using evalVars_mem_weightComponent ι β (C_mem_weightedHomogeneousSubmodule (N := N) w hf)

theorem var_mem_weightComponent (ι : Kb →ₐ[k] K) (β : Fin N → K) (G : TorusGrading k Kb j) (w : Fin N → Fin j → ℤ) (b : Fin N) :
    β b ∈ weightComponent ι β G w (w b) := by
  simpa using evalVars_mem_weightComponent ι β (X_mem_weightedHomogeneousSubmodule G w b)

theorem one_mem_weightComponent (ι : Kb →ₐ[k] K) (β : Fin N → K) (G : TorusGrading k Kb j) (w : Fin N → Fin j → ℤ) :
    (1 : K) ∈ weightComponent ι β G w 0 := by
  simpa using evalVars_mem_weightComponent ι β (one_mem_weightedHomogeneousSubmodule G w)

theorem mul_mem_weightComponent {ι : Kb →ₐ[k] K} {β : Fin N → K} {G : TorusGrading k Kb j} {w : Fin N → Fin j → ℤ} (l l' : Fin j → ℤ)
    (x y : K) (hx : x ∈ weightComponent ι β G w l) (hy : y ∈ weightComponent ι β G w l') : x * y ∈ weightComponent ι β G w (l + l') := by
  obtain ⟨a, b, P, Q, hP, hQ, hQ0, hab, rfl⟩ := hx
  obtain ⟨a', b', P', Q', hP', hQ', hQ0', hab', rfl⟩ := hy
  refine ⟨a + a', b + b', P * P', Q * Q', mul_mem_weightedHomogeneousSubmodule hP hP', mul_mem_weightedHomogeneousSubmodule hQ hQ',
    by rw [map_mul]; exact mul_ne_zero hQ0 hQ0', by rw [← hab, ← hab']; abel, ?_⟩
  simp only [map_mul]
  field_simp

theorem inv_mem_weightComponent {ι : Kb →ₐ[k] K} {β : Fin N → K} {G : TorusGrading k Kb j} {w : Fin N → Fin j → ℤ} (l : Fin j → ℤ)
    (x : K) (hx : x ∈ weightComponent ι β G w l) : x⁻¹ ∈ weightComponent ι β G w (-l) := by
  obtain ⟨a, b, P, Q, hP, hQ, hQ0, hab, rfl⟩ := hx
  by_cases hP0 : evalVars ι β P = 0
  · rw [hP0, zero_div, inv_zero]; exact zero_mem _
  · exact ⟨b, a, Q, P, hQ, hP, hP0, by rw [← hab]; abel, by rw [inv_div]⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.WeightedProductChart
