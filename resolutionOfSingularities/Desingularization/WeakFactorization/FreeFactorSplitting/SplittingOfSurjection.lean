import Mathlib
open scoped BigOperators
namespace Desingularization.WeakFactorization.FreeFactorSplitting

theorem exists_splitting_of_surjective {r c : ℕ} (g : (Fin r → ℤ) →+ (Fin c → ℤ)) (hg : Function.Surjective g) :
    ∃ (b : ℕ) (E : (Fin r → ℤ) ≃+ (Fin c → ℤ) × (Fin b → ℤ)), ∀ a, (E a).1 = g a := by
  classical
  let G : (Fin r → ℤ) →ₗ[ℤ] (Fin c → ℤ) := g.toIntLinearMap
  obtain ⟨s, hs⟩ := Module.projective_lifting_property G (LinearMap.id) hg
  have hs' : ∀ y, g (s y) = y := fun y => LinearMap.congr_fun hs y
  obtain ⟨b, B⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin r)) (LinearMap.ker G)
  let φ := B.equivFun
  have hk : ∀ a, a - s (g a) ∈ LinearMap.ker G := by
    intro a
    rw [LinearMap.mem_ker]
    show g (a - s (g a)) = 0
    rw [map_sub, hs', sub_self]
  have hk0 : ∀ k : LinearMap.ker G, g (k : Fin r → ℤ) = 0 := fun k => k.2
  refine ⟨b,
    { toFun := fun a => (g a, φ ⟨a - s (g a), hk a⟩)
      invFun := fun p => s p.1 + ((φ.symm p.2 : LinearMap.ker G) : Fin r → ℤ)
      left_inv := ?_
      right_inv := ?_
      map_add' := ?_ }, fun a => rfl⟩
  · intro a
    simp only [LinearEquiv.symm_apply_apply]
    abel
  · rintro ⟨y, z⟩
    have h1 : g (s y + ((φ.symm z : LinearMap.ker G) : Fin r → ℤ)) = y := by
      rw [map_add, hs', hk0, add_zero]
    ext1
    · exact h1
    · show φ ⟨_, hk _⟩ = z
      have h2 : (⟨s y + ((φ.symm z : LinearMap.ker G) : Fin r → ℤ) -
          s (g (s y + ((φ.symm z : LinearMap.ker G) : Fin r → ℤ))), hk _⟩ : LinearMap.ker G) = φ.symm z := by
        apply Subtype.ext
        simp only [h1]
        abel
      rw [h2, LinearEquiv.apply_symm_apply]
  · intro a a'
    ext1
    · exact map_add g a a'
    · show φ ⟨_, hk _⟩ = φ ⟨_, hk _⟩ + φ ⟨_, hk _⟩
      rw [← map_add]
      congr 1
      apply Subtype.ext
      simp only [Submodule.coe_add, map_add]
      abel

end Desingularization.WeakFactorization.FreeFactorSplitting
