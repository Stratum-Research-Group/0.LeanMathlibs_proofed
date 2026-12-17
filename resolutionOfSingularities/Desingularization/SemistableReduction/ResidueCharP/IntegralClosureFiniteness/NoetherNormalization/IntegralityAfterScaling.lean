import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.IntegralClosureFiniteness.NoetherNormalization.CommonDenominators

namespace Desingularization.SemistableReduction.LevelIdeals.GaussRingFiniteness

theorem exists_pow_mul_isIntegralElem_comp {R A K : Type*} [CommRing R] [CommRing A] [CommRing K] (φ : R →+* A) (g : A →+* K) (r : A)
    (hri : φ.IsIntegralElem r) (hrx : ∀ y, ∃ k : ℕ, φ.IsIntegralElem (r ^ k * y)) (x : K) (hx : g.IsIntegralElem x) :
    ∃ k : ℕ, (g.comp φ).IsIntegralElem (g (r ^ k) * x) := by
  letI : Algebra R A := φ.toAlgebra
  let IC : Subalgebra R A := integralClosure R A
  let f : IC →+* A := IC.val.toRingHom
  let r' : IC := ⟨r, hri⟩
  obtain ⟨m, ⟨k, rfl⟩, hm⟩ := exists_mul_isIntegralElem_comp_of_denominators f g (Submonoid.powers r')
    (by
      intro y
      obtain ⟨k, hk⟩ := hrx y
      exact ⟨r' ^ k, ⟨k, rfl⟩, ⟨⟨r ^ k * y, hk⟩, by simp [f, r']⟩⟩) x hx
  refine ⟨k, ?_⟩
  letI : Algebra R K := (g.comp φ).toAlgebra
  letI : Algebra IC K := (g.comp f).toAlgebra
  haveI : IsScalarTower R IC K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h1 : IsIntegral IC (g (r ^ k) * x) := by
    have e : g (f (r' ^ k)) = g (r ^ k) := by simp [f, r']
    rw [← e]; exact hm
  exact isIntegral_trans (R := R) (A := IC) _ h1

end Desingularization.SemistableReduction.LevelIdeals.GaussRingFiniteness
