import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.ConeFaces.ToricNormalityDefs
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.ToricNormality
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SaturatedMonomialChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.AwayToricChart Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.NonnegOrthant

namespace ExponentRestriction

def restrictExponentsHom {n r l : ℕ} (ex : Fin r → Fin n) : ((Fin n → ℤ) × (Fin l → ℤ)) →+ ((Fin r → ℤ) × (Fin l → ℤ)) where
  toFun q := (q.1 ∘ ex, q.2)
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem restrictExponentsHom_apply {n r l : ℕ} (ex : Fin r → Fin n) (q : (Fin n → ℤ) × (Fin l → ℤ)) :
    restrictExponentsHom ex q = (q.1 ∘ ex, q.2) := rfl

theorem eq_zero_of_mem_saturation_of_not_mem {n l : ℕ} (M0 : AddSubmonoid ((Fin n → ℤ) × (Fin l → ℤ))) (xs : Finset (Fin n))
    (hz : ∀ q ∈ M0, ∀ i, i ∉ xs → q.1 i = 0) : ∀ q ∈ saturation M0, ∀ i, i ∉ xs → q.1 i = 0 := by
  rintro q ⟨m, hm, hmq⟩ i hi
  have h1 := hz _ hmq i hi
  have h2 : (m : ℤ) * q.1 i = 0 := by simpa [nsmul_eq_mul] using h1
  rcases mul_eq_zero.mp h2 with h | h
  · exact absurd h (by exact_mod_cast hm.ne')
  · exact h

theorem restrictExponentsHom_mem_saturation_map {n r l : ℕ} (M0 : AddSubmonoid ((Fin n → ℤ) × (Fin l → ℤ))) (ex : Fin r → Fin n)
    (q : (Fin n → ℤ) × (Fin l → ℤ)) (hq : q ∈ saturation M0) : restrictExponentsHom ex q ∈ saturation (M0.map (restrictExponentsHom ex)) := by
  obtain ⟨m, hm, hmq⟩ := hq
  exact ⟨m, hm, by rw [← map_nsmul]; exact AddSubmonoid.mem_map_of_mem _ hmq⟩

theorem exists_mem_saturation_restrictExponentsHom_eq {n r l : ℕ} (M0 : AddSubmonoid ((Fin n → ℤ) × (Fin l → ℤ))) (xs : Finset (Fin n))
    (ex : Fin r → Fin n) (hinj : Function.Injective ex) (hsurj : ∀ i ∈ xs, ∃ j, ex j = i)
    (hz : ∀ q ∈ M0, ∀ i, i ∉ xs → q.1 i = 0) (q' : (Fin r → ℤ) × (Fin l → ℤ))
    (hq : q' ∈ saturation (M0.map (restrictExponentsHom ex))) : ∃ q ∈ saturation M0, restrictExponentsHom ex q = q' := by
  obtain ⟨m, hm, y, hy, hyq⟩ := hq
  refine ⟨(Function.extend ex q'.1 0, q'.2), ⟨m, hm, ?_⟩, ?_⟩
  · have h1 : m • ((Function.extend ex q'.1 0, q'.2) : (Fin n → ℤ) × (Fin l → ℤ)) = y := by
      refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
      · by_cases hi : ∃ j, ex j = i
        · obtain ⟨j, rfl⟩ := hi
          have := congrArg (fun z => z.1 j) hyq
          simp only [restrictExponentsHom_apply, Function.comp_apply] at this
          simp [hinj.extend_apply, this]
        · have hx : i ∉ xs := fun h => hi (hsurj i h)
          simp [Function.extend_apply' _ _ _ hi, hz y hy i hx]
      · have := congrArg (fun z => z.2 j) hyq
        simp only [restrictExponentsHom_apply] at this
        simp [this]
    rw [h1]; exact hy
  · exact Prod.ext (funext fun j => hinj.extend_apply _ _ _) rfl

end ExponentRestriction
end Desingularization.LogResolution.ExistenceOfResolution.Denominators.ToricNormality
