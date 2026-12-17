import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FiniteLocalBaseChange
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.FiniteBaseChange

section
variable {Λ Λ'' K : Type u} [CommRing Λ] [CommRing Λ''] [Field K] [Algebra Λ K] [Algebra Λ'' Λ] [Algebra Λ'' K]
  [IsScalarTower Λ'' Λ K]

theorem isIntegral_algebraMap (h : IsFiniteLocalBaseChange Λ Λ'' K) (c : Λ) : IsIntegral Λ'' (algebraMap Λ K c) := by
  classical
  obtain ⟨g, hg⟩ := h.fin
  let S : Subalgebra Λ'' K := (⊥ : Subalgebra Λ K).restrictScalars Λ''
  have hS : Subalgebra.toSubmodule S = Submodule.span Λ'' ((fun b => algebraMap Λ K b) '' (g : Set Λ)) := by
    apply le_antisymm
    · intro x hx
      have hx' : x ∈ (⊥ : Subalgebra Λ K) := hx
      obtain ⟨d, rfl⟩ := Algebra.mem_bot.mp hx'
      exact hg d
    · rw [Submodule.span_le]
      rintro _ ⟨b, -, rfl⟩
      exact Subalgebra.algebraMap_mem (⊥ : Subalgebra Λ K) b
  refine IsIntegral.of_mem_of_fg S ?_ _ ?_
  · rw [hS]
    exact ⟨g.image (fun b => algebraMap Λ K b), by rw [Finset.coe_image]⟩
  · exact Subalgebra.algebraMap_mem (⊥ : Subalgebra Λ K) c

theorem algebraMap_mem_of_isIntegrallyClosedIn (h : IsFiniteLocalBaseChange Λ Λ'' K) (R : Subalgebra Λ'' K)
    (hR : ∀ x : K, IsIntegral R x → x ∈ R) (c : Λ) : algebraMap Λ K c ∈ R :=
  hR _ (isIntegral_algebraMap h c).tower_top

def subalgebraOfAlgebraMapMem (R : Subalgebra Λ'' K) (hR : ∀ c : Λ, algebraMap Λ K c ∈ R) : Subalgebra Λ K :=
  { R.toSubsemiring with algebraMap_mem' := hR }

end

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.FiniteBaseChange
