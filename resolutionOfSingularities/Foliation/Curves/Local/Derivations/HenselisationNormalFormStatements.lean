import Foliation.Curves.Local.Derivations.LocalDerivationStatements
import Foliation.Curves.Local.NormalModule.NewtonApproximation
import Foliation.Algebra.EssentiallyEtaleDefs

universe u

namespace Foliation.Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]

def localizationAtContraction (S : Subalgebra k Ω) : Subalgebra k Ω where
  carrier := {x | ∃ a ∈ S, ∃ s ∈ S, ‖s‖ = 1 ∧ x = a / s}
  mul_mem' := by
    rintro _ _ ⟨a1, ha1, s1, hs1, n1, rfl⟩ ⟨a2, ha2, s2, hs2, n2, rfl⟩
    exact ⟨a1 * a2, S.mul_mem ha1 ha2, s1 * s2, S.mul_mem hs1 hs2, by rw [norm_mul, n1, n2, one_mul],
      by rw [div_mul_div_comm]⟩
  add_mem' := by
    rintro _ _ ⟨a1, ha1, s1, hs1, n1, rfl⟩ ⟨a2, ha2, s2, hs2, n2, rfl⟩
    have h1 : s1 ≠ 0 := by intro h; rw [h, norm_zero] at n1; exact zero_ne_one n1
    have h2 : s2 ≠ 0 := by intro h; rw [h, norm_zero] at n2; exact zero_ne_one n2
    exact ⟨a1 * s2 + s1 * a2, S.add_mem (S.mul_mem ha1 hs2) (S.mul_mem hs1 ha2), s1 * s2,
      S.mul_mem hs1 hs2, by rw [norm_mul, n1, n2, one_mul], by rw [div_add_div _ _ h1 h2]⟩
  algebraMap_mem' c := ⟨algebraMap k Ω c, S.algebraMap_mem c, 1, S.one_mem, norm_one, by rw [div_one]⟩

variable (K : IntermediateField k Ω)

def HenselianFieldNormalForm : Prop :=
  IsStandardSetup K → ∀ (hle : K ≤ algClosureInCompletion K) (h : algClosureInCompletion K), (h : Ω) ∈ henselizationField K → Nonempty (NormalModule.HenselRootForm K (algClosureInCompletion K) hle h)

def HensInLocalIndEtale : Prop :=
  IsStandardSetup K → ∀ S : Subalgebra k Ω, (∀ s ∈ S, ‖s‖ ≤ 1) → IsIntegrallyClosed S →
    ∃ hle : localizationAtContraction S ≤ henselizationIn k (S : Set Ω),
      @Algebra.LocalIndEtale (localizationAtContraction S) (henselizationIn k (S : Set Ω)) _ _
        (Subalgebra.inclusion hle).toRingHom.toAlgebra

end Foliation.Curves.Local.Derivations
