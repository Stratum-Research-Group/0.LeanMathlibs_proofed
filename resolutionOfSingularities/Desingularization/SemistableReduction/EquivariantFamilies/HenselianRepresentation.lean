import Desingularization.SemistableReduction.EquivariantFamilies.HenselizationFunctions
universe u
namespace Desingularization.SemistableReduction.EquivariantActions
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions

namespace HenselianRepresentableSubalgebra
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def henselianRepresentableSubalgebra (A : Subalgebra k Ω) (g : Ω ≃ₐ[k] Ω) : Subalgebra k Ω where
  carrier := {x | ∃ F, Desingularization.HenselianFunctions.IsHenselianFunction (HenselianRepresentation.idealNormLtOne A) F ∧ F (A.val : A →+* Ω) = g x}
  mul_mem' := by
    rintro x y ⟨F, ⟨a, hF⟩, hFx⟩ ⟨F', ⟨b, hF'⟩, hFy⟩
    exact ⟨_, ⟨_, Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_mul hF hF'⟩, by simp only [map_mul, hFx, hFy]⟩
  add_mem' := by
    rintro x y ⟨F, ⟨a, hF⟩, hFx⟩ ⟨F', ⟨b, hF'⟩, hFy⟩
    exact ⟨_, ⟨_, Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_add hF hF'⟩, by simp only [map_add, hFx, hFy]⟩
  algebraMap_mem' c := ⟨fun π => π (algebraMap k A c), ⟨_, Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_apply _⟩, by
    show ((algebraMap k A c : A) : Ω) = g (algebraMap k Ω c)
    rw [AlgEquiv.commutes]; rfl⟩

theorem isHenselianFunction_eq_of_eq_val [CompleteSpace Ω] [IsAlgClosed Ω] (A : Subalgebra k Ω) (hA : ∀ f ∈ A, ‖f‖ ≤ 1)
    (hIC : IsIntegrallyClosed A) (χ : A →+* Ω) (hχ : Desingularization.HenselianFunctions.IsAdmissible (HenselianRepresentation.idealNormLtOne A) χ) {F F' : (A →+* Ω) → Ω}
    (hF : Desingularization.HenselianFunctions.IsHenselianFunction (HenselianRepresentation.idealNormLtOne A) F) (hF' : Desingularization.HenselianFunctions.IsHenselianFunction (HenselianRepresentation.idealNormLtOne A) F')
    (h : F (A.val : A →+* Ω) = F' (A.val : A →+* Ω)) : F χ = F' χ := by
  obtain ⟨a, ha⟩ := hF
  obtain ⟨b, hb⟩ := hF'
  have hD := Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_add ha (Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_neg hb)
  have := henselianFunctionIdentityPrinciple_of_closureProperties Desingularization.HenselianFunctions.henselian_function_axioms A Ω (HenselianRepresentation.idealNormLtOne A) inferInstance hIC (LocalHenselianPoint.normLtOneIdeal_isPrime hA) _ ⟨_, hD⟩
    (A.val : A →+* Ω) (LocalHenselianPoint.isAdmissible_val hA) Subtype.val_injective (by simp only [h, add_neg_cancel]) χ hχ
  simpa only [← sub_eq_add_neg, sub_eq_zero] using this

end HenselianRepresentableSubalgebra
open Desingularization.SemistableReduction.EquivariantActions.HenselianRepresentableSubalgebra

theorem existsHomOfHenselianRepresentation {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    [CompleteSpace Ω] [IsAlgClosed Ω] : HenselianRepresentation.ExistsHomOfHenselianRepresentation.{u} k Ω := by
  classical
  intro A hA hIC g Hs hHs χ hχ
  have hle : Algebra.adjoin k Hs ≤ henselianRepresentableSubalgebra A g := Algebra.adjoin_le fun h hh => hHs h hh
  have hrep : ∀ h : Algebra.adjoin k Hs, ∃ F, Desingularization.HenselianFunctions.IsHenselianFunction (HenselianRepresentation.idealNormLtOne A) F ∧ F (A.val : A →+* Ω) = g h :=
    fun h => hle h.2
  let Γf : Algebra.adjoin k Hs → Ω := fun h => Classical.choose (hrep h) (χ : A →+* Ω)
  have hHF : ∀ h, Desingularization.HenselianFunctions.IsHenselianFunction (HenselianRepresentation.idealNormLtOne A) (Classical.choose (hrep h)) :=
    fun h => (Classical.choose_spec (hrep h)).1
  have hval : ∀ h, Classical.choose (hrep h) (A.val : A →+* Ω) = g h :=
    fun h => (Classical.choose_spec (hrep h)).2
  have hΓ : ∀ (h : Algebra.adjoin k Hs) (F : (A →+* Ω) → Ω), Desingularization.HenselianFunctions.IsHenselianFunction (HenselianRepresentation.idealNormLtOne A) F →
      F (A.val : A →+* Ω) = g h → F (χ : A →+* Ω) = Γf h :=
    fun h F hF hFh => isHenselianFunction_eq_of_eq_val A hA hIC _ hχ hF (hHF h) (hFh.trans (hval h).symm)
  have hconst : ∀ c : k, Γf (algebraMap k _ c) = algebraMap k Ω c := by
    intro c
    refine (hΓ _ (fun π => π (algebraMap k A c)) ⟨_, Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_apply _⟩ ?_).symm.trans ?_
    · show ((algebraMap k A c : A) : Ω) = g (algebraMap k Ω c)
      rw [AlgEquiv.commutes]; rfl
    · show (χ : A →+* Ω) (algebraMap k A c) = _
      exact χ.commutes c
  let Γ : Algebra.adjoin k Hs →ₐ[k] Ω :=
    { toFun := Γf
      map_one' := by simpa using hconst 1
      map_mul' := fun x y => by
        obtain ⟨a, ha⟩ := hHF x
        obtain ⟨b, hb⟩ := hHF y
        refine (hΓ (x * y) _ ⟨_, Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_mul ha hb⟩ ?_).symm
        simp only [Subalgebra.coe_mul, map_mul, hval]
      map_zero' := by simpa using hconst 0
      map_add' := fun x y => by
        obtain ⟨a, ha⟩ := hHF x
        obtain ⟨b, hb⟩ := hHF y
        refine (hΓ (x + y) _ ⟨_, Desingularization.HenselianFunctions.IsHenselianFunction.isHenselianFunctionWithResidue_add ha hb⟩ ?_).symm
        simp only [Subalgebra.coe_add, map_add, hval]
      commutes' := hconst }
  exact ⟨Γ, fun h => ⟨hrep h, fun F hF hFh => hΓ h F hF hFh⟩⟩

end Desingularization.SemistableReduction.EquivariantActions
