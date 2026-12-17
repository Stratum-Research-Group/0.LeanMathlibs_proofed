import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.ClosedPolydisc
open scoped BigOperators
open NNReal
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc
universe u

section

noncomputable def castExponents {l : ℕ} (m : Fin l →₀ ℕ) : Fin l →₀ ℤ := Finsupp.mapRange (fun x : ℕ => (x : ℤ)) rfl m

@[simp] theorem castExponents_apply {l : ℕ} (m : Fin l →₀ ℕ) (i : Fin l) : castExponents m i = (m i : ℤ) := by
  simp [castExponents]

theorem castExponents_injective {l : ℕ} : Function.Injective (castExponents (l := l)) := by
  intro a b h
  ext i
  have := congrArg (fun f => f i) h
  simpa using this
end

theorem inv_mul_sq {F : Type*} [Field F] (x : F) : x⁻¹ * x ^ 2 = x := by
  rcases eq_or_ne x 0 with h | h
  · simp [h]
  · field_simp

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} {π : IdealSheaf k K} {U : PointSpace k K}

noncomputable def sectionHom (c : BoundaryZariskiChart p π U) : c.S →+* K' :=
  (algebraMap K K').comp ((c.A.val.toRingHom).comp c.σ)

theorem sectionHom_apply (c : BoundaryZariskiChart p π U) (s : c.S) : sectionHom (K' := K') c s = sectionToField c s := rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation
