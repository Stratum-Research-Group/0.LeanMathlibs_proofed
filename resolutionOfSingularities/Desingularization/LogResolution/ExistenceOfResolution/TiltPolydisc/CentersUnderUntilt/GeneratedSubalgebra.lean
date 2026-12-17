import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.DescentConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.SeminormOfGeneratedSubring
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.GeneratedSubalgebra
section
section
open IsLocalRing
universe u

section
variable {kb Kb : Type u} [CommRing kb] [Field Kb] [Algebra kb Kb] (Rb : Subalgebra kb Kb) [IsLocalRing Rb]
  {S' B LL : Type u} [CommRing S'] [CommRing B] [IsDomain B] [IsLocalRing B] [Field LL] [Algebra B LL]
  [IsFractionRing B LL] [Algebra kb LL] (ψ : S' →+* B) (φ : Rb →+* B)
  (Aψ : Subalgebra kb LL) (hAψ : ∀ x, x ∈ Aψ ↔ ∃ y, algebraMap B LL (ψ y) = x)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.generatedSubalgebra : Subalgebra kb LL where
  carrier := {y | ∃ b : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring φ ψ, y = algebraMap B LL (b : B)}
  mul_mem' := by
    rintro x y ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a * b, by rw [Subring.coe_mul, map_mul]⟩
  add_mem' := by
    rintro x y ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, by rw [Subring.coe_add, map_add]⟩
  algebraMap_mem' := fun r => by
    obtain ⟨y, hy⟩ := (hAψ _).1 (Aψ.algebraMap_mem r)
    exact ⟨⟨ψ y, Subring.subset_closure (Or.inr ⟨_, rfl⟩)⟩, hy.symm⟩

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.generatedToLocal : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.generatedSubalgebra Rb ψ φ Aψ hAψ →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring φ ψ where
  toFun y := Classical.choose y.2
  map_one' := by
    apply Subtype.ext; apply IsFractionRing.injective B LL
    rw [← Classical.choose_spec (1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.generatedSubalgebra Rb ψ φ Aψ hAψ).2]; simp
  map_mul' x y := by
    apply Subtype.ext; apply IsFractionRing.injective B LL
    rw [← Classical.choose_spec (x * y).2, Subring.coe_mul, map_mul, ← Classical.choose_spec x.2,
      ← Classical.choose_spec y.2]; rfl
  map_zero' := by
    apply Subtype.ext; apply IsFractionRing.injective B LL
    rw [← Classical.choose_spec (0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.generatedSubalgebra Rb ψ φ Aψ hAψ).2]; simp
  map_add' x y := by
    apply Subtype.ext; apply IsFractionRing.injective B LL
    rw [← Classical.choose_spec (x + y).2, Subring.coe_add, map_add, ← Classical.choose_spec x.2,
      ← Classical.choose_spec y.2]; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.generatedToLocal_eq (y : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.generatedSubalgebra Rb ψ φ Aψ hAψ) (b : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring φ ψ) (h : (y : LL) = algebraMap B LL (b : B)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.generatedToLocal Rb ψ φ Aψ hAψ y = b := by
  apply Subtype.ext; apply IsFractionRing.injective B LL
  rw [← h]; exact (Classical.choose_spec y.2).symm

end
end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CentersUnderUntilt.GeneratedSubalgebra
