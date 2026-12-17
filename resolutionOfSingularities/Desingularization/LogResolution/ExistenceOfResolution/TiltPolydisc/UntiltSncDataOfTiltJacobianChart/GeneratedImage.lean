import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.DescentConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.SeminormOfPrime
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.GeneratedImage
section
section
open IsLocalRing
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] (R : Subalgebra Λ K) [IsLocalRing R]
  {S' B LL : Type u} [CommRing S'] [CommRing B] [IsDomain B] [IsLocalRing B] [Field LL] [Algebra B LL]
  [IsFractionRing B LL] [Algebra Λ LL] {a : S'} {z : Ideal S'} (ψ : S' →+* B) (ιK : K →+* LL) (φ : R →+* B)
  (algΛ' : Λ →+* S') (hΛLL : ∀ r, algebraMap Λ LL r = algebraMap B LL (ψ (algΛ' r)))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedImage : Subalgebra Λ LL where
  carrier := {y | ∃ b : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring φ ψ, y = algebraMap B LL (b : B)}
  mul_mem' := by
    rintro x y ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a * b, by rw [Subring.coe_mul, map_mul]⟩
  add_mem' := by
    rintro x y ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, by rw [Subring.coe_add, map_add]⟩
  algebraMap_mem' := fun r => ⟨⟨ψ (algΛ' r), Subring.subset_closure (Or.inr ⟨_, rfl⟩)⟩, hΛLL r⟩

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedImageToGeneratedSubring : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedImage R ψ φ algΛ' hΛLL →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring φ ψ where
  toFun y := Classical.choose y.2
  map_one' := by
    apply Subtype.ext; apply IsFractionRing.injective B LL
    rw [← Classical.choose_spec (1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedImage R ψ φ algΛ' hΛLL).2]; simp
  map_mul' x y := by
    apply Subtype.ext; apply IsFractionRing.injective B LL
    rw [← Classical.choose_spec (x * y).2, Subring.coe_mul, map_mul, ← Classical.choose_spec x.2,
      ← Classical.choose_spec y.2]; rfl
  map_zero' := by
    apply Subtype.ext; apply IsFractionRing.injective B LL
    rw [← Classical.choose_spec (0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedImage R ψ φ algΛ' hΛLL).2]; simp
  map_add' x y := by
    apply Subtype.ext; apply IsFractionRing.injective B LL
    rw [← Classical.choose_spec (x + y).2, Subring.coe_add, map_add, ← Classical.choose_spec x.2,
      ← Classical.choose_spec y.2]; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedImageToGeneratedSubring_eq (y : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedImage R ψ φ algΛ' hΛLL) (b : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedSubring φ ψ) (h : (y : LL) = algebraMap B LL (b : B)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.generatedImageToGeneratedSubring R ψ φ algΛ' hΛLL y = b := by
  apply Subtype.ext; apply IsFractionRing.injective B LL
  rw [← h]; exact (Classical.choose_spec y.2).symm

end

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.GeneratedImage
