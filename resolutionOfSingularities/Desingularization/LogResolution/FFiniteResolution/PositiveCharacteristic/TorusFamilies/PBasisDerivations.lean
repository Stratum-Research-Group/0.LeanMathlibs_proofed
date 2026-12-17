import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.DualNumberDerivations
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisTheorems
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GoodnessDescendsFromGenericTranslate
universe u

theorem exists_derivation_of_isPBasis {κ : Type u} [Field κ] (p : ℕ) [Fact p.Prime] [CharP κ p] {d : ℕ} (w : Fin d → κ)
    (hw : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p w) (i : Fin d) :
    ∃ D : κ → κ, (∀ a b, D (a + b) = D a + D b) ∧ (∀ a b, D (a * b) = a * D b + b * D a) ∧
      ∀ l, D (w l) = if l = i then 1 else 0 := by
  classical
  obtain ⟨b, hb⟩ := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisProperties.kaehlerBasisOfPBasis p κ w hw
  refine ⟨fun a => b.coord i (KaehlerDifferential.D ℤ κ a), fun a c => ?_, fun a c => ?_, fun l => ?_⟩
  · simp only [map_add]
  · simp only [Derivation.leibniz, map_add, map_smul, smul_eq_mul]
  · simp only [← hb l, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GoodnessDescendsFromGenericTranslate
