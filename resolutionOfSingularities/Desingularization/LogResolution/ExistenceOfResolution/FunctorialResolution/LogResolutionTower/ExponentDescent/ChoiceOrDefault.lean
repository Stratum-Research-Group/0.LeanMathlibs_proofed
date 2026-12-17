import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.ChoiceOrDefault
section

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.instInhabitedDescentExponents : Inhabited _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentExponents := ⟨⟨fun _ => 0, fun _ => 0, 0, 0⟩⟩

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.choiceOrDefault {X : Type} [Inhabited X] (S : Set X) : X := by
  classical exact if h : S.Nonempty then h.some else default

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.choiceOrDefault_mem {X : Type} [Inhabited X] {S : Set X} (h : S.Nonempty) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.choiceOrDefault S ∈ S := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.choiceOrDefault
  rw [dif_pos h]
  exact h.some_mem

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.ChoiceOrDefault
