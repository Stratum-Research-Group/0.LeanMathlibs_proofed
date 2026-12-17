import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.ValuedExtension

theorem comap_comap_isAlgClosedNontrivialCountableValued {k M K : Type u} [Field k] [Field M] [Field K] [Algebra k M] [Algebra k K]
    (f : M →+* K) (hf : ∀ c : k, f (algebraMap k M c) = algebraMap k K c)
    (v : Valuation K NNReal) : (v.comap f).comap (algebraMap k M) = v.comap (algebraMap k K) :=
  Valuation.ext fun c => by simp only [Valuation.comap_apply, hf]

theorem isAlgClosedNontrivialCountableValued_comap {k M K : Type u} [Field k] [Field M] [Field K] [Algebra k M] [Algebra k K]
    (f : M →+* K) (hf : ∀ c : k, f (algebraMap k M c) = algebraMap k K c)
    (v : Valuation K NNReal) (h : Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (v.comap (algebraMap k K))) :
    Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued ((v.comap f).comap (algebraMap k M)) := by
  rw [comap_comap_isAlgClosedNontrivialCountableValued f hf v]
  exact h

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.ValuedExtension
