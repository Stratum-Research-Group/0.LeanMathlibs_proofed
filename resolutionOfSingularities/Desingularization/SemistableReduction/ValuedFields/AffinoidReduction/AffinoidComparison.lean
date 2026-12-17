import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.IntegralityMonotonicity
import Desingularization.SemistableReduction.ValuedFields.AffinoidReduction.SeparatingPoint
open MvPowerSeries Filter
open scoped Topology

universe u

namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.QuadraticExtensionCompletion
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ} (T : LiftedReductionData p η n n' j m) (E : FieldExtensionData k P)
  (A : Subring P) (hA : (A : Set P) = T.toReductionSetting.ambientAlgebra)
  (hadd : ∀ x y, T.restriction (x + y) = T.restriction x + T.restriction y) (hmul : ∀ x y, T.restriction (x * y) = T.restriction x * T.restriction y)
  (hK : ∀ x : T.KK, x.1 ∈ T.K' → T.restriction x = MvPowerSeries.C x.1)
  (hAK : ∀ x ∈ T.toReductionSetting.ambientAlgebra, x ∈ T.KK)
  (hRr : ∀ x : T.KK, x.1 ∈ T.toReductionSetting.ambientAlgebra → Desingularization.SemistableReduction.RegularModels.AdditiveCurves.IsRestricted (T.restriction x))

include hA in
lemma mem_affinoidAlgebra (a : A) : (a : P) ∈ T.toReductionSetting.ambientAlgebra := by
  rw [← hA]
  exact a.2

def toCompositum (a : A) : T.KK := ⟨a, hAK _ (mem_affinoidAlgebra T A hA a)⟩

include hadd hmul hK in
noncomputable def comparisonAlgHom : A →+* targetRing m E.Q where
  toFun a := ⟨map (E.i : P →+* E.Q) (T.restriction (toCompositum T A hA hAK a)),
    isRestricted_map _ E.iso (hRr _ (mem_affinoidAlgebra T A hA a))⟩
  map_one' := by
    apply Subtype.ext
    have h1 : T.restriction (toCompositum T A hA hAK 1) = MvPowerSeries.C 1 := hK _ T.K'.one_mem
    show map (E.i : P →+* E.Q) (T.restriction (toCompositum T A hA hAK 1)) = 1
    rw [h1, map_C, map_one, map_one]
  map_mul' a b := by
    apply Subtype.ext
    show map (E.i : P →+* E.Q) (T.restriction (toCompositum T A hA hAK (a * b))) =
      map (E.i : P →+* E.Q) (T.restriction (toCompositum T A hA hAK a)) * map (E.i : P →+* E.Q) (T.restriction (toCompositum T A hA hAK b))
    rw [← map_mul, ← hmul]; rfl
  map_zero' := by
    apply Subtype.ext
    have h0 : T.restriction (toCompositum T A hA hAK 0) = MvPowerSeries.C 0 := hK _ T.K'.zero_mem
    show map (E.i : P →+* E.Q) (T.restriction (toCompositum T A hA hAK 0)) = 0
    rw [h0, map_C, map_zero, map_zero]
  map_add' a b := by
    apply Subtype.ext
    show map (E.i : P →+* E.Q) (T.restriction (toCompositum T A hA hAK (a + b))) =
      map (E.i : P →+* E.Q) (T.restriction (toCompositum T A hA hAK a)) + map (E.i : P →+* E.Q) (T.restriction (toCompositum T A hA hAK b))
    rw [← map_add, ← hadd]; rfl

lemma perturbation_coe (a : A) : ((comparisonAlgHom T E A hA hadd hmul hK hAK hRr a : targetRing m E.Q) : MvPowerSeries (Fin m) E.Q) =
    map (E.i : P →+* E.Q) (T.restriction (toCompositum T A hA hAK a)) := rfl

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.QuadraticExtensionCompletion
