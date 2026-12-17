import Desingularization.SemistableReduction.InitialFrames.ConjugatePoints
import Desingularization.SemistableReduction.InitialFrames.SeparatingSpecializations
open MvPowerSeries Filter
open scoped Topology

universe u

namespace Desingularization.SemistableReduction.AffinoidFrames.PointSpecialization
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ} (T : HullSetting p η n n' j m) (E : BigIsometricExtension k P)
  (A : Subring P) (hA : (A : Set P) = T.toTangentSetting.adjoinClosure)
  (hadd : ∀ x y, T.restriction (x + y) = T.restriction x + T.restriction y) (hmul : ∀ x y, T.restriction (x * y) = T.restriction x * T.restriction y)
  (hK : ∀ x : T.KK, x.1 ∈ T.K' → T.restriction x = MvPowerSeries.C x.1)
  (hAK : ∀ x ∈ T.toTangentSetting.adjoinClosure, x ∈ T.KK)
  (hRr : ∀ x : T.KK, x.1 ∈ T.toTangentSetting.adjoinClosure → Desingularization.NonarchimedeanAnalysis.IsRestricted (T.restriction x))

include hA in
lemma coe_mem_adjoinClosure (a : A) : (a : P) ∈ T.toTangentSetting.adjoinClosure := by
  rw [← hA]
  exact a.2

def toAmbientField (a : A) : T.KK := ⟨a, hAK _ (coe_mem_adjoinClosure T A hA a)⟩

include hadd hmul hK in
noncomputable def restrictionHom : A →+* TateAlgebra m E.Q where
  toFun a := ⟨map (E.i : P →+* E.Q) (T.restriction (toAmbientField T A hA hAK a)),
    isRestricted_map _ E.iso (hRr _ (coe_mem_adjoinClosure T A hA a))⟩
  map_one' := by
    apply Subtype.ext
    have h1 : T.restriction (toAmbientField T A hA hAK 1) = MvPowerSeries.C 1 := hK _ T.K'.one_mem
    show map (E.i : P →+* E.Q) (T.restriction (toAmbientField T A hA hAK 1)) = 1
    rw [h1, map_C, map_one, map_one]
  map_mul' a b := by
    apply Subtype.ext
    show map (E.i : P →+* E.Q) (T.restriction (toAmbientField T A hA hAK (a * b))) =
      map (E.i : P →+* E.Q) (T.restriction (toAmbientField T A hA hAK a)) * map (E.i : P →+* E.Q) (T.restriction (toAmbientField T A hA hAK b))
    rw [← map_mul, ← hmul]; rfl
  map_zero' := by
    apply Subtype.ext
    have h0 : T.restriction (toAmbientField T A hA hAK 0) = MvPowerSeries.C 0 := hK _ T.K'.zero_mem
    show map (E.i : P →+* E.Q) (T.restriction (toAmbientField T A hA hAK 0)) = 0
    rw [h0, map_C, map_zero, map_zero]
  map_add' a b := by
    apply Subtype.ext
    show map (E.i : P →+* E.Q) (T.restriction (toAmbientField T A hA hAK (a + b))) =
      map (E.i : P →+* E.Q) (T.restriction (toAmbientField T A hA hAK a)) + map (E.i : P →+* E.Q) (T.restriction (toAmbientField T A hA hAK b))
    rw [← map_add, ← hadd]; rfl

lemma coe_restrictionHom (a : A) : ((restrictionHom T E A hA hadd hmul hK hAK hRr a : TateAlgebra m E.Q) : MvPowerSeries (Fin m) E.Q) =
    map (E.i : P →+* E.Q) (T.restriction (toAmbientField T A hA hAK a)) := rfl

end
end Desingularization.SemistableReduction.AffinoidFrames.PointSpecialization
