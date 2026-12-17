import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CotangentHomologyValuationRing.BaseChangeCriterion
open scoped TensorProduct
open KaehlerDifferential
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.FormalSmoothness

theorem subsingleton_firstCotangentHomology_valuationRing {O B V L : Type u} [CommRing O] [CommRing B] [CommRing V] [Field L] [Algebra O B] [Algebra O V] [Algebra O L]
    [Algebra B V] [Algebra B L] [Algebra V L] [IsScalarTower O B V] [IsScalarTower O V L] [IsScalarTower O B L]
    [IsScalarTower B V L] [Module.Flat B Ω[B⁄O]] (hVL : Function.Injective (algebraMap V L))
    (h0 : Subsingleton (Algebra.H1Cotangent O V)) (h1 : Subsingleton (Algebra.H1Cotangent B L)) :
    Subsingleton (Algebra.H1Cotangent B V) := by
  apply subsingleton_firstCotangentHomology_of_injective_mapBaseChange O B V h0
  rw [injective_iff_map_eq_zero]
  intro e he
  have h2 : toFractionRing B V L _ e = 0 := by
    apply injective_mapBaseChange_of_subsingleton_firstCotangentHomology O B L h1
    rw [← map_mapBaseChange O, he, map_zero, map_zero]
  have h3 : Function.Injective (toFractionRing B V L Ω[B⁄O]) := by
    have := Module.Flat.rTensor_preserves_injective_linearMap (M := Ω[B⁄O])
      ((Algebra.linearMap V L).restrictScalars B) hVL
    exact this
  exact h3 (by rw [h2, map_zero])

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.FormalSmoothness
