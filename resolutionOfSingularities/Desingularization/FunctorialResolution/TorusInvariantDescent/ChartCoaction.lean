import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts.TorusGradedCharts
import Desingularization.FunctorialResolution.JetTubes.JetSetup.BlowupChartsAndJetPoints
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.TorusInvariantDescent

open Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.TorusGradedCharts AddMonoidAlgebra Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

noncomputable section

section

variable {R R₀ : Type u} [CommRing R] [CommRing R₀] {γ : R →+* AddMonoidAlgebra R (ℤ × ℤ)}
  {ρ : R₀ →+* R} (hρ : ∀ z, γ z = single 0 z ↔ z ∈ Set.range ρ) (g : R₀) (I : Ideal R)
  (hI : I.map γ ≤ I.map (algebraMap R (AddMonoidAlgebra R (ℤ × ℤ))))

def chartCoactionFun (c : Desingularization.FunctorialResolution.normalizedBlowupChart I (ρ g)) : AddMonoidAlgebra (Desingularization.FunctorialResolution.normalizedBlowupChart I (ρ g)) (ℤ × ℤ) :=
  ∑ μ ∈ (coactionAway (ρ g) (coaction_map_eq_single_zero hρ g) (c : Localization.Away (ρ g))).coeff.support,
    single μ (⟨(coactionAway (ρ g) (coaction_map_eq_single_zero hρ g) (c : Localization.Away (ρ g))).coeff μ, coeff_coactionAway_mem_normalizedBlowupChartSubalgebra I hI (ρ g) (coaction_map_eq_single_zero hρ g) c.2 μ⟩ :
      Desingularization.FunctorialResolution.normalizedBlowupChart I (ρ g))

theorem chartCoactionFun_spec (c : Desingularization.FunctorialResolution.normalizedBlowupChart I (ρ g)) :
    mapRingHom (ℤ × ℤ) ((Desingularization.FunctorialResolution.normalizedBlowupChart I (ρ g)).val : Desingularization.FunctorialResolution.normalizedBlowupChart I (ρ g) →+* Localization.Away (ρ g)) (chartCoactionFun hρ g I hI c) =
      coactionAway (ρ g) (coaction_map_eq_single_zero hρ g) c := by
  rw [chartCoactionFun, map_sum]
  simp only [mapRingHom_single]
  exact sum_coeff_single _

theorem mapRingHom_val_injective : Function.Injective (mapRingHom (ℤ × ℤ)
    ((Desingularization.FunctorialResolution.normalizedBlowupChart I (ρ g)).val : Desingularization.FunctorialResolution.normalizedBlowupChart I (ρ g) →+* Localization.Away (ρ g))) := by
  exact mapRingHom_injective _ Subtype.val_injective

def chartCoaction : Desingularization.FunctorialResolution.normalizedBlowupChart I (ρ g) →+* AddMonoidAlgebra (Desingularization.FunctorialResolution.normalizedBlowupChart I (ρ g)) (ℤ × ℤ) where
  toFun := chartCoactionFun hρ g I hI
  map_one' := mapRingHom_val_injective g I (by rw [chartCoactionFun_spec, OneMemClass.coe_one, map_one, map_one])
  map_mul' a b := mapRingHom_val_injective g I (by rw [map_mul, chartCoactionFun_spec, chartCoactionFun_spec, chartCoactionFun_spec, MulMemClass.coe_mul, map_mul])
  map_zero' := mapRingHom_val_injective g I (by rw [chartCoactionFun_spec, ZeroMemClass.coe_zero, map_zero, map_zero])
  map_add' a b := mapRingHom_val_injective g I (by rw [map_add, chartCoactionFun_spec, chartCoactionFun_spec, chartCoactionFun_spec, AddMemClass.coe_add, map_add])

theorem chartCoaction_spec (c : Desingularization.FunctorialResolution.normalizedBlowupChart I (ρ g)) :
    mapRingHom (ℤ × ℤ) ((Desingularization.FunctorialResolution.normalizedBlowupChart I (ρ g)).val : Desingularization.FunctorialResolution.normalizedBlowupChart I (ρ g) →+* Localization.Away (ρ g)) (_root_.Desingularization.FunctorialResolution.TorusInvariantDescent.chartCoaction hρ g I hI c) =
      coactionAway (ρ g) (coaction_map_eq_single_zero hρ g) c := by
  exact chartCoactionFun_spec hρ g I hI c

theorem chartCoaction_algebraMap (x : R) : _root_.Desingularization.FunctorialResolution.TorusInvariantDescent.chartCoaction hρ g I hI (algebraMap R (Desingularization.FunctorialResolution.normalizedBlowupChart I (ρ g)) x) =
    mapRingHom (ℤ × ℤ) (algebraMap R (Desingularization.FunctorialResolution.normalizedBlowupChart I (ρ g))) (γ x) := by
  apply mapRingHom_val_injective g I
  rw [chartCoaction_spec, ← RingHom.comp_apply (mapRingHom (ℤ × ℤ) _) (mapRingHom (ℤ × ℤ) _), ← mapRingHom_comp]
  change coactionAway (ρ g) (coaction_map_eq_single_zero hρ g) (algebraMap R (Localization.Away (ρ g)) x) = _
  rw [coactionAway_algebraMap]
  rfl

theorem chartCoaction_isCoaction (hγ : IsTorusCoaction γ) : IsTorusCoaction (_root_.Desingularization.FunctorialResolution.TorusInvariantDescent.chartCoaction hρ g I hI) := by
  have hA := hγ.away (ρ g) (coaction_map_eq_single_zero hρ g)
  refine ⟨fun c => ?_, fun c => ?_⟩
  · apply Subtype.val_injective
    have h1 := augmentation_map ((Desingularization.FunctorialResolution.normalizedBlowupChart I (ρ g)).val : Desingularization.FunctorialResolution.normalizedBlowupChart I (ρ g) →+* Localization.Away (ρ g)) (_root_.Desingularization.FunctorialResolution.TorusInvariantDescent.chartCoaction hρ g I hI c)
    rw [chartCoaction_spec, hA.augmentation_comp] at h1
    exact h1.symm
  · apply mapRingHom_injective _ (mapRingHom_val_injective g I)
    have hcomp : (mapRingHom (ℤ × ℤ) ((Desingularization.FunctorialResolution.normalizedBlowupChart I (ρ g)).val : Desingularization.FunctorialResolution.normalizedBlowupChart I (ρ g) →+* Localization.Away (ρ g))).comp (_root_.Desingularization.FunctorialResolution.TorusInvariantDescent.chartCoaction hρ g I hI) =
        (coactionAway (ρ g) (coaction_map_eq_single_zero hρ g)).comp ((Desingularization.FunctorialResolution.normalizedBlowupChart I (ρ g)).val : Desingularization.FunctorialResolution.normalizedBlowupChart I (ρ g) →+* Localization.Away (ρ g)) :=
      RingHom.ext fun c => chartCoaction_spec hρ g I hI c
    calc mapRingHom (ℤ × ℤ) (mapRingHom (ℤ × ℤ) ((Desingularization.FunctorialResolution.normalizedBlowupChart I (ρ g)).val : Desingularization.FunctorialResolution.normalizedBlowupChart I (ρ g) →+* Localization.Away (ρ g))) (mapRingHom (ℤ × ℤ) (_root_.Desingularization.FunctorialResolution.TorusInvariantDescent.chartCoaction hρ g I hI) (_root_.Desingularization.FunctorialResolution.TorusInvariantDescent.chartCoaction hρ g I hI c))
        = mapRingHom (ℤ × ℤ) ((mapRingHom (ℤ × ℤ) ((Desingularization.FunctorialResolution.normalizedBlowupChart I (ρ g)).val : Desingularization.FunctorialResolution.normalizedBlowupChart I (ρ g) →+* Localization.Away (ρ g))).comp (_root_.Desingularization.FunctorialResolution.TorusInvariantDescent.chartCoaction hρ g I hI)) (_root_.Desingularization.FunctorialResolution.TorusInvariantDescent.chartCoaction hρ g I hI c) := by
          rw [mapRingHom_comp]; rfl
      _ = mapRingHom (ℤ × ℤ) (coactionAway (ρ g) (coaction_map_eq_single_zero hρ g)) (coactionAway (ρ g) (coaction_map_eq_single_zero hρ g) c) := by
          rw [hcomp, mapRingHom_comp, RingHom.comp_apply, chartCoaction_spec]
      _ = diagonalCoaction (coactionAway (ρ g) (coaction_map_eq_single_zero hρ g) c) := hA.coassoc _
      _ = _ := by rw [← chartCoaction_spec hρ g I hI c, diagonalCoaction_map]

theorem degree_zero_descends (hγ : IsTorusCoaction γ) (hρinj : Function.Injective ρ)
    (hmap : Ideal.map ρ (Ideal.comap ρ I) = I) (w : Desingularization.FunctorialResolution.normalizedBlowupChart I (ρ g)) (hw : _root_.Desingularization.FunctorialResolution.TorusInvariantDescent.chartCoaction hρ g I hI w = single 0 w) :
    ∃ y ∈ Desingularization.FunctorialResolution.normalizedBlowupChart (Ideal.comap ρ I) g, Localization.awayMap ρ g y = w := by
  have hv : coactionAway (ρ g) (coaction_map_eq_single_zero hρ g) (w : Localization.Away (ρ g)) =
      single 0 (w : Localization.Away (ρ g)) := by
    rw [← chartCoaction_spec hρ g I hI w, hw, mapRingHom_single]
    rfl
  obtain ⟨y, hy⟩ := exists_awayMap_eq_of_degree_zero hρ g hγ _ hv
  refine ⟨y, mem_normalizedBlowupChartSubalgebra_of_awayMap hρ g hρinj hγ I hmap y ?_, hy⟩
  rw [hy]
  exact w.2

end

section

variable {N O : Type u} [CommRing N] [CommRing O]

def torusCharacter (a b : Oˣ) : Multiplicative (ℤ × ℤ) →* O where
  toFun ν := ((a ^ (Multiplicative.toAdd ν).1 * b ^ (Multiplicative.toAdd ν).2 : Oˣ) : O)
  map_one' := by simp
  map_mul' x y := by
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, ← Units.val_mul]
    congr 1
    rw [zpow_add, zpow_add, mul_mul_mul_comm, ← mul_assoc]

def twistedEvaluation (γ : N →+* AddMonoidAlgebra N (ℤ × ℤ)) (η : N →+* O) (a b : Oˣ) : N →+* O :=
  (AddMonoidAlgebra.lift O O (ℤ × ℤ) (torusCharacter a b)).toRingHom.comp ((mapRingHom (ℤ × ℤ) η).comp γ)

theorem twistedEvaluation_eq_sum (γ : N →+* AddMonoidAlgebra N (ℤ × ℤ)) (η : N →+* O) (a b : Oˣ) (z : N) :
    twistedEvaluation γ η a b z = ∑ ν ∈ (γ z).coeff.support, η ((γ z).coeff ν) * ((a ^ ν.1 : Oˣ) : O) * ((b ^ ν.2 : Oˣ) : O) := by
  simp only [twistedEvaluation, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  conv_lhs => rw [← sum_coeff_single (γ z)]
  rw [Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  simp only [mapRingHom_single, lift_single, torusCharacter, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
    Units.val_mul, smul_eq_mul, mul_assoc]

theorem twistedEvaluation_homogeneous (γ : N →+* AddMonoidAlgebra N (ℤ × ℤ)) (η : N →+* O) (a b : Oˣ) (z : N) (ν : ℤ × ℤ)
    (hz : γ z = single ν z) :
    twistedEvaluation γ η a b z = η z * ((a ^ ν.1 : Oˣ) : O) * ((b ^ ν.2 : Oˣ) : O) := by
  simp only [twistedEvaluation, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hz,
    mapRingHom_single, lift_single, torusCharacter, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
    Units.val_mul, smul_eq_mul, mul_assoc]

end

end

end Desingularization.FunctorialResolution.TorusInvariantDescent
