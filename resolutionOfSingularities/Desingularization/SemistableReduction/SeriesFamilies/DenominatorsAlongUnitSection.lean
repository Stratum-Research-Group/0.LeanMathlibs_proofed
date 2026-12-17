import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.FlatSeriesOfEtale
open MvPowerSeries

namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u

theorem DenominatorsAlongUnitSection.constantCoeff_coeSeries {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type} (A : Subalgebra k K)
    (F : MvPowerSeries σ A) : constantCoeff (DenominatorsAlongUnitSection.coeSeries A F) = ((constantCoeff F : A) : K) := by
  simp [DenominatorsAlongUnitSection.coeSeries]

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem denominatorsAlongUnitSection_of_deformationExtension (hS : DeformationExtensionProperties k) : DenominatorsAlongUnitSection k := by
  intro K _ _ σ _ τ A B t hτ hN hK hV ht b hb c hc x hb0 hx hbx
  obtain ⟨j, hj, hjb⟩ := DenominatorsAlongUnitSection.exists_flat_toSeries_of_etale hS τ A B t hτ hN hK hV ht
  obtain ⟨hB, hVX, hVC⟩ := hV
  let _ := j.toAlgebra
  have : Module.Flat B (MvPowerSeries σ A) := hj
  have hjb' : ∀ z : B, DenominatorsAlongUnitSection.coeSeries A (algebraMap B (MvPowerSeries σ A) z) = z := hjb
  let b' : B := ⟨b, hb⟩
  let c' : B := ⟨c, hc⟩
  let X0 := DenominatorsAlongUnitSection.liftCoeffs A x hx
  have hsum : ∑ i, (![b', -c'] : Fin 2 → B) i • (![X0, 1] : Fin 2 → MvPowerSeries σ A) i = 0 := by
    apply DenominatorsAlongUnitSection.coeSeries_injective A
    simp only [Fin.sum_univ_two, Algebra.smul_def, map_add, map_mul, mul_one, map_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, hjb', X0, DenominatorsAlongUnitSection.coeSeries_liftCoeffs]
    simp [b', c', hbx]
  have htr : Module.IsTrivialRelation (![b', -c'] : Fin 2 → B) (![X0, 1] : Fin 2 → MvPowerSeries σ A) :=
    Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (R := B) (M := MvPowerSeries σ A) hsum
  obtain ⟨n, a, y, hxy, hrel⟩ := htr
  have ha : ∀ l, ((a 0 l : B) : MvPowerSeries σ K) = x * a 1 l := by
    intro l
    have h := congrArg (fun z : B => (z : MvPowerSeries σ K)) (hrel l)
    simp [Fin.sum_univ_two, b', c'] at h
    rw [← hbx] at h
    have h' : b * ((a 0 l : MvPowerSeries σ K) - x * a 1 l) = 0 := by linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_left hb0)
  have hio : ∀ i, DenominatorsAlongUnitSection.coeSeries A ((![X0, 1] : Fin 2 → MvPowerSeries σ A) i) =
      ∑ l, ((a i l : B) : MvPowerSeries σ K) * DenominatorsAlongUnitSection.coeSeries A (y l) := by
    intro i
    rw [hxy i, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Algebra.smul_def, map_mul, hjb']
  have h1 : (1 : MvPowerSeries σ K) = ∑ l, ((a 1 l : B) : MvPowerSeries σ K) * DenominatorsAlongUnitSection.coeSeries A (y l) := by
    have := hio 1
    rw [show (![X0, 1] : Fin 2 → MvPowerSeries σ A) 1 = 1 from rfl, map_one] at this
    exact this
  let cst : Fin n → A := fun l => constantCoeff (y l)
  let h : B := ∑ l, a 1 l * t (MvPolynomial.C (cst l))
  have hh : ((h : B) : MvPowerSeries σ K) = ∑ l, ((a 1 l : B) : MvPowerSeries σ K) * τ (cst l) := by
    simp [h, hVC]
  refine ⟨(h : MvPowerSeries σ K), h.2, ?_, ?_⟩
  · rw [hh]
    have := congrArg constantCoeff h1
    simp only [map_one, map_sum, map_mul, DenominatorsAlongUnitSection.constantCoeff_coeSeries] at this
    simp only [map_sum, map_mul, hτ _]
    exact this.symm
  · rw [hh, Finset.sum_mul]
    have e : ∑ l, ((a 1 l : B) : MvPowerSeries σ K) * τ (cst l) * x =
        ((∑ l, a 0 l * t (MvPolynomial.C (cst l)) : B) : MvPowerSeries σ K) := by
      push_cast
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [ha l, hVC]
      ring
    rw [e]
    exact SetLike.coe_mem _

end Desingularization.SemistableReduction.BallFamilies
