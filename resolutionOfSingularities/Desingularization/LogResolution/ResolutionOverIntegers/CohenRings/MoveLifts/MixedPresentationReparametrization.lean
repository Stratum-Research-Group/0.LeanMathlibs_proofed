import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.ReparametrizationCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TwoVariableMixedCoords
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.BotSubalgebraHom
open MvPowerSeries Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MixedReparametrization

theorem mixedPresentationsReparametrizeOfEqDims_of_uniqueOnPBasis (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hU : RingHomToPowerSeriesUniqueOnPBasis k) (hEq : MixedPresentationHasCoeffsInChart k) : MixedPresentationsReparametrizeOfEqDims k := by
  intro K _ _ A A' r r' C C' T p p' R hA hA' hE hE' hS hS' hT hT' hT0 hR hR' hp hp' hm he hX hθ
  classical
  have hp'0 := hp'
  have hR'0 := hR'
  obtain ⟨-, -, e, hpX, hpθ, hpω⟩ := hp
  obtain ⟨-, -, e', -, hpθ', hpω'⟩ := hp'
  have hy := expansion_paramCoord e hpθ hpω
  have hy' := expansion_paramCoord e' hpθ' hpω'
  obtain ⟨P, -, hRP⟩ := hR
  obtain ⟨P', -, hRP'⟩ := hR'
  have hAR : ∀ x ∈ A, x ∈ R := fun x hx => hRP ▸ mem_localizationAt_of_mem A P hx
  have hA'R : ∀ x ∈ A', x ∈ R := fun x hx => hRP' ▸ mem_localizationAt_of_mem A' P' hx
  set c : Fin p.N → MvPowerSeries (Fin p'.N) K := fun i =>
    MvPowerSeries.C (paramRadius C T e i)⁻¹ * (p'.τ (paramCoord C e i) - MvPowerSeries.C (paramCoord C e i)) with hc
  have hc0 : ∀ i, constantCoeff (c i) = 0 := by intro i; simp [hc, p'.id0]
  have hcs : HasSubst c := hasSubst_of_constantCoeff_zero hc0
  have hcy : ∀ i, subst c (p.τ (paramCoord C e i)) = p'.τ (paramCoord C e i) := by
    intro i
    rw [hy i, subst_add hcs, subst_mul hcs, subst_C, subst_C, subst_X hcs, hc]
    simp only
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ (paramRadius_ne_zero C hT0 e i), map_one, one_mul]
    ring
  have hall : ∀ s, C.allCoords (Sum.inr s) = paramCoord C e (e s) := by
    intro s; simp [paramCoord, MixedCoordinates.allCoords]
  have hsub : ∀ f, p'.τ f = subst c (p.τ f) := by
    have h := hU K C hS (p'.τ : K →+* MvPowerSeries (Fin p'.N) K)
      ((substAlgHom hcs).toRingHom.comp (p.τ : K →+* MvPowerSeries (Fin p.N) K)) p'.id0
      (fun f => by simp [constantCoeff_subst_of_constantCoeff_eq_zero c hc0, p.id0]) (by
        rintro (i | s)
        · simp [MixedCoordinates.allCoords, hX, hpX, subst_C]
        · simp [hall, hcy])
    intro f
    simpa using congrArg (fun φ => φ f) h
  have hcR : ∀ i, HasCoeffsIn (R : Set K) (c i) := by
    intro i d
    obtain ⟨s, rfl⟩ := e.surjective i
    rcases s with a | b
    · have h1 : coeff d (c (e (Sum.inl a))) = T⁻¹ * coeff d (p'.τ (C.θ a) - MvPowerSeries.C (C.θ a)) := by
        simp [hc, paramCoord, paramRadius]
      have h2 : coeff d (p'.τ (C.θ a) - MvPowerSeries.C (C.θ a)) ∈ Submodule.span R {T} := hθ a d
      obtain ⟨x, hx⟩ := Submodule.mem_span_singleton.mp h2
      rw [h1, ← hx, Subalgebra.smul_def, smul_eq_mul, mul_comm (x : K) T, ← mul_assoc,
        inv_mul_cancel₀ hT0, one_mul]
      exact x.2
    · have h1 : coeff d (c (e (Sum.inr b))) = coeff d (p'.τ (C.ω b)) - coeff d (MvPowerSeries.C (C.ω b)) := by
        simp [hc, paramCoord, paramRadius]
      have hωR : C.ω b ∈ R := hAR _ (allCoords_mem_of_mixedCoordsIsPBasisOfChart hE (Sum.inr (Sum.inr b)))
      have h2 := (hEq K A' C' T p' hA' hE' hS' hT' hp'0).2 R hR'0 (C.ω b) hωR d
      rw [h1, coeff_C]
      refine R.sub_mem h2 ?_
      split_ifs
      · exact hωR
      · exact R.zero_mem
  have hN : p'.N = p.N := by
    have h1 := Fintype.card_congr e
    have h2 := Fintype.card_congr e'
    simp only [Fintype.card_sum, Fintype.card_fin] at h1 h2
    omega
  refine ⟨c, ⟨fun i => ⟨hcR i, hc0 i⟩, hN, ?_⟩, hsub⟩
  have hPR : ∀ (j : Fin p.N), ∀ x ∈ R, ((paramRadius C T e j)⁻¹ • linearCoeffDerivation p.τ p.id0 j) x ∈ R := by
    intro j
    have hD : ∀ a, ((paramRadius C T e j)⁻¹ • linearCoeffDerivation p.τ p.id0 j) (C.allCoords a) ∈ A := by
      rintro (i | s)
      · have h0 : linearCoeffDerivation p.τ p.id0 j (C.allCoords (Sum.inl i)) = 0 := by
          simp [linearCoeffDerivation_apply, MixedCoordinates.allCoords, hpX, coeff_C]
        rw [Derivation.smul_apply, h0, smul_zero]; exact A.zero_mem
      · rw [Derivation.smul_apply, hall, linearCoeffDerivation_paramCoord e hy, smul_eq_mul]
        split_ifs with hj
        · subst hj; rw [inv_mul_cancel₀ (paramRadius_ne_zero C hT0 e _)]; exact A.one_mem
        · rw [mul_zero]; exact A.zero_mem
    rw [hRP]
    exact derivation_mem_localizationAt_of_mem A P _ (derivation_mem_of_mixedCoordsIsPBasisOfChart A C hE _ hD)
  have hkey : ∀ l l'' : Fin p'.N, ∑ j, linearCoeffDerivation p.τ p.id0 j (paramCoord C' e' l) * coeff (Finsupp.single l'' 1) (c j) =
      if l'' = l then paramRadius C' T e' l else 0 := by
    intro l l''
    simp only [linearCoeffDerivation_apply]
    rw [← coeff_single_one_subst c hc0, ← hsub, ← linearCoeffDerivation_apply p'.τ p'.id0, linearCoeffDerivation_paramCoord e' hy']
  apply isUnitIn_det_of_mul_diagonal_mul_eq R (Matrix.of fun l j => (paramRadius C T e j)⁻¹ * linearCoeffDerivation p.τ p.id0 j (paramCoord C' e' (Fin.cast hN.symm l)))
    _ (paramRadius C T e) (fun l => paramRadius C' T e' (Fin.cast hN.symm l))
  · intro l j
    have := hPR j _ (hA'R _ (paramCoord_mem_of_mixedCoordsIsPBasisOfChart hE' e' (Fin.cast hN.symm l)))
    rwa [Derivation.smul_apply, smul_eq_mul] at this
  · intro i l; exact hcR i _
  · ext l l''
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have h1 : ∀ j, (paramRadius C T e j)⁻¹ * linearCoeffDerivation p.τ p.id0 j (paramCoord C' e' (Fin.cast hN.symm l)) * paramRadius C T e j *
        coeff (Finsupp.single (Fin.cast hN.symm l'') 1) (c j) =
        linearCoeffDerivation p.τ p.id0 j (paramCoord C' e' (Fin.cast hN.symm l)) *
          coeff (Finsupp.single (Fin.cast hN.symm l'') 1) (c j) := by
      intro j
      have hw := paramRadius_ne_zero C hT0 e j
      field_simp
    simp only [h1]
    rw [hkey]
    by_cases hl : l = l''
    · subst hl; simp
    · rw [if_neg hl, if_neg (fun h => hl (Fin.cast_injective _ h).symm)]
  · rw [prod_paramRadius, Fintype.prod_equiv (finCongr hN.symm) (fun l => paramRadius C' T e' (Fin.cast hN.symm l))
      (paramRadius C' T e') (fun _ => rfl), prod_paramRadius, hm]
  · rw [prod_paramRadius]; exact pow_ne_zero _ hT0

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
