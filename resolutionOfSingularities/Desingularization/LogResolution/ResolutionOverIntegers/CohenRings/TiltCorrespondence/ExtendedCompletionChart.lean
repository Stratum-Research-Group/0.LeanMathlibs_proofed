import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.CompletionChartShift
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.SupBallNormPowEqTiltMaxNorm
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis

universe w

noncomputable section

variable {p n : ℕ} [hp : Fact p.Prime] {S : Type w} [CommRing S]

theorem coordinateMap_X_castAdd (C : StrictLogChart p n S) (γ : Fin n → ℕ) (i : Fin n) :
    completionChartMap C γ (MvPolynomial.X (Fin.castAdd n i)) = baseToCompletion C γ (C.coord i) := by
  rw [coordinateMap_X]; simp only [chartCoordinates, Fin.append_left]; rfl

theorem coordinateMap_X_natAdd (C : StrictLogChart p n S) (γ : Fin n → ℕ) (i : Fin n) :
    completionChartMap C γ (MvPolynomial.X (Fin.natAdd n i)) = ballCoordinate C γ i := by
  rw [coordinateMap_X]; simp only [chartCoordinates, Fin.append_right]; rfl

theorem prod_coordinateMap_pow_exponent {M : Type*} [CommMonoid M] (C : StrictLogChart p n S) (γ : Fin n → ℕ) (f : completedBallRing C γ →* M) :
    ∏ k, f (completionChartMap C γ (MvPolynomial.X k)) ^ (Fin.append C.α 0 : Fin (n + n) → ℕ) k =
      ∏ i, f (baseToCompletion C γ (C.coord i)) ^ C.α i := by
  rw [Fin.prod_univ_add]
  simp only [coordinateMap_X_castAdd, coordinateMap_X_natAdd, Fin.append_left, Fin.append_right, Pi.zero_apply, pow_zero,
    Finset.prod_const_one, mul_one]

theorem isAdicComplete_span_p_monomial (C : StrictLogChart p n S) (γ : Fin n → ℕ) :
    IsAdicComplete (Ideal.span {(p : completedBallRing C γ), (∏ k, completionChartMap C γ (MvPolynomial.X k) ^
      (Fin.append C.α 0 : Fin (n + n) → ℕ) k)}) (completedBallRing C γ) := by
  have h := prod_coordinateMap_pow_exponent C γ (MonoidHom.id _)
  simp only [MonoidHom.id_apply] at h
  have e : ∏ i, baseToCompletion C γ (C.coord i) ^ C.α i = baseToCompletion C γ C.monomial := by
    simp only [StrictLogChart.monomial, map_prod, map_pow]
  rw [h, e]
  refine isAdicComplete_of_fg_of_le_map_adicIdeal C γ _ ?_ ?_
  · classical
    exact ⟨{(p : completedBallRing C γ), baseToCompletion C γ C.monomial}, by simp⟩
  · rw [Ideal.span_le, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨natCast_p_mem_map_adicIdeal C γ, monomial_mem_map_adicIdeal C γ⟩

def completionChart (hCN : AdicCompletionNoetherian.{w}) (C : StrictLogChart p n S) (γ : Fin n → ℕ) : StrictLogChart p (n + n) (completedBallRing C γ) where
  xs := C.xs.map ⟨Fin.castAdd n, Fin.castAdd_injective n n⟩
  xs_ne := C.xs_ne.map
  τ := completionChartMap C γ
  fpair := (isFPair_and_isNoetherianRing hCN C γ).1
  noeth := (isFPair_and_isNoetherianRing hCN C γ).2
  α := Fin.append C.α 0
  α_pos := by
    intro k hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hk
    show 1 ≤ Fin.append C.α 0 (Fin.castAdd n i)
    rw [Fin.append_left]; exact C.α_pos i hi
  α_zero := by
    intro k hk
    induction k using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      apply C.α_zero
      intro hi; exact hk (Finset.mem_map.mpr ⟨i, hi, rfl⟩)
    | right i => rw [Fin.append_right]; rfl
  g := (∏ i, (1 + baseToCompletion C γ (logMonomial C γ) * ballCoordinate C γ i) ^ C.α i) * shiftMap hCN C γ C.g
  complete := isAdicComplete_span_p_monomial C γ

variable (hCN : AdicCompletionNoetherian.{w})

theorem extendedChart_coordinate_castAdd (C : StrictLogChart p n S) (γ : Fin n → ℕ) (i : Fin n) :
    (completionChart hCN C γ).coord (Fin.castAdd n i) = baseToCompletion C γ (C.coord i) := coordinateMap_X_castAdd C γ i

theorem extendedChart_coordinate_natAdd (C : StrictLogChart p n S) (γ : Fin n → ℕ) (i : Fin n) :
    (completionChart hCN C γ).coord (Fin.natAdd n i) = ballCoordinate C γ i := coordinateMap_X_natAdd C γ i

theorem prod_extendedChart_pow_exponent {M : Type*} [CommMonoid M] (C : StrictLogChart p n S) (γ : Fin n → ℕ) (f : completedBallRing C γ →* M) :
    ∏ k, f ((completionChart hCN C γ).coord k) ^ (completionChart hCN C γ).α k = ∏ i, f (baseToCompletion C γ (C.coord i)) ^ C.α i :=
  prod_coordinateMap_pow_exponent C γ f

theorem shift_coordinate_pow (C : StrictLogChart p n S) (γ : Fin n → ℕ) (i : Fin n) :
    shiftMap hCN C γ (C.coord i) ^ C.α i =
      baseToCompletion C γ (C.coord i) ^ C.α i * (1 + baseToCompletion C γ (logMonomial C γ) * ballCoordinate C γ i) ^ C.α i := by
  by_cases hi : i ∈ C.xs
  · rw [shift_apply_coordinate, StrictLogChart.logFactor, if_pos hi, ← mul_pow, map_mul]
    congr 1; ring
  · rw [C.α_zero i hi]; simp

theorem extendedChart_definingEquation (C : StrictLogChart p n S) (γ : Fin n → ℕ) :
    (completionChart hCN C γ).definingEquation p = shiftMap hCN C γ (C.definingEquation p) := by
  have h := prod_extendedChart_pow_exponent hCN C γ (MonoidHom.id _)
  simp only [MonoidHom.id_apply] at h
  simp only [StrictLogChart.definingEquation, StrictLogChart.monomial, map_sub, map_natCast, map_mul, map_prod, map_pow, shift_coordinate_pow,
    Finset.prod_mul_distrib, h]
  show (p : completedBallRing C γ) - (∏ i, baseToCompletion C γ (C.coord i) ^ C.α i) *
      ((∏ i, (1 + baseToCompletion C γ (logMonomial C γ) * ballCoordinate C γ i) ^ C.α i) * shiftMap hCN C γ C.g) = _
  ring

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.SupBallNormPowEqTiltMaxNorm
