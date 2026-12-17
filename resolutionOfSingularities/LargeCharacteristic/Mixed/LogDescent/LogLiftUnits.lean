import LargeCharacteristic.Mixed.LogStage.Defs
import LargeCharacteristic.Mixed.LogDescent.GenericLogSpread

noncomputable section

universe u

open IsLocalRing

namespace LargeCharacteristic.Mixed

section LogLiftUnits

variable {O : Type u} [CommRing O]

private theorem logLiftUnits_span_le_one {α : Type*} (x x' : α → O) (t : α → Oˣ) (hx : ∀ i, x' i = t i * x i)
    (T : Set O) : Ideal.span (Set.range x' ∪ T) ≤ Ideal.span (Set.range x ∪ T) := by
  rw [Ideal.span_le]
  rintro _ (⟨i, rfl⟩ | hT)
  · rw [hx i]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl ⟨i, rfl⟩))
  · exact Ideal.subset_span (Or.inr hT)

private theorem logLiftUnits_span_le_two {α β : Type*} (x x' : α → O) (Y Y' : β → O) (tx : α → Oˣ) (tY : β → Oˣ)
    (hx : ∀ i, x' i = tx i * x i) (hY : ∀ j, Y' j = tY j * Y j) (T : Set O) :
    Ideal.span (Set.range x' ∪ Set.range Y' ∪ T) ≤ Ideal.span (Set.range x ∪ Set.range Y ∪ T) := by
  rw [Ideal.span_le]
  rintro _ ((⟨i, rfl⟩ | ⟨j, rfl⟩) | hT)
  · rw [hx i]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl (Or.inl ⟨i, rfl⟩)))
  · rw [hY j]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Or.inl (Or.inr ⟨j, rfl⟩)))
  · exact Ideal.subset_span (Or.inr hT)

private theorem logLiftUnits_inv {α : Type*} (x x' : α → O) (t : α → Oˣ) (hx : ∀ i, x' i = t i * x i) :
    ∀ i, x i = ((t i)⁻¹ : Oˣ) * x' i := fun i => by
  rw [hx i, ← mul_assoc, Units.inv_mul, one_mul]

private theorem logLiftUnits_span_eq_one {α : Type*} (x x' : α → O) (t : α → Oˣ) (hx : ∀ i, x' i = t i * x i)
    (T : Set O) : Ideal.span (Set.range x' ∪ T) = Ideal.span (Set.range x ∪ T) :=
  le_antisymm (logLiftUnits_span_le_one x x' t hx T)
    (logLiftUnits_span_le_one x' x (fun i => (t i)⁻¹) (logLiftUnits_inv x x' t hx) T)

private theorem logLiftUnits_span_eq_two {α β : Type*} (x x' : α → O) (Y Y' : β → O) (tx : α → Oˣ)
    (tY : β → Oˣ) (hx : ∀ i, x' i = tx i * x i) (hY : ∀ j, Y' j = tY j * Y j) (T : Set O) :
    Ideal.span (Set.range x' ∪ Set.range Y' ∪ T) = Ideal.span (Set.range x ∪ Set.range Y ∪ T) :=
  le_antisymm (logLiftUnits_span_le_two x x' Y Y' tx tY hx hY T)
    (logLiftUnits_span_le_two x' x Y' Y (fun i => (tx i)⁻¹) (fun j => (tY j)⁻¹)
      (logLiftUnits_inv x x' tx hx) (logLiftUnits_inv Y Y' tY hY) T)

theorem logLiftUnits_isLogLift [IsLocalRing O] {ι : Type} [Fintype ι]
    (ideal : ℝ → Ideal O) (centre : Ideal O) (e : ι → O) (ε : ι → ℚ) {m a f : ℕ} (x : Fin m → O) (Y : Fin a → O)
    (u : Fin f → O) (w : Fin a → ℚ) (hL : IsLogLift ideal centre e ε x Y u w) (x' : Fin m → O) (Y' : Fin a → O)
    (hx : ∀ i, ∃ t : O, IsUnit t ∧ x' i = t * x i) (hY : ∀ j, ∃ t : O, IsUnit t ∧ Y' j = t * Y j) :
    IsLogLift ideal centre e ε x' Y' u w := by
  choose sx hsx hx' using hx
  choose sY hsY hY' using hY
  set tx : Fin m → Oˣ := fun i => (hsx i).unit with htx
  set tY : Fin a → Oˣ := fun j => (hsY j).unit with htY
  have hxt : ∀ i, x' i = tx i * x i := fun i => by rw [hx' i, htx, IsUnit.unit_spec]
  have hYt : ∀ j, Y' j = tY j * Y j := fun j => by rw [hY' j, htY, IsUnit.unit_spec]
  have hmon : ∀ r : ℝ, logMonomialIdeal Y' w e ε r = logMonomialIdeal Y w e ε r := fun r =>
    logGenSpread_monomial_eq_of_units Y Y' w e ε r tY hYt
  have hspx : Ideal.span (Set.range x') = Ideal.span (Set.range x) := by
    have h := logLiftUnits_span_eq_one x x' tx hxt ∅
    simpa only [Set.union_empty] using h
  obtain ⟨hw, hmax, hdim, hideal, hcentre, heqn⟩ := hL
  refine ⟨hw, ?_, hdim, ?_, ?_, ?_⟩
  · rw [Set.union_assoc (Set.range x' ∪ Set.range Y'), logLiftUnits_span_eq_two x x' Y Y' tx tY hxt hYt,
      ← Set.union_assoc, hmax]
  · intro r hr0 hr1
    rw [hideal r hr0 hr1, hspx, hmon]
  · rw [hcentre, logLiftUnits_span_eq_two x x' Y Y' tx tY hxt hYt]
  · intro i
    obtain ⟨n, c, hn, hc, heq⟩ := heqn i
    refine ⟨n, fun l => ((tx i : O)) ^ l * c l, hn, fun l => ?_, ?_⟩
    · rw [hmon]
      exact Ideal.mul_mem_left _ _ (hc l)
    · have hsum : ∑ l ∈ Finset.Icc 1 n, ((tx i : O) ^ l * c l) * x' i ^ (n - l) =
          (tx i : O) ^ n * ∑ l ∈ Finset.Icc 1 n, c l * x i ^ (n - l) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l hl => ?_
        have hln : l ≤ n := (Finset.mem_Icc.1 hl).2
        have hp : (tx i : O) ^ n = (tx i : O) ^ l * (tx i : O) ^ (n - l) := by
          rw [← pow_add, Nat.add_sub_cancel' hln]
        rw [hxt i, mul_pow, hp]
        ring
      show x' i ^ n + ∑ l ∈ Finset.Icc 1 n, ((tx i : O) ^ l * c l) * x' i ^ (n - l) = 0
      rw [hsum, hxt i, mul_pow, ← mul_add, heq, mul_zero]

end LogLiftUnits

end LargeCharacteristic.Mixed

