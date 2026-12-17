import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.CompleteIntersectionPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.NewtonAlgebraization.FiniteTypeModelOfAdicCompletion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CharZeroCompleteIntersection.QuotientHomApproximation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CharZeroCompleteIntersection.RegularPolynomialRings
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.NewtonApproximation MvPolynomial

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction.QuotientRingHomApproximation

theorem exists_quotientRingHom_pow_two_dvd_sub_and_eqOn {P E : Type u} [CommRing P] [CommRing E] {π : E} (hπ : IsAdicComplete (Ideal.span {π}) E)
    (φ : P →+* E) {l : ℕ} (F : Fin l → P) (Dr : Fin l → IntDerivation P) (M : ℕ) (j : E) (hj : j ∣ π ^ M)
    (hj' : π ^ (2 * M + 2) ∣ φ (jacobianDet Dr F) - j) (S : Set P)
    (hN : φ (jacobianDet Dr F) ∣ π ^ M → ∃ ψ : P →+* E, (∀ i, ψ (F i) = 0) ∧ (∀ f, π ^ (2 * M + 2 - M) ∣ ψ f - φ f) ∧
      ∀ f ∈ S, ψ f = φ f) :
    ∃ ψ : P ⧸ Ideal.span (Set.range F) →+* E, (∀ f, π ^ 2 ∣ ψ (Ideal.Quotient.mk _ f) - φ f) ∧
      ∀ f ∈ S, ψ (Ideal.Quotient.mk _ f) = φ f := by
  obtain ⟨ψ, h1, h2, h3⟩ := hN (dvd_pow_of_pow_succ_dvd_sub hπ hj ((pow_dvd_pow π (by omega)).trans hj'))
  have hle : Ideal.span (Set.range F) ≤ RingHom.ker ψ :=
    Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact h1 i)
  refine ⟨Ideal.Quotient.lift _ ψ fun a ha => hle ha,
    fun f => (pow_dvd_pow π (by omega)).trans (h2 f), fun f hf => h3 f hf⟩

variable {κ : Type u} [Field κ] {m N l M : ℕ}
  {F : Fin l → MvPolynomialOverPowerSeries κ m N} {s : Fin l → Fin m ⊕ Fin N} {π : MvPolynomialOverPowerSeries κ m N} {F0 : Fin l → MvPolynomialOverPolynomial κ m N} {π0 : MvPolynomialOverPolynomial κ m N}

theorem exists_quotientRingHom_eq_var_of_not_mem_range (hN : NewtonLiftFixingOtherVariables.{u}) (hF : ∀ i, F i - mapToPowerSeries κ m N (F0 i) ∈ tIdealOverPowerSeries κ m N ^ (2 * M + 2))
    (hπ : π - mapToPowerSeries κ m N π0 ∈ tIdealOverPowerSeries κ m N ^ (2 * M + 2))
    (hj : jacobianDet (pderivOverPowerSeries κ m N ∘ s) F - mapToPowerSeries κ m N (jacobianDet (pderivOverPolynomial κ m N ∘ s) F0) ∈ tIdealOverPowerSeries κ m N ^ (2 * M + 2))
    (ht : ∀ i, tVarOverPowerSeries κ N i ∈ Ideal.span {π} ⊔ Ideal.span (Set.range F))
    (hM : π ^ M ∈ Ideal.span {jacobianDet (pderivOverPowerSeries κ m N ∘ s) F} ⊔ Ideal.span (Set.range F))
    {E : Type u} [CommRing E] (lam : MvPolynomialOverPowerSeries κ m N →+* E) (hE : IsAdicComplete (Ideal.span {lam π}) E) (hlF : ∀ i, lam (F i) = 0) :
    ∃ be0 : MvPolynomialOverPolynomial κ m N ⧸ Ideal.span (Set.range F0) →+* E,
      (∀ x, lam π ^ 2 ∣ be0 (Ideal.Quotient.mk _ x) - lam (mapToPowerSeries κ m N x)) ∧ lam π ^ 2 ∣ lam (mapToPowerSeries κ m N π0) - lam π ∧
      lam π ∣ be0 (Ideal.Quotient.mk _ π0) ∧
      (∀ ε, ε - 1 ∈ Ideal.span {Ideal.Quotient.mk _ π0} ⊔ (tIdealOverPolynomial κ m N).map (Ideal.Quotient.mk _) → IsUnit (be0 ε)) ∧
      (∀ x, ∃ x0, lam π ∣ lam (mapToPowerSeries κ m N x0) - lam x) ∧
      ∀ v, v ∉ Set.range s → be0 (Ideal.Quotient.mk _ (polynomialVariable κ m N v)) = lam (mapToPowerSeries κ m N (polynomialVariable κ m N v)) := by
  have hlt : ∀ i, lam π ∣ lam (tVarOverPowerSeries κ N i) := fun i => map_dvd_map_of_mem_span_sup_span lam F hlF (ht i)
  have hφ : ∀ n x x0, x - mapToPowerSeries κ m N x0 ∈ tIdealOverPowerSeries κ m N ^ n → lam π ^ n ∣ lam (mapToPowerSeries κ m N x0) - lam x := fun n x x0 h => by
    have := (pow_dvd_of_mem_span_pow _ lam _ hlt n h).neg_right
    rwa [map_sub, neg_sub] at this
  have hlF0 : ∀ i, lam π ^ (2 * M + 2) ∣ (lam.comp (mapToPowerSeries κ m N)) (F0 i) := fun i => by
    have := hφ _ _ _ (hF i)
    rwa [hlF, sub_zero] at this
  obtain ⟨be0, h, hX⟩ := exists_quotientRingHom_pow_two_dvd_sub_and_eqOn hE (lam.comp (mapToPowerSeries κ m N)) F0 (pderivOverPolynomial κ m N ∘ s) M (lam (jacobianDet (pderivOverPowerSeries κ m N ∘ s) F))
    (by rw [← map_pow]; exact map_dvd_map_of_mem_span_sup_span lam F hlF hM) (hφ _ _ _ hj) (polynomialVariable κ m N '' (Set.range s)ᶜ) fun hj2 => by
      obtain ⟨ψ, h0, -, h1, h2⟩ := hN κ m N E (lam π) hE (lam.comp (mapToPowerSeries κ m N)) l F0 s M (2 * M + 2) (by omega) hj2 hlF0
      exact ⟨ψ, h0, h1, by rintro _ ⟨v, hv, rfl⟩; exact h2 v hv⟩
  have h1 : lam π ^ 2 ∣ lam (mapToPowerSeries κ m N π0) - lam π := (pow_dvd_pow _ (by omega)).trans (hφ _ _ _ hπ)
  have h2 := dvd_of_sq_dvd_sub_of_sq_dvd_sub (h π0) h1
  refine ⟨be0, h, h1, h2, fun ε hε => ?_, fun x => ?_, fun v hv => hX _ ⟨v, hv, rfl⟩⟩
  · have hle : Ideal.span {Ideal.Quotient.mk _ π0} ⊔ (tIdealOverPolynomial κ m N).map (Ideal.Quotient.mk _) ≤
        (Ideal.span {lam π}).comap be0 := by
      refine sup_le (Ideal.span_le.2 ?_) ?_
      · rintro _ rfl; exact Ideal.mem_span_singleton.2 h2
      · rw [Ideal.map_span, Ideal.span_le]
        rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
        refine Ideal.mem_span_singleton.2 ?_
        have h3 : lam π ∣ (lam.comp (mapToPowerSeries κ m N)) (tVarOverPolynomial κ N i) := by
          rw [RingHom.comp_apply, mapToPowerSeries_tVarOverPolynomial]; exact hlt i
        have := dvd_add ((dvd_pow_self _ two_ne_zero).trans (h (tVarOverPolynomial κ N i))) h3
        rwa [sub_add_cancel] at this
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (hle hε)
    rw [be0.map_sub, be0.map_one, sub_eq_iff_eq_add, add_comm] at hc
    rw [hc]; exact isUnit_one_add_mul hE c
  · obtain ⟨x0, hx⟩ := exists_sub_mapToPowerSeries_mem_pow 1 x
    refine ⟨x0, ?_⟩
    have := hφ 1 x x0 hx
    rwa [pow_one] at this

theorem pderivOverPolynomial_X (v : Fin m ⊕ Fin N) (k : Fin N) :
    (pderivOverPolynomial κ m N v).1 (X k) = if v = Sum.inr k then 1 else 0 := by
  rcases v with i | j
  · simp [pderivOverPolynomial, extendDerMvPolynomial_X]
  · simp only [pderivOverPolynomial, extendDerMvPolynomial_X, Sum.inr.injEq, Pi.single_apply]
    by_cases h : k = j
    · simp [h]
    · simp [h, Ne.symm h]

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction.QuotientRingHomApproximation

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction.QuotientRingHomApproximation

theorem completionAlgebraization_of_newtonLiftFixingOtherVariables (hN : NewtonLiftFixingOtherVariables.{u}) : CompletionAlgebraizationWithMarkedVariables.{u} := by
  intro κ _ _ m N l F s π M ι col hcol hsc ht hM
  classical
  obtain ⟨-, -, hreg⟩ := RegularPolynomialPowerSeriesRings.isNoetherianAndRegularPolynomialRings κ m N
  obtain ⟨F0, π0, hF, hπ, hj, ht0, hM0⟩ := exists_polynomial_approx_mod_pow F s π M (2 * M + 2) ht hM
  let A := MvPolynomialOverPolynomial κ m N ⧸ Ideal.span (Set.range F0)
  let mk : MvPolynomialOverPolynomial κ m N →+* A := Ideal.Quotient.mk _
  have hmk : ∀ i, mk (F0 i) = 0 := fun i => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨i, rfl⟩)
  have hmap : ∀ x y, x ∈ (Ideal.span {y} ⊔ Ideal.span (Set.range F0)) ⊔ tIdealOverPolynomial κ m N ^ (2 * M + 2) →
      mk x ∈ Ideal.span {mk y} ⊔ ((tIdealOverPolynomial κ m N).map mk) ^ (2 * M + 2) := fun x y h => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 h
    rw [map_add, ← Ideal.map_pow]
    exact add_mem (Ideal.mem_sup_left (Ideal.mem_span_singleton.2 (map_dvd_map_of_mem_span_sup_span mk F0 hmk ha)))
      (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ hb))
  obtain ⟨ε, hε1, hε2, hε3⟩ := exists_sub_one_mem_dvd_of_le_span_sup_pow ((tIdealOverPolynomial κ m N).map mk) (Ideal.FG.map (Submodule.fg_span (Set.finite_range _)) mk) (mk π0)
    (mk (jacobianDet (pderivOverPolynomial κ m N ∘ s) F0)) M (2 * M + 2) (by omega) (by
      conv_lhs => rw [Ideal.map_span]
      rw [Ideal.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact hmap _ _ (ht0 i)) (by rw [← map_pow]; exact hmap _ _ hM0)
  let B := Localization.Away ε
  let b : A →+* B := algebraMap A B
  have hu : IsUnit (b ε) := IsLocalization.Away.algebraMap_isUnit ε
  have hbt : ∀ t ∈ (tIdealOverPolynomial κ m N).map mk, b (mk π0) ∣ b t := fun t h => by
    have := map_dvd b (hε2 t h)
    rwa [map_mul, hu.dvd_mul_left] at this
  have hbj : b (mk (jacobianDet (pderivOverPolynomial κ m N ∘ s) F0)) ∣ b (mk π0) ^ M := by
    have := map_dvd b hε3
    rwa [map_mul, hu.dvd_mul_left, map_pow] at this
  have hbε : b (mk π0) ∣ b ε - 1 := by
    obtain ⟨x, hx, y, hy, h⟩ := Submodule.mem_sup.1 hε1
    rw [← b.map_one, ← b.map_sub, ← h, b.map_add]
    exact dvd_add (map_dvd b (Ideal.mem_span_singleton.1 hx)) (hbt y hy)
  have hft : Algebra.FiniteType κ B :=
    Algebra.FiniteType.trans (S := A) (Algebra.FiniteType.trans (S := MvPolynomialOverPolynomial κ m N)
      (Algebra.FiniteType.trans (S := MvPolynomial (Fin m) κ) inferInstance inferInstance) inferInstance) inferInstance
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing κ B
  have : Finite ι := Finite.of_injective col hcol
  refine ⟨B, inferInstance, inferInstance, hft, b (mk π0), fun i => b (mk (X (col i))),
    Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.CotangentIndependence.isSncAwayFrom_localization_of_jacobianDet_dvd (P := MvPolynomialOverPolynomial κ m N) hreg F0 (pderivOverPolynomial κ m N ∘ s) _ ε M hε3 (fun i => X (col i))
      (fun i => pderivOverPolynomial κ m N (Sum.inr (col i)))
      (fun j i => by
        show (pderivOverPolynomial κ m N (s j)).1 (X (col i)) = 0
        rw [pderivOverPolynomial_X, if_neg (hsc j i)])
      (fun i i' => by
        show (pderivOverPolynomial κ m N (Sum.inr (col i'))).1 (X (col i)) = _
        rw [pderivOverPolynomial_X]; simp [hcol.eq_iff, eq_comm]), ?_⟩
  let E := MvPolynomialOverPowerSeries κ m N ⧸ Ideal.span (Set.range F)
  let q : MvPolynomialOverPowerSeries κ m N →+* E := Ideal.Quotient.mk _
  have hq : ∀ i, q (F i) = 0 := fun i => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨i, rfl⟩)
  obtain ⟨ga0, g1, g2⟩ := exists_quotient_powerSeries_hom_approx hF hπ hj ((algebraMap B (AdicCompletion (Ideal.span {b (mk π0)}) B)).comp (b.comp mk))
    (isAdicComplete_adicCompletion_span_singleton (b (mk π0)))
    (fun i => map_dvd (algebraMap B _) (hbt _ (Ideal.mem_map_of_mem mk (Ideal.subset_span ⟨i, rfl⟩))))
    (fun i => by rw [RingHom.comp_apply, RingHom.comp_apply, hmk, map_zero, map_zero])
    (by have := map_dvd (algebraMap B (AdicCompletion (Ideal.span {b (mk π0)}) B)) hbj; rwa [map_pow] at this)
  obtain ⟨be0, b1, b2, -, b4, b5, b6⟩ := exists_quotientRingHom_eq_var_of_not_mem_range hN hF hπ hj ht hM
    ((algebraMap E (AdicCompletion (Ideal.span {q π}) E)).comp q) (isAdicComplete_adicCompletion_span_singleton (q π))
    (fun i => by rw [RingHom.comp_apply, hq, map_zero])
  have hbeε := b4 ε hε1
  have hl : ∀ x, IsLocalization.Away.lift ε hbeε ((b.comp mk) x) = be0 (mk x) := fun x =>
    IsLocalization.Away.lift_eq ε hbeε (mk x)
  obtain ⟨e, he1, he2⟩ := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.CotangentIndependence.exists_adicCompletion_ringEquiv_associated (q π) (q.comp (mapToPowerSeries κ m N)) (b.comp mk) π0 ga0
    (IsLocalization.Away.lift ε hbeε) g1 g2
    (fun x => by rw [hl]; exact b1 x) b2
    (fun y => by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact b5 x)
    (fun d => by
      obtain ⟨a, ha⟩ := exists_dvd_sub_algebraMap_of_dvd_sub_one ε _ hbε d
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
      exact ⟨x, ha⟩)
  refine ⟨e, he1, fun i => he2 _ _ ?_⟩
  have h7 := hl (X (col i))
  rw [RingHom.comp_apply] at h7
  have h8 := b6 (Sum.inr (col i)) (by rintro ⟨j, hj'⟩; exact hsc j i hj')
  have h9 : mapToPowerSeries κ m N (polynomialVariable κ m N (Sum.inr (col i))) = X (col i) := by simp [mapToPowerSeries, polynomialVariable]
  rw [h9] at h8
  rw [h7]
  exact h8

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction
