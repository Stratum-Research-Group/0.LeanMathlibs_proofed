import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.CompletedCoordRing
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace CompletedCoordinateChart
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusIdealRefinement

noncomputable def completedChart (p : ℕ) {S0 : Type u} [CommRing S0] {n : ℕ} (t0 : Fin n → S0) (α : Fin n → ℕ)
    (hF : IsPBasisPair p (completedCoord p t0 α)) (hN : IsNoetherianRing (CompletedCoordRing p t0 α)) (xs : Finset (Fin n)) (hxs : xs.Nonempty)
    (hpos : ∀ i ∈ xs, 1 ≤ α i) (hzero : ∀ i ∉ xs, α i = 0) (g : CompletedCoordRing p t0 α) : StrictLogChart p n (CompletedCoordRing p t0 α) where
  xs := xs
  xs_ne := hxs
  τ := MvPolynomial.eval₂Hom (Int.castRingHom _) (completedCoord p t0 α)
  fpair := by
    have e : (fun i => MvPolynomial.eval₂Hom (Int.castRingHom (CompletedCoordRing p t0 α)) (completedCoord p t0 α) (MvPolynomial.X i)) =
        completedCoord p t0 α := funext fun i => MvPolynomial.eval₂Hom_X' _ _ _
    rw [e]; exact hF
  noeth := hN
  α := α
  α_pos := hpos
  α_zero := hzero
  g := g
  complete := by
    simp only [MvPolynomial.eval₂Hom_X']
    exact isAdicComplete_completedCoordRing p t0 α

theorem completedChart_coord (p : ℕ) {S0 : Type u} [CommRing S0] {n : ℕ} (t0 : Fin n → S0) (α : Fin n → ℕ)
    (hF : IsPBasisPair p (completedCoord p t0 α)) (hN : IsNoetherianRing (CompletedCoordRing p t0 α)) (xs : Finset (Fin n)) (hxs : xs.Nonempty)
    (hpos : ∀ i ∈ xs, 1 ≤ α i) (hzero : ∀ i ∉ xs, α i = 0) (g : CompletedCoordRing p t0 α) (i : Fin n) :
    (completedChart p t0 α hF hN xs hxs hpos hzero g).coord i = completedCoord p t0 α i :=
  MvPolynomial.eval₂Hom_X' _ _ _

theorem completedChart_monomial (p : ℕ) {S0 : Type u} [CommRing S0] {n : ℕ} (t0 : Fin n → S0) (α : Fin n → ℕ)
    (hF : IsPBasisPair p (completedCoord p t0 α)) (hN : IsNoetherianRing (CompletedCoordRing p t0 α)) (xs : Finset (Fin n)) (hxs : xs.Nonempty)
    (hpos : ∀ i ∈ xs, 1 ≤ α i) (hzero : ∀ i ∉ xs, α i = 0) (g : CompletedCoordRing p t0 α) :
    (completedChart p t0 α hF hN xs hxs hpos hzero g).monomial = monomial (completedCoord p t0 α) α := by
  simp only [StrictLogChart.monomial, completedChart_coord, monomial]
  rfl

noncomputable def fChartOfSurjective (p : ℕ) {S : Type u} [CommRing S] {n : ℕ} (C : StrictLogChart p n S) {R : Type u} [CommRing R]
    (tR : Fin n → R) (ψ : S →+* AdicCompletion (Ideal.span {monomial tR C.α}) R) (hψs : Function.Surjective ψ)
    (hψx : ψ C.monomial = algebraMap R _ (monomial tR C.α)) (hker : RingHom.ker ψ = Ideal.span {C.definingEquation p}) :
    ChartOfAffine C R (Ideal.span {monomial tR C.α}) :=
  let E : S ⧸ Ideal.span {C.definingEquation p} ≃+* AdicCompletion (Ideal.span {monomial tR C.α}) R :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hψs)
  have hE : ∀ s, E (Ideal.Quotient.mk _ s) = ψ s := fun s => rfl
  have hι : ∀ r s, E.symm (algebraMap R _ r) = Ideal.Quotient.mk _ s ↔ algebraMap R _ r = ψ s := fun r s => by
    rw [RingEquiv.symm_apply_eq, hE]
  { ι := E.symm.toRingHom.comp (algebraMap R _)
    hπ := by
      rw [Ideal.map_span, Set.image_singleton]
      congr 2
      show E.symm (algebraMap R _ _) = _
      exact (hι _ _).2 hψx.symm
    modπ := fun m => by
      have hdd : spanMapAdicCompletion (monomial tR C.α) ^ m = Ideal.span {(algebraMap R (AdicCompletion (Ideal.span {monomial tR C.α}) R)
          (monomial tR C.α)) ^ m} := by rw [spanMapAdicCompletion_eq, Ideal.span_singleton_pow]
      refine ⟨fun s => ?_, fun r ⟨y, hy⟩ => ?_⟩
      · obtain ⟨r, hr⟩ := exists_sub_algebraMap_mem_pow (monomial tR C.α) m (ψ s)
        rw [hdd, Ideal.mem_span_singleton'] at hr
        obtain ⟨d, hd⟩ := hr
        obtain ⟨y, rfl⟩ := hψs d
        refine ⟨r, y, ?_⟩
        show Ideal.Quotient.mk _ s - E.symm (algebraMap R _ r) = Ideal.Quotient.mk _ (C.monomial ^ m * y)
        apply E.injective
        rw [map_sub, hE, RingEquiv.apply_symm_apply, hE, map_mul, map_pow, hψx, ← hd]
        ring
      · apply mem_span_pow_of_algebraMap_mem_pow
        have h2 : algebraMap R _ r = ψ (C.monomial ^ m * y) := (hι _ _).1 hy
        rw [h2, map_mul, map_pow, hψx, hdd]
        exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _) }

theorem fChartOfSurjective_toQuotient (p : ℕ) {S : Type u} [CommRing S] {n : ℕ} (C : StrictLogChart p n S) {R : Type u} [CommRing R]
    (tR : Fin n → R) (ψ : S →+* AdicCompletion (Ideal.span {monomial tR C.α}) R) (hψs : Function.Surjective ψ)
    (hψx : ψ C.monomial = algebraMap R _ (monomial tR C.α)) (hker : RingHom.ker ψ = Ideal.span {C.definingEquation p}) (r : R) (s : S)
    (h : algebraMap R _ r = ψ s) : (fChartOfSurjective p C tR ψ hψs hψx hker).ι r = Ideal.Quotient.mk _ s := by
  show ((Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hψs)).symm _ = _
  rw [RingEquiv.symm_apply_eq]
  exact h

theorem exists_chartOfAffine_of_isSMulRegular_monomial (p : ℕ) [Fact p.Prime] (hFL : FlatPAdicLiftExists.{u} p) (hCN : AdicCompletionNoetherian.{u})
    {R : Type u} [CommRing R] [IsNoetherianRing R] {n : ℕ} (xs : Finset (Fin n)) (hxs : xs.Nonempty)
    (α : Fin n → ℕ) (hpos : ∀ i ∈ xs, 1 ≤ α i) (hzero : ∀ i ∉ xs, α i = 0)
    (tR : Fin n → R) (g : R) (hpg : (p : R) = monomial tR α * g) (hreg : IsSMulRegular R (monomial tR α))
    {Rb : Type u} [CommRing Rb] [CharP Rb p] [IsNoetherianRing Rb] (tb : Fin n → Rb) (htb : IsPBasisOfRing p tb)
    (e : Rb ⧸ Ideal.span {monomial tb α} ≃+* R ⧸ Ideal.span {monomial tR α})
    (he : ∀ i, e (Ideal.Quotient.mk _ (tb i)) = Ideal.Quotient.mk _ (tR i)) :
    ∃ (S : Type u) (_ : CommRing S) (C : StrictLogChart p n S) (E : ChartOfAffine C R (Ideal.span {∏ i, tR i ^ C.α i})),
      C.xs = xs ∧ C.α = α ∧ ∀ i, E.ι (tR i) = Ideal.Quotient.mk _ (C.coord i) := by
  obtain ⟨S0, inst, t0, e0, hF0, hN0, ht0⟩ := exists_isPBasisPair_noetherian_lift p hFL tb htb
  letI := inst
  haveI := hN0
  obtain ⟨hF, hN⟩ := isPBasisPair_completedCoord_and_isNoetherianRing p t0 α hCN hF0
  haveI := hN
  obtain ⟨ψ, g', hψs, hψt, -, hker⟩ := exists_surjective_adicCompletion_ker_eq_span p (completedCoord p t0 α) hF α (isAdicComplete_completedCoordRing p t0 α) tR g hpg hreg
    (completedRingToQuotient p α tb e0 tR e t0 ht0) (completedRingToQuotient_surjective p α tb e0 tR e t0 ht0) (mem_span_of_completedRingToQuotient_eq_zero p α tb e0 tR e t0 ht0)
    (completedRingToQuotient_completedCoord p α tb e0 tR e t0 ht0 he)
  set C := completedChart p t0 α hF hN xs hxs hpos hzero g' with hC
  have hψx : ψ C.monomial = algebraMap R _ (monomial tR C.α) := by
    rw [hC, completedChart_monomial, map_monomial]
    simp only [hψt]
    rw [← map_monomial]
    rfl
  have hker' : RingHom.ker ψ = Ideal.span {C.definingEquation p} := by
    rw [hker, StrictLogChart.definingEquation, hC, completedChart_monomial]
    rfl
  refine ⟨CompletedCoordRing p t0 α, inferInstance, C, fChartOfSurjective p C tR ψ hψs hψx hker', rfl, rfl, fun i => ?_⟩
  apply fChartOfSurjective_toQuotient
  have hCt : ∀ i, C.coord i = completedCoord p t0 α i := fun i => completedChart_coord p t0 α hF hN xs hxs hpos hzero g' i
  rw [hCt]
  exact (hψt i).symm

end CompletedCoordinateChart
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
