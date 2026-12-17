import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.SeriesWithCoeffsIn
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.PBasisDerivations.ChartMemberExpansion
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PDegree
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.RestrictedCoefficientSeries Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedTaylorPresentation.MemberExpansion

namespace RestrictedCoefficientSeries
variable {κ K : Type u} [Field κ] [Field K] [Algebra κ K]

theorem C_mem_seriesWithCoeffsIn {σ : Type} {A : Subalgebra κ K} {x : K} (hx : x ∈ A) : (C x : MvPowerSeries σ K) ∈ seriesWithCoeffsIn σ A := fun d => by
  classical
  rw [coeff_C]
  split_ifs
  exacts [hx, A.zero_mem]

theorem X_mem_seriesWithCoeffsIn {σ : Type} (A : Subalgebra κ K) (i : σ) : (X i : MvPowerSeries σ K) ∈ seriesWithCoeffsIn σ A := fun d => by
  classical
  rw [coeff_X]
  split_ifs
  exacts [A.one_mem, A.zero_mem]

theorem forall_hasCoeffsIn_of_isPBasisOfRing (q : ℕ) [Fact q.Prime] [CharP K q] {n d : ℕ} (A : Subalgebra κ K) (t : Fin d → A)
    (ht : IsPBasisOfRing q t) (τ : K →+* MvPowerSeries (Fin n) K) (h0 : ∀ f, constantCoeff (τ f) = f)
    (hτ : ∀ i, HasCoeffsIn (A : Set K) (τ (t i))) : ∀ f ∈ A, HasCoeffsIn (A : Set K) (τ f) := by
  haveI : CharP A q := A.val.toRingHom.charP Subtype.val_injective q
  haveI : CharP (MvPowerSeries (Fin n) A) q := charP_of_injective_ringHom (f := C) (C_injective) q
  haveI : CharP (MvPowerSeries (Fin n) K) q := charP_of_injective_ringHom (f := C) (C_injective) q
  have hpb : PBasisUniqueLifting.IsPBasis A q t := ht
  obtain ⟨J, ⟨hJ0, hJt⟩, -⟩ := PBasisUniqueLifting.hasUniqueAdicLiftingCharP hpb (MvPowerSeries (Fin n) A) (Ideal.span (Set.range X))
    ((Ideal.Quotient.mk _).comp C) (fun i => restrictCoeffs (τ (t i)) (hτ i)) fun i =>
      Ideal.Quotient.eq.2 (mem_span_X_of_constantCoeff_eq_zero _ (Subtype.ext (by
        rw [map_sub, constantCoeff_C, Subalgebra.coe_sub, constantCoeff_restrictCoeffs, h0, sub_self]; rfl)))
  have hJc : ∀ f, constantCoeff (J f) = f := fun f => by
    have := constantCoeff_eq_zero_of_mem_span_X (Ideal.Quotient.eq.1 (RingHom.congr_fun hJ0 f))
    rwa [map_sub, constantCoeff_C, sub_eq_zero] at this
  have cond : ∀ φ : A →+* MvPowerSeries (Fin n) K, (∀ f, constantCoeff (φ f) = f) →
      (Ideal.Quotient.mk (Ideal.span (Set.range X))).comp φ =
        (Ideal.Quotient.mk (Ideal.span (Set.range X))).comp (C.comp A.val.toRingHom) := fun φ h =>
    RingHom.ext fun f => Ideal.Quotient.eq.2 (mem_span_X_of_constantCoeff_eq_zero _ (by
      rw [map_sub, h, RingHom.comp_apply, constantCoeff_C]; exact sub_self _))
  have h1 := cond (τ.comp A.val.toRingHom) fun f => h0 f
  have h2 := cond ((map A.val.toRingHom).comp J) fun f => by
    rw [RingHom.comp_apply, constantCoeff_map, hJc]; rfl
  have e := (PBasisUniqueLifting.hasUniqueAdicLiftingCharP hpb (MvPowerSeries (Fin n) K) (Ideal.span (Set.range X))
    ((Ideal.Quotient.mk _).comp (C.comp A.val.toRingHom)) (fun i => τ (t i))
    fun i => RingHom.congr_fun h1 (t i)).unique ⟨h1, fun _ => rfl⟩
      ⟨h2, fun i => by rw [RingHom.comp_apply, hJt, map_restrictCoeffs]⟩
  intro f hf
  have := RingHom.congr_fun e ⟨f, hf⟩
  change τ f = map A.val.toRingHom (J ⟨f, hf⟩) at this
  rw [this]
  exact hasCoeffsIn_map_val _

theorem forall_hasCoeffsIn_of_mem_spec {σ : Type} {A R : Subalgebra κ K} (hR : R ∈ spec A) (τ : K →+* MvPowerSeries σ K)
    (h0 : ∀ f, constantCoeff (τ f) = f) (hA : ∀ f ∈ A, HasCoeffsIn (A : Set K) (τ f)) : ∀ f ∈ R, HasCoeffsIn (R : Set K) (τ f) := by
  obtain ⟨P, hP, rfl⟩ := hR
  have hle : ∀ f ∈ A, HasCoeffsIn (localizationAt A P : Set K) (τ f) := fun f hf d => Algebra.subset_adjoin (Or.inl (hA f hf d))
  intro f hf
  change τ f ∈ seriesWithCoeffsIn σ (localizationAt A P)
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨b, hb, rfl⟩
    · exact hle x hx
    · have hb0 : (b : K) ≠ 0 := fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact P.zero_mem)
      refine hasCoeffsIn_of_mul_eq_one (hle b b.2) ?_ (by rw [← map_mul, mul_inv_cancel₀ hb0, map_one])
      rw [h0]; exact Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)
  | algebraMap c => exact hle _ (A.algebraMap_mem c)
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
end RestrictedCoefficientSeries

theorem mixedPresentationHasCoeffsInChart (κ : Type u) [Field κ] [Desingularization.LogResolution.FFiniteCharPos κ] : MixedPresentationHasCoeffsInChart κ := by
  intro K _ _ A r C T p _ hEt _ hT hp
  obtain ⟨hq, hch⟩ := Desingularization.LogResolution.ringExpChar_prime_and_charP_of_one_lt κ Desingularization.LogResolution.FFiniteCharPos.pos
  haveI : Fact (ringExpChar κ).Prime := ⟨hq⟩
  haveI : CharP K (ringExpChar κ) := charP_of_injective_algebraMap (algebraMap κ K).injective _
  obtain ⟨hm, hpb⟩ := hEt
  obtain ⟨-, -, e, hX, hθ, hω⟩ := hp
  have hA := forall_hasCoeffsIn_of_isPBasisOfRing (ringExpChar κ) A _ hpb p.τ.toRingHom p.id0 fun i => by
    have h := hm i
    change p.τ (C.finCoords i) ∈ seriesWithCoeffsIn (Fin p.N) A
    unfold MixedCoordinates.finCoords at h ⊢
    generalize Sum.map id finSumFinEquiv.symm (finSumFinEquiv.symm i) = a at h ⊢
    rcases a with a | a | a
    · exact (hX a).symm ▸ C_mem_seriesWithCoeffsIn h
    · exact (hθ a).symm ▸ add_mem (C_mem_seriesWithCoeffsIn h) (mul_mem (C_mem_seriesWithCoeffsIn hT) (X_mem_seriesWithCoeffsIn A _))
    · exact (hω a).symm ▸ add_mem (C_mem_seriesWithCoeffsIn h) (X_mem_seriesWithCoeffsIn A _)
  exact ⟨hA, fun R hR => forall_hasCoeffsIn_of_mem_spec hR p.τ.toRingHom p.id0 hA⟩

theorem mixedPresentationHasCoeffsInChart_of_exists (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (_hU : RingHomToPowerSeriesUniqueOnPBasis k) (_hE : ExistsMixedPresentation k) : MixedPresentationHasCoeffsInChart k :=
  mixedPresentationHasCoeffsInChart k

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
