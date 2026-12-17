import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.IntegralLocalizationLift
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.DistinguishedPowerSeries end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.DistinguishedPowerSeries
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.DistinguishedPowerSeriesSpans
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart 

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance

universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.DistinguishedPowerSeriesSpans.mem_localization_of_mem_integralClosure_adjoin (R : Type u) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] {l : ℕ}
    (f : Fin (l + 1) → R) (hM : Submonoid.powers (f 0) ≤ nonZeroDivisors R) :
    ∀ x ∈ (integralClosure ↥(Algebra.adjoin R (Set.range fun i => algebraMap R (FractionRing R) (f i) / algebraMap R (FractionRing R) (f 0))) (FractionRing R)), x ∈ (Localization.subalgebra (FractionRing R) (Submonoid.powers (f 0)) hM) := by
  have hle : (Algebra.adjoin R (Set.range fun i => algebraMap R (FractionRing R) (f i) / algebraMap R (FractionRing R) (f 0))) ≤ (Localization.subalgebra (FractionRing R) (Submonoid.powers (f 0)) hM) := by
    apply Algebra.adjoin_le
    rintro _ ⟨i, rfl⟩
    exact ⟨f i, f 0, Submonoid.mem_powers _, by beta_reduce; rw [IsFractionRing.mk'_eq_div]⟩
  intro x hx
  have hxi : IsIntegral (↥(Localization.subalgebra (FractionRing R) (Submonoid.powers (f 0)) hM)) x :=
    IsIntegral.map_of_comp_eq (Subalgebra.inclusion hle).toRingHom (RingHom.id _) rfl
      hx
  obtain ⟨⟨m, hm⟩, hmi⟩ :=
    IsIntegral.exists_multiple_integral_of_isLocalization (Submonoid.powers (f 0)) x hxi
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hmi
  have hne : algebraMap R (FractionRing R) m ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (hM hm)
  refine ⟨y, m, hm, ?_⟩
  rw [IsFractionRing.mk'_eq_div, eq_div_iff hne, hy, Submonoid.smul_def, Algebra.smul_def, mul_comm]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.DistinguishedPowerSeriesSpans

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.DistinguishedPowerSeriesSpans

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.normalizedBlowupChartLiftsToQuotient (V : PerfectCompleteValuation p O) (n : ℕ) : NormalizedBlowupChartLiftsToQuotient V n := by
  intro R _ _ _ π₀ h ι l f a hπ ha hf0 hball
  classical
  obtain ⟨gs, hgs⟩ : ∃ gs : Fin (l + 1) → MvPowerSeries (Fin n) (WittVector p O), ∀ i, Ideal.Quotient.mk (Ideal.span {distinguishedPowerSeries π₀ h}) (gs i) = ι (f i) :=
    ⟨fun i => Function.surjInv Ideal.Quotient.mk_surjective (ι (f i)), fun i => Function.surjInv_eq _ _⟩
  have hb := fun ε ψ hψ => hball ε ψ gs hψ hgs
  obtain ⟨w, hw, hw0⟩ := exists_isUnit_sub_teichmuller_mul_mem_span_of_untiltNorm_eq V π₀ h hπ ha (gs 0) (fun ε ψ hψ => (hb ε ψ hψ).1)
  obtain ⟨u, rfl⟩ := hw
  choose H hH using fun i => exists_sub_teichmuller_mul_mem_span_of_untiltNorm_le V π₀ h hπ ha (gs i) (fun ε ψ hψ => (hb ε ψ hψ).2 i)
  have hι0 : ι (f 0) = (Ideal.Quotient.mk (Ideal.span {distinguishedPowerSeries π₀ h}) (algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O)) (WittVector.teichmuller p a))) * Ideal.Quotient.mk (Ideal.span {distinguishedPowerSeries π₀ h}) (u : MvPowerSeries (Fin n) (WittVector p O)) := by
    rw [← hgs 0, ← map_mul]; exact Ideal.Quotient.eq.mpr hw0
  have hιi : ∀ i, ι (f i) = (Ideal.Quotient.mk (Ideal.span {distinguishedPowerSeries π₀ h}) (algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O)) (WittVector.teichmuller p a))) * Ideal.Quotient.mk (Ideal.span {distinguishedPowerSeries π₀ h}) (H i) := by
    intro i; rw [← hgs i, ← map_mul]; exact Ideal.Quotient.eq.mpr (hH i)
  have hinj : Function.Injective (algebraMap (MvPowerSeries (Fin n) (WittVector p O) ⧸ (Ideal.span {distinguishedPowerSeries π₀ h})) (Localization.Away (Ideal.Quotient.mk (Ideal.span {distinguishedPowerSeries π₀ h}) (algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O)) (WittVector.teichmuller p a))))) :=
    IsLocalization.injective _ (Submonoid.powers_le.mpr (teichmuller_mem_nonZeroDivisors_quotient V π₀ h hπ ha))
  have hαu : IsUnit ((algebraMap (MvPowerSeries (Fin n) (WittVector p O) ⧸ (Ideal.span {distinguishedPowerSeries π₀ h})) (Localization.Away (Ideal.Quotient.mk (Ideal.span {distinguishedPowerSeries π₀ h}) (algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O)) (WittVector.teichmuller p a))))) (Ideal.Quotient.mk (Ideal.span {distinguishedPowerSeries π₀ h}) (algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O)) (WittVector.teichmuller p a)))) :=
    IsLocalization.map_units _ (⟨(Ideal.Quotient.mk (Ideal.span {distinguishedPowerSeries π₀ h}) (algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O)) (WittVector.teichmuller p a))), Submonoid.mem_powers _⟩ : Submonoid.powers (Ideal.Quotient.mk (Ideal.span {distinguishedPowerSeries π₀ h}) (algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O)) (WittVector.teichmuller p a))))
  have hwu : IsUnit ((algebraMap (MvPowerSeries (Fin n) (WittVector p O) ⧸ (Ideal.span {distinguishedPowerSeries π₀ h})) (Localization.Away (Ideal.Quotient.mk (Ideal.span {distinguishedPowerSeries π₀ h}) (algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O)) (WittVector.teichmuller p a))))) (Ideal.Quotient.mk (Ideal.span {distinguishedPowerSeries π₀ h}) (u : MvPowerSeries (Fin n) (WittVector p O)))) := (u.isUnit.map _).map _
  have hM : Submonoid.powers (f 0) ≤ nonZeroDivisors R :=
    Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero hf0)
  have hunits : ∀ y : Submonoid.powers (f 0), IsUnit (((algebraMap (MvPowerSeries (Fin n) (WittVector p O) ⧸ (Ideal.span {distinguishedPowerSeries π₀ h})) (Localization.Away (Ideal.Quotient.mk (Ideal.span {distinguishedPowerSeries π₀ h}) (algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O)) (WittVector.teichmuller p a))))).comp ι) y) := by
    rintro ⟨_, k, rfl⟩
    have : IsUnit ((algebraMap (MvPowerSeries (Fin n) (WittVector p O) ⧸ (Ideal.span {distinguishedPowerSeries π₀ h})) (Localization.Away (Ideal.Quotient.mk (Ideal.span {distinguishedPowerSeries π₀ h}) (algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O)) (WittVector.teichmuller p a))))) (ι (f 0))) := by rw [hι0, map_mul]; exact hαu.mul hwu
    simpa only [RingHom.comp_apply, map_pow] using this.pow k
  have hφ : ∀ r, IsLocalization.lift (S := ↥(Localization.subalgebra (FractionRing R) (Submonoid.powers (f 0)) hM)) hunits (algebraMap R _ r) = (algebraMap (MvPowerSeries (Fin n) (WittVector p O) ⧸ (Ideal.span {distinguishedPowerSeries π₀ h})) (Localization.Away (Ideal.Quotient.mk (Ideal.span {distinguishedPowerSeries π₀ h}) (algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O)) (WittVector.teichmuller p a))))) (ι r) :=
    fun r => IsLocalization.lift_eq hunits r
  have hsub := mem_localization_of_mem_integralClosure_adjoin R f hM
  have hle : (Algebra.adjoin R (Set.range fun i => algebraMap R (FractionRing R) (f i) / algebraMap R (FractionRing R) (f 0))) ≤ (Localization.subalgebra (FractionRing R) (Submonoid.powers (f 0)) hM) := fun x hx => hsub x (Subalgebra.algebraMap_mem (integralClosure ↥(Algebra.adjoin R (Set.range fun i => algebraMap R (FractionRing R) (f i) / algebraMap R (FractionRing R) (f 0))) (FractionRing R)) (⟨x, hx⟩ : ↥(Algebra.adjoin R (Set.range fun i => algebraMap R (FractionRing R) (f i) / algebraMap R (FractionRing R) (f 0)))))
  let incl1 : ↥(integralClosure ↥(Algebra.adjoin R (Set.range fun i => algebraMap R (FractionRing R) (f i) / algebraMap R (FractionRing R) (f 0))) (FractionRing R)) →+* ↥(Localization.subalgebra (FractionRing R) (Submonoid.powers (f 0)) hM) :=
    { toFun := fun x => ⟨x.1, hsub x.1 x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let θ := (IsLocalization.lift (S := ↥(Localization.subalgebra (FractionRing R) (Submonoid.powers (f 0)) hM)) hunits).comp incl1
  have hR0 : ∀ x (hx : x ∈ (Algebra.adjoin R (Set.range fun i => algebraMap R (FractionRing R) (f i) / algebraMap R (FractionRing R) (f 0)))) (hL : x ∈ (Localization.subalgebra (FractionRing R) (Submonoid.powers (f 0)) hM)),
      IsLocalization.lift (S := ↥(Localization.subalgebra (FractionRing R) (Submonoid.powers (f 0)) hM)) hunits ⟨x, hL⟩ ∈ (algebraMap (MvPowerSeries (Fin n) (WittVector p O) ⧸ (Ideal.span {distinguishedPowerSeries π₀ h})) (Localization.Away (Ideal.Quotient.mk (Ideal.span {distinguishedPowerSeries π₀ h}) (algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O)) (WittVector.teichmuller p a))))).range := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      intro hL
      have hne : algebraMap R (FractionRing R) (f 0) ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hf0)
      have e1 : (⟨_, hL⟩ : ↥(Localization.subalgebra (FractionRing R) (Submonoid.powers (f 0)) hM)) * algebraMap R _ (f 0) = algebraMap R _ (f i) :=
        Subtype.ext (div_mul_cancel₀ _ hne)
      have e2 := congrArg (IsLocalization.lift (S := ↥(Localization.subalgebra (FractionRing R) (Submonoid.powers (f 0)) hM)) hunits) e1
      rw [map_mul, hφ, hφ, hι0, hιi, map_mul, map_mul] at e2
      set z := IsLocalization.lift (S := ↥(Localization.subalgebra (FractionRing R) (Submonoid.powers (f 0)) hM)) hunits ⟨_, hL⟩
      have e3 : z * (algebraMap (MvPowerSeries (Fin n) (WittVector p O) ⧸ (Ideal.span {distinguishedPowerSeries π₀ h})) (Localization.Away (Ideal.Quotient.mk (Ideal.span {distinguishedPowerSeries π₀ h}) (algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O)) (WittVector.teichmuller p a))))) (Ideal.Quotient.mk (Ideal.span {distinguishedPowerSeries π₀ h}) (u : MvPowerSeries (Fin n) (WittVector p O))) = (algebraMap (MvPowerSeries (Fin n) (WittVector p O) ⧸ (Ideal.span {distinguishedPowerSeries π₀ h})) (Localization.Away (Ideal.Quotient.mk (Ideal.span {distinguishedPowerSeries π₀ h}) (algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O)) (WittVector.teichmuller p a))))) (Ideal.Quotient.mk (Ideal.span {distinguishedPowerSeries π₀ h}) (H i)) :=
        hαu.mul_left_cancel (by rw [← e2]; ring_nf)
      refine ⟨Ideal.Quotient.mk (Ideal.span {distinguishedPowerSeries π₀ h}) (H i) * Ideal.Quotient.mk (Ideal.span {distinguishedPowerSeries π₀ h}) (↑u⁻¹ : MvPowerSeries (Fin n) (WittVector p O)), ?_⟩
      rw [map_mul, ← e3, mul_assoc, ← map_mul, ← map_mul, Units.mul_inv, map_one,
        map_one, mul_one]
    | algebraMap r => intro hL; exact ⟨ι r, (hφ r).symm⟩
    | add x y hx hy ihx ihy =>
      intro hL
      have := add_mem (ihx (hle hx)) (ihy (hle hy))
      rwa [← RingHom.map_add] at this
    | mul x y hx hy ihx ihy =>
      intro hL
      have := mul_mem (ihx (hle hx)) (ihy (hle hy))
      rwa [← map_mul] at this
  obtain ⟨σ, hσ⟩ := exists_ringHom_comp_eq_of_injective (θ.comp (algebraMap ↥(Algebra.adjoin R (Set.range fun i => algebraMap R (FractionRing R) (f i) / algebraMap R (FractionRing R) (f 0))) ↥(integralClosure ↥(Algebra.adjoin R (Set.range fun i => algebraMap R (FractionRing R) (f i) / algebraMap R (FractionRing R) (f 0))) (FractionRing R)))) (algebraMap (MvPowerSeries (Fin n) (WittVector p O) ⧸ (Ideal.span {distinguishedPowerSeries π₀ h})) (Localization.Away (Ideal.Quotient.mk (Ideal.span {distinguishedPowerSeries π₀ h}) (algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O)) (WittVector.teichmuller p a))))) hinj
    (fun y => hR0 y.1 y.2 _)
  have hθ : ∀ x, θ x ∈ (algebraMap (MvPowerSeries (Fin n) (WittVector p O) ⧸ (Ideal.span {distinguishedPowerSeries π₀ h})) (Localization.Away (Ideal.Quotient.mk (Ideal.span {distinguishedPowerSeries π₀ h}) (algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O)) (WittVector.teichmuller p a))))).range := fun x =>
    mem_range_of_isIntegral_localization V π₀ h hπ ha (θ x) (IsIntegral.map_of_comp_eq σ θ (RingHom.ext hσ) (integralClosure.isIntegral x))
  obtain ⟨κ, hκ⟩ := exists_ringHom_comp_eq_of_injective θ (algebraMap (MvPowerSeries (Fin n) (WittVector p O) ⧸ (Ideal.span {distinguishedPowerSeries π₀ h})) (Localization.Away (Ideal.Quotient.mk (Ideal.span {distinguishedPowerSeries π₀ h}) (algebraMap (WittVector p O) (MvPowerSeries (Fin n) (WittVector p O)) (WittVector.teichmuller p a))))) hinj hθ
  exact ⟨κ, fun r hr => hinj (by rw [hκ]; exact hφ r)⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
