import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.BallSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UnitBallSubalgebra
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ChartLiftSeminorm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → k}
variable (hCy : UntiltFieldIsValued V)

def unitBallSubalgebra (X : UntiltPoint V k K' t) (ι : K →ₐ[k] K') : Subalgebra k K where
  carrier := {f | ι f ∈ X.R ∧ X.seminorm (ι f) ≤ 1}
  mul_mem' {a b} ha hb := by
    refine ⟨by rw [map_mul]; exact mul_mem ha.1 hb.1, ?_⟩
    rw [map_mul, seminorm_mul hCy X ha.1 hb.1]
    exact mul_le_one₀ ha.2 (seminorm_nonneg X _) hb.2
  add_mem' {a b} ha hb := by
    refine ⟨by rw [map_add]; exact add_mem ha.1 hb.1, ?_⟩
    rw [map_add]; exact (seminorm_add_le_max hCy X ha.1 hb.1).trans (max_le ha.2 hb.2)
  algebraMap_mem' r := by
    have hm : ι (algebraMap k K r) ∈ X.R := by rw [AlgHom.commutes]; exact X.R.algebraMap_mem r
    refine ⟨hm, ?_⟩
    have : (⟨ι (algebraMap k K r), hm⟩ : X.R) = algebraMap k X.R r := Subtype.ext (AlgHom.commutes ι r)
    rw [seminorm_def X hm, this]; exact_mod_cast X.bdd r

include hCy in
theorem inv_mem_of_seminorm_eq_one (X : UntiltPoint V k K' t) (ι : K →ₐ[k] K') {f : K} (hf : f ∈ unitBallSubalgebra hCy X ι) (h : X.seminorm (ι f) = 1) :
    f⁻¹ ∈ unitBallSubalgebra hCy X ι := by
  have := inv_mem_support_and_seminorm_inv_eq_one hCy X hf.1 h
  rw [← map_inv₀] at this
  exact ⟨this.1, this.2.le⟩

include hCy in
theorem seminorm_eq_one_of_inv_mem (X : UntiltPoint V k K' t) (ι : K →ₐ[k] K') {f : K} (hf : f ∈ unitBallSubalgebra hCy X ι)
    (hi : f⁻¹ ∈ unitBallSubalgebra hCy X ι) (h0 : f ≠ 0) : X.seminorm (ι f) = 1 := by
  have := seminorm_mul hCy X hf.1 hi.1
  rw [← map_mul, mul_inv_cancel₀ h0, map_one, seminorm_one hCy] at this
  have h1 := hf.2
  have h2 := hi.2
  have n1 := seminorm_nonneg X (ι f)
  have n2 := seminorm_nonneg X (ι f⁻¹)
  nlinarith

instance instIsLocalRingUnitBallSubalgebra (X : UntiltPoint V k K' t) (ι : K →ₐ[k] K') : IsLocalRing (unitBallSubalgebra hCy X ι) := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  have unit_of : ∀ b : unitBallSubalgebra hCy X ι, X.seminorm (ι (b : K)) = 1 → IsUnit b := by
    intro b hb
    have hb0 : (b : K) ≠ 0 := by
      intro h; rw [h, map_zero] at hb
      have := (seminorm_eq_zero_iff_not_isUnitIn hCy X (zero_mem X.R)).2 (fun hu => hu.2.1 rfl)
      rw [this] at hb; exact zero_ne_one hb
    refine IsUnit.of_mul_eq_one (a := b) ⟨_, inv_mem_of_seminorm_eq_one hCy X ι b.2 hb⟩ (Subtype.ext ?_)
    show (b : K) * (b : K)⁻¹ = 1
    exact mul_inv_cancel₀ hb0
  by_cases ha : X.seminorm (ι (a : K)) = 1
  · exact Or.inl (unit_of a ha)
  · right
    apply unit_of
    have hlt : X.seminorm (ι (a : K)) < 1 := lt_of_le_of_ne a.2.2 ha
    have h1 : ((1 - a : unitBallSubalgebra hCy X ι) : K) = 1 - (a : K) := rfl
    rw [h1]
    have hm : ι (1 - (a : K)) ∈ X.R := (1 - a).2.1
    have hle : X.seminorm (ι (1 - (a : K))) ≤ 1 := (1 - a).2.2
    have hadd := seminorm_add_le_max hCy X hm a.2.1
    rw [← map_add, sub_add_cancel, map_one, seminorm_one hCy] at hadd
    refine le_antisymm hle ?_
    by_contra hc
    rw [not_le] at hc
    exact absurd hadd (not_le.2 (max_lt hc hlt))

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ChartLiftSeminorm
