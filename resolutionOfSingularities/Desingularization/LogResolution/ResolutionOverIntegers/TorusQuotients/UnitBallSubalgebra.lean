import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ChartSeminorm
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} [Algebra k (WittVector p O)]
variable (hCy : UntiltFieldIsValued V)

def unitBallSubalgebra (X : UntiltPoint V k K') (ι : K →ₐ[k] K') : Subalgebra k K where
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
    refine ⟨hm, seminorm_le_one_of_eval_mem_untiltRing hCy X hm (algebraMap k (UntiltRing V X.ξ) r) ?_⟩
    have : (⟨ι (algebraMap k K r), hm⟩ : X.R) = algebraMap k X.R r := Subtype.ext (AlgHom.commutes ι r)
    rw [this, AlgHom.commutes, ← IsScalarTower.algebraMap_apply]

include hCy in
theorem inv_mem_unitBallSubalgebra_of_seminorm_eq_one (X : UntiltPoint V k K') (ι : K →ₐ[k] K') {f : K} (hf : f ∈ unitBallSubalgebra hCy X ι) (h : X.seminorm (ι f) = 1) :
    f⁻¹ ∈ unitBallSubalgebra hCy X ι := by
  have key := inv_mem_support_of_seminorm_eq_one hCy X hf.1 h
  rw [← map_inv₀] at key
  exact ⟨key.1, key.2.le⟩

instance instIsLocalRingUnitBallSubalgebra (X : UntiltPoint V k K') (ι : K →ₐ[k] K') : IsLocalRing (unitBallSubalgebra hCy X ι) := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  have unit_of : ∀ b : unitBallSubalgebra hCy X ι, X.seminorm (ι (b : K)) = 1 → IsUnit b := by
    intro b hb
    have hb0 : (b : K) ≠ 0 := by
      intro h; rw [h, map_zero] at hb
      have h0 := (seminorm_eq_zero_iff_not_isUnitIn hCy X (zero_mem X.R)).2 (fun hu => hu.2.1 rfl)
      rw [h0] at hb; exact zero_ne_one hb
    refine IsUnit.of_mul_eq_one (a := b) ⟨_, inv_mem_unitBallSubalgebra_of_seminorm_eq_one hCy X ι b.2 hb⟩ (Subtype.ext ?_)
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
    by_contra hc; rw [not_le] at hc
    exact absurd hadd (not_le.2 (max_lt hc hlt))

theorem exists_valuationSubalgebra_dominates (B : Subalgebra k K) [hB : IsLocalRing B] :
    ∃ W : Subalgebra k K, (∀ x : K, x ∈ W ∨ x⁻¹ ∈ W) ∧ B ≤ W ∧ ∀ f ∈ B, f ≠ 0 → f⁻¹ ∈ W → f⁻¹ ∈ B := by
  have : IsLocalRing B.toSubring := hB
  let L : LocalSubring K := LocalSubring.mk B.toSubring
  obtain ⟨W, hW⟩ := L.exists_le_valuationSubring
  obtain ⟨hle, hloc⟩ := (LocalSubring.le_def).1 hW
  have hle' : ∀ x ∈ B, x ∈ W.toSubring := fun x hx => hle hx
  refine ⟨{ toSubsemiring := W.toSubring.toSubsemiring, algebraMap_mem' := fun r => hle' _ (B.algebraMap_mem r) },
    fun x => W.mem_or_inv_mem x, fun x hx => hle' x hx, fun f hf h0 hi => ?_⟩
  have hu : IsUnit (Subring.inclusion hle (⟨f, hf⟩ : L.toSubring)) :=
    IsUnit.of_mul_eq_one (⟨f⁻¹, hi⟩ : W.toSubring) (Subtype.ext (mul_inv_cancel₀ h0))
  obtain ⟨u, hu'⟩ := hloc.map_nonunit _ hu
  have hg : ((⟨f, hf⟩ : L.toSubring) : K) * ((u⁻¹ : (L.toSubring)ˣ) : L.toSubring) = 1 := by
    rw [← hu']; exact congrArg Subtype.val u.mul_inv
  have hg' : f * (((u⁻¹ : (L.toSubring)ˣ) : L.toSubring) : K) = 1 := hg
  rw [← eq_inv_of_mul_eq_one_right hg']
  exact ((u⁻¹ : (L.toSubring)ˣ) : L.toSubring).2

theorem eq_of_isSeparatedSpace_of_dominates {U : PointSpace k K} (hU : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SeparatedSpaceBall.IsSeparatedSpace U) (B : Subalgebra k K) [IsLocalRing B]
    {R₁ R₂ : Subalgebra k K} (h₁ : R₁ ∈ U) (h₂ : R₂ ∈ U) (d₁ : Dominates B R₁) (d₂ : Dominates B R₂) : R₁ = R₂ := by
  obtain ⟨W, hW, hBW, hinv⟩ := exists_valuationSubalgebra_dominates B
  have dom : ∀ R, Dominates B R → Dominates W R := by
    intro R d
    refine ⟨d.1.trans hBW, fun f hf => ?_⟩
    obtain ⟨hfB, hnu⟩ := d.2 hf
    exact ⟨hBW hfB, fun hu => hnu ⟨hfB, hu.2.1, hinv f hfB hu.2.1 hu.2.2⟩⟩
  exact hU R₁ h₁ R₂ h₂ W hW (dom R₁ d₁) (dom R₂ d₂)

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra
