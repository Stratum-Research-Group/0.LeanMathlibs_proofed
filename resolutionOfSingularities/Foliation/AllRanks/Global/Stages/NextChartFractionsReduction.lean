import Foliation.AllRanks.Global.Stages.BlowupPointsNormal
import Foliation.AllRanks.Global.Stages.RootChartFractionFieldFinite
import Foliation.AllRanks.Global.Stages.IntegrallyClosedSubalgebra

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification Resolution Stages

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def NextChartFractionsOfIntegralClosure (Good : CoverGoodness k E) : Prop :=
  ∀ (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K) (V Y : Model k K)
    (CS : ChartSystem k E K) {ρ n : ℕ} (P : PresentationSystem K CS ρ n) (Yi : Model k K) (sys : StageSystem K CS n) (v : List ℚ)
    (j : Subalgebra k E → Set E) (e N' : ℕ) (c : IdealSheaf k K),
    StepHypotheses Good K F X π V Y CS P Yi sys v j e N' c → ∀ sys' : StageSystem K CS n, ConstructedNextSystem K P X π Yi sys v j e c sys' →
    ∀ a (Q : Ideal (sys'.chart K a)), Q.IsPrime → ∀ R ∈ normalizedBlowup Yi c, LiesOverPoint K (sys'.chart K a) Q R →
      ∀ x ∈ sys'.chart K a,
        ∃ t ∈ integralClosureIn K R (IntermediateField.adjoin k (sys'.chart K a : Set E)),
        ∃ w ∈ integralClosureIn K R (IntermediateField.adjoin k (sys'.chart K a : Set E)),
          w ≠ 0 ∧ w⁻¹ ∈ locE (sys'.chart K a) Q ∧ x = t / w

section

theorem exists_maximal_locE_eq_locE_integralClosure (B : Subalgebra k E) (hB : IsIntClosedInFracE B) (Q : Ideal B) (hQ : Q.IsPrime) (R1 : Subalgebra k E)
    (hRL : ∀ r ∈ R1, r ∈ IntermediateField.adjoin k (B : Set E)) (hdom : Dominates (locE B Q) R1)
    (hcrux : ∀ x ∈ B, ∃ t ∈ (integralClosure R1 E).restrictScalars k ⊓ (IntermediateField.adjoin k (B : Set E)).toSubalgebra,
      ∃ w ∈ (integralClosure R1 E).restrictScalars k ⊓ (IntermediateField.adjoin k (B : Set E)).toSubalgebra,
        w ≠ 0 ∧ w⁻¹ ∈ locE B Q ∧ x = t / w) :
    ∃ M : Ideal ↥((integralClosure R1 E).restrictScalars k ⊓ (IntermediateField.adjoin k (B : Set E)).toSubalgebra),
      M.IsMaximal ∧
      locE B Q = locE ((integralClosure R1 E).restrictScalars k ⊓ (IntermediateField.adjoin k (B : Set E)).toSubalgebra) M := by
  set S1 := (integralClosure R1 E).restrictScalars k ⊓ (IntermediateField.adjoin k (B : Set E)).toSubalgebra with hS1
  set O := locE B Q with hOdef
  have hOeq : O = Statement.RationalCharts.localizationAt B Q := localizationAt_inverses_eq_localizationAt_fractions B Q hQ
  have hBO : B ≤ O := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hinvO : ∀ b : B, b ∉ Q → (b : E)⁻¹ ∈ O := fun b hb => Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)
  have hloc : IsLocalRing O := by rw [hOeq]; exact Local.Slicing.isLocalRing_localizationAt B Q hQ
  have hic : IsIntegrallyClosed B := (KummerCharts.isIntegrallyClosed_subalgebra_iff B).2 (fun x hx hfr => hB x hfr hx)
  have hicO : IsIntegrallyClosed (Statement.RationalCharts.localizationAt B Q) := Local.Slicing.isIntegrallyClosed_localizationAt B Q hQ hic

  have hS1O : S1 ≤ O := by
    intro y hy
    have hyi : IsIntegral R1 y := hy.1
    have hyO : IsIntegral O y := isIntegral_mono_subalgebra hdom.1 hyi
    have hya : y ∈ IntermediateField.adjoin k (B : Set E) := hy.2
    rw [IntermediateField.mem_adjoin_iff_div] at hya
    obtain ⟨a, ha, b, hb, rfl⟩ := hya
    rw [Algebra.adjoin_eq] at ha hb
    by_cases hb0 : b = 0
    · rw [hb0, div_zero]; exact O.zero_mem
    · rw [hOeq] at hyO ⊢
      exact (KummerCharts.isIntegrallyClosed_subalgebra_iff _).1 hicO _ hyO
        ⟨a, (hOeq ▸ hBO) ha, b, (hOeq ▸ hBO) hb, hb0, rfl⟩
  have hunit : ∀ z : O, IsUnit z ↔ ((z : E) ≠ 0 ∧ (z : E)⁻¹ ∈ O) := by
    intro z
    constructor
    · rintro ⟨w, rfl⟩
      have h2 : ((w : O) : E) * (((w⁻¹ : Oˣ) : O) : E) = 1 := by
        rw [← Subalgebra.coe_mul, Units.mul_inv, Subalgebra.coe_one]
      refine ⟨left_ne_zero_of_mul_eq_one h2, ?_⟩
      rw [inv_eq_of_mul_eq_one_right h2]
      exact ((w⁻¹ : Oˣ) : O).2
    · rintro ⟨h0, hinv⟩
      refine isUnit_iff_exists_inv.2 ⟨⟨_, hinv⟩, Subtype.ext ?_⟩
      show (z : E) * (z : E)⁻¹ = 1
      exact mul_inv_cancel₀ h0
  let M : Ideal S1 := (IsLocalRing.maximalIdeal O).comap (Subalgebra.inclusion hS1O)
  have hnotM : ∀ y : S1, y ∉ M ↔ ((y : E) ≠ 0 ∧ (y : E)⁻¹ ∈ O) := by
    intro y
    show Subalgebra.inclusion hS1O y ∉ IsLocalRing.maximalIdeal O ↔ _
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not, hunit]
    rfl

  have hR1S1 : R1 ≤ S1 := fun r hr => ⟨isIntegral_subalgebra_of_mem hr, hRL r hr⟩
  let _ : Algebra R1 S1 := (Subalgebra.inclusion hR1S1).toRingHom.toAlgebra
  have : IsScalarTower R1 S1 E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.IsIntegral R1 S1 := ⟨fun y => by
    have hinj : Function.Injective (IsScalarTower.toAlgHom R1 S1 E) := Subtype.val_injective
    exact (isIntegral_algHom_iff _ hinj).1 y.2.1⟩
  have : M.IsPrime := Ideal.comap_isPrime _ _
  have hMmax : M.IsMaximal := by
    apply Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := R1)
    refine ⟨⟨fun htop => ?_, fun J hJ => ?_⟩⟩
    · have h1 : (1 : R1) ∈ M.under R1 := htop ▸ Submodule.mem_top
      have h2 : (algebraMap R1 S1 1) ∉ M := by
        rw [map_one, hnotM]
        exact ⟨one_ne_zero, by rw [Subalgebra.coe_one, inv_one]; exact O.one_mem⟩
      exact h2 h1
    · obtain ⟨r, hrJ, hrP⟩ := SetLike.exists_of_lt hJ
      have hr : ((r : E) ≠ 0 ∧ (r : E)⁻¹ ∈ O) := (hnotM (algebraMap R1 S1 r)).1 hrP
      have hU : IsUnitIn R1 (r : E) := by
        by_contra hn
        have h3 : (r : E) ∈ nonUnits R1 := ⟨r.2, hn⟩
        exact (hdom.2 h3).2 ⟨hdom.1 r.2, hr.1, hr.2⟩
      have hru : IsUnit r := isUnit_iff_exists_inv.2 ⟨⟨_, hU.2.2⟩, Subtype.ext (mul_inv_cancel₀ hr.1)⟩
      exact Ideal.eq_top_of_isUnit_mem J hrJ hru
  refine ⟨M, hMmax, le_antisymm ?_ ?_⟩
  · refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
    · intro x hx
      obtain ⟨t, ht, w, hw, hw0, hinv, rfl⟩ := hcrux x hx
      have hwM : (⟨w, hw⟩ : S1) ∉ M := (hnotM _).2 ⟨hw0, hinv⟩
      rw [div_eq_mul_inv]
      exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl ht))
        (Algebra.subset_adjoin (Or.inr ⟨⟨w, hw⟩, hwM, rfl⟩))
    · rintro _ ⟨b, hb, rfl⟩
      obtain ⟨t, ht, w, hw, hw0, hinv, htw⟩ := hcrux b b.2
      have hb0 : (b : E) ≠ 0 := Local.Slicing.coe_ne_zero_of_not_mem_prime B Q hQ hb
      have htbw : t = b * w := by rw [htw, div_mul_cancel₀ _ hw0]
      have ht0 : t ≠ 0 := by rw [htbw]; exact mul_ne_zero hb0 hw0
      have htinv : t⁻¹ ∈ O := by
        rw [htbw, mul_inv]; exact O.mul_mem (hinvO b hb) hinv
      have htM : (⟨t, ht⟩ : S1) ∉ M := (hnotM _).2 ⟨ht0, htinv⟩
      have hbinv : (b : E)⁻¹ = w * t⁻¹ := by
        rw [htbw, mul_inv, mul_comm (b : E)⁻¹, ← mul_assoc, mul_inv_cancel₀ hw0, one_mul]
      rw [hbinv]
      exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl hw))
        (Algebra.subset_adjoin (Or.inr ⟨⟨t, ht⟩, htM, rfl⟩))
  · refine Algebra.adjoin_le (Set.union_subset hS1O ?_)
    rintro _ ⟨y, hy, rfl⟩
    exact ((hnotM y).1 hy).2

end

theorem nextLocalRingsFromIntegralClosure_of_nextChartFractionsOfIntegralClosure (Good : CoverGoodness k E) (hC : NextChartFractionsOfIntegralClosure Good) : NextLocalRingsFromIntegralClosure Good := by
  intro K F X π V Y CS ρ n P Yi sys v j e N' c hctx sys' hb a Q hQ R hR hlo
  have hfin := (newChartFractionFieldFinite_holds Good K F X π V Y CS P Yi sys v j e N' c hctx sys' hb a).1
  refine exists_maximal_locE_eq_locE_integralClosure (sys'.chart K a) (isIntClosedInFracE_normE _) Q hQ (Statement.mapToExtension K R) ?_ hlo
    (hC K F X π V Y CS P Yi sys v j e N' c hctx sys' hb a Q hQ R hR hlo)
  rintro _ ⟨x, -, rfl⟩
  exact hfin x

end Foliation.AllRanks.Global.Stages

end
