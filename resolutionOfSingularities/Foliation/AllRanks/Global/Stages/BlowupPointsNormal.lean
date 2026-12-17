import Foliation.AllRanks.Global.Stages.NextPrimesOverPoint
import Foliation.AllRanks.Local.Slicing.SliceDataForLowerRank
import Foliation.AllRanks.Global.KummerCharts.KummerChartNormal

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Desingularization.LogRegularModels Compat.Torification Resolution

universe u

section

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem localizationAt_inverses_eq_localizationAt_fractions (A : Subalgebra k K) (p : Ideal A) (hp : p.IsPrime) :
    localizationAt A p = Statement.RationalCharts.localizationAt A p := by
  apply le_antisymm
  · refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨b, hb, rfl⟩)
    · exact Local.Slicing.mem_localizationAt_of_mem A hp ⟨x, hx⟩
    · exact (Local.Slicing.mem_localizationAt_iff A p hp _).2 ⟨1, b, hb, by simp⟩
  · refine Algebra.adjoin_le ?_
    rintro x ⟨a, b, hb, rfl⟩
    rw [div_eq_mul_inv]
    exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl a.2)) (Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩))

theorem exists_div_of_le_of_exists_div {A B : Subalgebra k K} (h : A ≤ B) (hA : ∀ x : K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b) :
    ∀ x : K, ∃ a ∈ B, ∃ b ∈ B, b ≠ 0 ∧ x = a / b := fun x => by
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA x
  exact ⟨a, h ha, b, h hb, hb0, rfl⟩

theorem isFractionRing_of_exists_div (B : Subalgebra k K) (hF : ∀ x : K, ∃ a ∈ B, ∃ b ∈ B, b ≠ 0 ∧ x = a / b) :
    IsFractionRing B K := by
  have : FaithfulSMul B K := (faithfulSMul_iff_algebraMap_injective B K).2 Subtype.val_injective
  refine IsFractionRing.of_field (R := B) (K := K) (fun z => ?_)
  obtain ⟨a, ha, b, hb, -, rfl⟩ := hF z
  exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩

theorem isIntegral_of_mem_normalize {B : Subalgebra k K} {x : K} (hx : x ∈ normalization B) : IsIntegral B x := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hx
  | algebraMap r => exact isIntegral_algebraMap (R := B) (x := algebraMap k B r)
  | add x y _ _ a b => exact a.add b
  | mul x y _ _ a b => exact a.mul b

theorem subalgebra_le_normalize (B : Subalgebra k K) : B ≤ normalization B := fun x hx =>
  Algebra.subset_adjoin (isIntegral_algebraMap (R := B) (x := (⟨x, hx⟩ : B)))

theorem normalize_isIntegrallyClosed (B : Subalgebra k K) : IsIntegrallyClosed (normalization B) := by
  rw [KummerCharts.isIntegrallyClosed_subalgebra_iff]
  intro x hx _
  exact Algebra.subset_adjoin
    (KummerCharts.isIntegral_trans_subalgebra B (normalization B) (fun c hc => isIntegral_of_mem_normalize hc) hx)

theorem isLocalRing_isIntegrallyClosed_of_mem_nbl {Yi W : Model k K} (hW : IsOpenSubspace Yi W) (c : IdealSheaf k K) (R : Subalgebra k K) (hR : R ∈ normalizedBlowup Yi c) :
    IsLocalRing R ∧ IsIntegrallyClosed R ∧ IsFractionRing R K := by
  obtain ⟨R0, hR0, f, -, -, A, hA, hRA, -⟩ := hR
  obtain ⟨p, hp, rfl⟩ := hRA
  obtain ⟨A0, hA0, hR0s, -⟩ := hW.2 R0 hR0
  obtain ⟨p0, -, rfl⟩ := hR0s
  have h1 : A0 ≤ localizationAt A0 p0 := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have h2 : localizationAt A0 p0 ≤ A := by
    rw [hA]
    exact fun x hx => subalgebra_le_normalize _ (Algebra.subset_adjoin (Or.inl hx))
  have h3 : A ≤ localizationAt A p := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hfr := exists_div_of_le_of_exists_div (h1.trans (h2.trans h3)) hA0.2.1
  have hic : IsIntegrallyClosed A := by rw [hA]; exact normalize_isIntegrallyClosed _
  refine ⟨?_, ?_, isFractionRing_of_exists_div _ hfr⟩
  · rw [localizationAt_inverses_eq_localizationAt_fractions A p hp]; exact Local.Slicing.isLocalRing_localizationAt A p hp
  · rw [localizationAt_inverses_eq_localizationAt_fractions A p hp]; exact Local.Slicing.isIntegrallyClosed_localizationAt A p hp hic

end

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem normalizedBlowupPointsNormal_holds (Good : CoverGoodness k E) : NormalizedBlowupPointsNormal Good := by
  intro K F X π V Y CS ρ n P Yi sys v j e N' c hctx R hR
  obtain ⟨W, -, hW⟩ := hctx.2.2.2.2.2.2.2.1
  exact isLocalRing_isIntegrallyClosed_of_mem_nbl hW c R hR

end Foliation.AllRanks.Global.Stages

end
