import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.WeightIdealCosupport
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.GaussPointExistenceHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.MoveEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightIdealPullback end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightIdealPullback
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart 
universe u

namespace WeightIdealValueSet
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent 
section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {V : PerfectCompleteValuation p O}
  {mtΛ : ℕ} {tΛ : Fin mtΛ → k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.WeightIdealValueSet.seminorm_add_le_max (hT : ∀ (mt : ℕ) (t : Fin mt → k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointHasSeminorm k t) (hCy : UntiltFieldIsValued V) (P : UntiltPoint V k K tΛ) {x y : K} (hx : x ∈ P.R) (hy : y ∈ P.R) :
    P.seminorm (x + y) ≤ max (P.seminorm x) (P.seminorm y) := by
  obtain ⟨w, hw⟩ := hT _ tΛ K p O V hCy P
  rw [← hw.2, ← hw.2, ← hw.2]
  exact w.add x (hw.1 ▸ hx) y (hw.1 ▸ hy)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.WeightIdealValueSet.seminorm_zero (hT : ∀ (mt : ℕ) (t : Fin mt → k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointHasSeminorm k t) (hCy : UntiltFieldIsValued V) (P : UntiltPoint V k K tΛ) : P.seminorm 0 = 0 := by
  obtain ⟨w, hw⟩ := hT _ tΛ K p O V hCy P
  rw [← hw.2]
  exact (w.supp 0 (zero_mem _)).2 (fun h => h.2.1 rfl)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.WeightIdealValueSet.valueSet (P : UntiltPoint V k K tΛ) (J : IdealSheaf k K) (R : Subalgebra k K) : Set ℝ := {t | ∃ f ∈ J R, t = P.seminorm f}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.WeightIdealValueSet.untiltIdealNorm_eq_sSup_valueSet (hT : ∀ (mt : ℕ) (t : Fin mt → k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointHasSeminorm k t) (hF : ValuativePointProperties k) (hCy : UntiltFieldIsValued V) {W : PointSpace k K} (hW : IsNormalVariety W)
    {R : Subalgebra k K} (hR : R ∈ W) {P : UntiltPoint V k K tΛ} (hc : IsCenter P R) (J : IdealSheaf k K) :
    untiltIdealNorm W J P = sSup (valueSet P J R) := by
  unfold untiltIdealNorm valueSet
  congr 1
  ext t
  constructor
  · rintro ⟨R', hR', hc', f, hf, rfl⟩
    obtain ⟨w, hw⟩ := hT _ tΛ K p O V hCy P
    have : R' = R := hF.cen_uniq hW hR' hR ((GaussPoint.isCenter_iff_isCenteredAt hw).1 hc') ((GaussPoint.isCenter_iff_isCenteredAt hw).1 hc)
    subst this; exact ⟨f, hf, rfl⟩
  · rintro ⟨f, hf, rfl⟩; exact ⟨R, hR, hc, f, hf, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.WeightIdealValueSet.bddAbove_valueSet {P : UntiltPoint V k K tΛ} {R : Subalgebra k K} (hc : IsCenter P R) {J : IdealSheaf k K} (hJ : J R ⊆ R) :
    BddAbove (valueSet P J R) :=
  ⟨1, by rintro t ⟨f, hf, rfl⟩; exact (hc.2 f (hJ hf)).1⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.WeightIdealValueSet.zero_mem_valueSet (hT : ∀ (mt : ℕ) (t : Fin mt → k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointHasSeminorm k t) (hCy : UntiltFieldIsValued V) (P : UntiltPoint V k K tΛ) {J : IdealSheaf k K} {R : Subalgebra k K}
    (h0 : (0 : K) ∈ J R) : (0 : ℝ) ∈ valueSet P J R := ⟨0, h0, (seminorm_zero hT hCy P).symm⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.WeightIdealValueSet.sSup_valueSet_nonneg (hT : ∀ (mt : ℕ) (t : Fin mt → k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointHasSeminorm k t) (hCy : UntiltFieldIsValued V) {P : UntiltPoint V k K tΛ} {R : Subalgebra k K} (hc : IsCenter P R)
    {J : IdealSheaf k K} (hJ : J R ⊆ R) (h0 : (0 : K) ∈ J R) : 0 ≤ sSup (valueSet P J R) :=
  le_csSup (bddAbove_valueSet hc hJ) (zero_mem_valueSet hT hCy P h0)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.WeightIdealValueSet.idealMul_subset {I J : IdealSheaf k K} {R : Subalgebra k K} (hI : I R ⊆ R) (hJ : J R ⊆ R) : idealMul I J R ⊆ R := by
  intro x hx
  change x ∈ Submodule.span R _ at hx
  induction hx using Submodule.span_induction with
  | mem y hy => obtain ⟨a, ha, b, hb, rfl⟩ := hy; exact mul_mem (hI ha) (hJ hb)
  | zero => exact zero_mem R
  | add y z _ _ a b => exact add_mem a b
  | smul c y _ a => exact mul_mem c.2 a

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.WeightIdealValueSet.sSup_valueSet_idealMul [IsLocalRing k] (hT : ∀ (mt : ℕ) (t : Fin mt → k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointHasSeminorm k t) (hCy : UntiltFieldIsValued V) {P : UntiltPoint V k K tΛ} {R : Subalgebra k K} (hc : IsCenter P R)
    {I J : IdealSheaf k K} (hI : I R ⊆ R) (hJ : J R ⊆ R) (h0I : (0 : K) ∈ I R) (h0J : (0 : K) ∈ J R) :
    sSup (valueSet P (idealMul I J) R) = sSup (valueSet P I R) * sSup (valueSet P J R) := by
  have hMulSubset := idealMul_subset hI hJ
  have bI := bddAbove_valueSet hc hI
  have bJ := bddAbove_valueSet hc hJ
  have bM := bddAbove_valueSet hc hMulSubset
  have nI := sSup_valueSet_nonneg hT hCy hc hI h0I
  have nJ := sSup_valueSet_nonneg hT hCy hc hJ h0J
  have h0M : (0 : K) ∈ idealMul I J R := zero_mem (Submodule.span R _)
  have nM := sSup_valueSet_nonneg hT hCy hc hMulSubset h0M
  have hvR : ∀ x ∈ R, x ∈ P.R := fun x hx => hc.1 hx
  apply le_antisymm
  · apply csSup_le ⟨_, zero_mem_valueSet hT hCy P h0M⟩
    rintro t ⟨f, hf, rfl⟩
    change f ∈ Submodule.span R _ at hf
    have key : f ∈ R ∧ P.seminorm f ≤ sSup (valueSet P I R) * sSup (valueSet P J R) := by
      induction hf using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨a, ha, b, hb, rfl⟩ := hy
        refine ⟨mul_mem (hI ha) (hJ hb), ?_⟩
        rw [GaussPointExistence.seminorm_mul hT hCy P (hvR _ (hI ha)) (hvR _ (hJ hb))]
        exact mul_le_mul (le_csSup bI ⟨a, ha, rfl⟩) (le_csSup bJ ⟨b, hb, rfl⟩) (GaussPointExistence.seminorm_nonneg _ _) nI
      | zero => exact ⟨zero_mem R, by rw [seminorm_zero hT hCy]; exact mul_nonneg nI nJ⟩
      | add y z _ _ a b =>
        exact ⟨add_mem a.1 b.1, (seminorm_add_le_max hT hCy P (hvR _ a.1) (hvR _ b.1)).trans (max_le a.2 b.2)⟩
      | smul c y _ a =>
        refine ⟨mul_mem c.2 a.1, ?_⟩
        change P.seminorm ((c : K) * y) ≤ _
        rw [GaussPointExistence.seminorm_mul hT hCy P (hvR _ c.2) (hvR _ a.1)]
        calc P.seminorm c * P.seminorm y ≤ 1 * P.seminorm y :=
              mul_le_mul_of_nonneg_right (hc.2 c c.2).1 (GaussPointExistence.seminorm_nonneg _ _)
          _ ≤ _ := by rw [one_mul]; exact a.2
    exact key.2
  · rcases eq_or_lt_of_le nJ with hJ0 | hJpos
    · rw [← hJ0, mul_zero]; exact nM
    · rw [← le_div_iff₀ hJpos]
      apply csSup_le ⟨_, zero_mem_valueSet hT hCy P h0I⟩
      rintro t ⟨a, ha, rfl⟩
      rw [le_div_iff₀ hJpos]
      rcases eq_or_lt_of_le (GaussPointExistence.seminorm_nonneg P a) with ha0 | hapos
      · rw [← ha0, zero_mul]; exact nM
      · rw [mul_comm, ← le_div_iff₀ hapos]
        apply csSup_le ⟨_, zero_mem_valueSet hT hCy P h0J⟩
        rintro t ⟨b, hb, rfl⟩
        rw [le_div_iff₀ hapos, mul_comm, ← GaussPointExistence.seminorm_mul hT hCy P (hvR _ (hI ha)) (hvR _ (hJ hb))]
        exact le_csSup bM ⟨a * b, Submodule.subset_span ⟨a, ha, b, hb, rfl⟩, rfl⟩
end
end WeightIdealValueSet
namespace WeightIdealValueSet
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent 
section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {V : PerfectCompleteValuation p O}
  {mtΛ : ℕ} {tΛ : Fin mtΛ → k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.WeightIdealValueSet.weightIdeal_subset {j : ℕ} (G : TorusGrading k K (j + 1)) (l : ℤ) (R : Subalgebra k K) : weightIdeal G l R ⊆ R := by
  intro x hx
  change x ∈ Submodule.span R _ at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hy.1
  | zero => exact zero_mem R
  | add y z _ _ a b => exact add_mem a b
  | smul c y _ a => exact mul_mem c.2 a

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.WeightIdealValueSet.sSup_valueSet_foldr_idealMul_weightIdeal_eq_prod [IsLocalRing k] (hT : ∀ (mt : ℕ) (t : Fin mt → k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointHasSeminorm k t) (hCy : UntiltFieldIsValued V) {P : UntiltPoint V k K tΛ} {R : Subalgebra k K} (hc : IsCenter P R) {j : ℕ}
    (G : TorusGrading k K (j + 1)) (L : List ℤ) :
    L.foldr (fun l J => idealMul (weightIdeal G l) J) (fun R => spanIn R {1}) R ⊆ R ∧
    (0 : K) ∈ L.foldr (fun l J => idealMul (weightIdeal G l) J) (fun R => spanIn R {1}) R ∧
    sSup (valueSet P (L.foldr (fun l J => idealMul (weightIdeal G l) J) (fun R => spanIn R {1})) R) =
      (L.map (fun l => sSup (valueSet P (weightIdeal G l) R))).prod := by
  induction L with
  | nil =>
    have hsub : spanIn R {1} ⊆ (R : Set K) := by
      intro x hx; obtain ⟨c, hc', rfl⟩ := mem_spanIn_singleton_iff.1 hx; rw [mul_one]; exact hc'
    refine ⟨hsub, zero_mem (Submodule.span R _), ?_⟩
    try simp only [List.foldr_nil, List.map_nil, List.prod_nil]
    apply IsGreatest.csSup_eq
    have hu : IsUnitIn R (1 : K) := ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩
    refine ⟨⟨1, Submodule.subset_span rfl, (GaussPointExistence.seminorm_eq_one_of_isUnitIn hc hu).symm⟩, ?_⟩
    rintro t ⟨f, hf, rfl⟩
    exact (hc.2 f (hsub hf)).1
  | cons a L ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    try simp only [List.foldr_cons, List.map_cons, List.prod_cons]
    refine ⟨idealMul_subset (weightIdeal_subset G a R) h1, zero_mem (Submodule.span R _), ?_⟩
    rw [sSup_valueSet_idealMul hT hCy hc (weightIdeal_subset G a R) h1 (zero_mem (Submodule.span R _)) h2, h3]
end
end WeightIdealValueSet

variable (k : Type u) [CommRing k] [IsLocalRing k]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.weightIdealProductNormConstOfFactors_of_valuativePointProperties (hT : ∀ (mt : ℕ) (t : Fin mt → k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointHasSeminorm k t) (hF : ValuativePointProperties k) (hN : NormalizedBlowupIsVariety k) (hO : OpenSubsetIsVariety k) : WeightIdealProductNormConstOfFactors k := by
  intro K K' K'' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red e mt s t φ F₀ N l X' X'' Nn Dd r T Wp Vp H P hP Q hQ hl
  obtain ⟨-, -, hCy, -, -, -, -, -, -, -, -, hWp, hVp, hne, -, -, -, heq⟩ := H
  obtain ⟨J, ⟨hJ, hJi, -⟩, rfl⟩ := hWp
  have hW := (hN K'' (l + 1) X''.F X''.F.X J X''.F.var X''.F.inv hJ hJi).1
  have hVv := hO K'' Vp _ hW hVp hne
  obtain ⟨R, hR, ⟨hcP, hcQ, -⟩, -⟩ := heq.2 P hP Q hQ
  rw [WeightIdealValueSet.untiltIdealNorm_eq_sSup_valueSet hT hF hCy hVv hR hcP, WeightIdealValueSet.untiltIdealNorm_eq_sSup_valueSet hT hF hCy hVv hR hcQ]
  unfold weightIdealProduct
  rw [(WeightIdealValueSet.sSup_valueSet_foldr_idealMul_weightIdeal_eq_prod hT hCy hcQ X''.F.G _).2.2, (WeightIdealValueSet.sSup_valueSet_foldr_idealMul_weightIdeal_eq_prod hT hCy hcP X''.F.G _).2.2]
  congr 1
  apply List.map_congr_left
  intro lw hlw
  obtain ⟨a, ha, rfl⟩ : ∃ a < r, lw = (a : ℤ) := by simpa using hlw
  have := hl a ha
  rwa [WeightIdealValueSet.untiltIdealNorm_eq_sSup_valueSet hT hF hCy hVv hR hcP, WeightIdealValueSet.untiltIdealNorm_eq_sSup_valueSet hT hF hCy hVv hR hcQ] at this

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
