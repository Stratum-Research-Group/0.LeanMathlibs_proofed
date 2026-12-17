import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.MaximalIdealMembership
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JacobianChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.GeneratedSubringFiniteType
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.JacobianChartSetting
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotientMap
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.ValuationSubring
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.CenteredEmbedding
section
section
open IsLocalRing
universe u

set_option synthInstance.maxHeartbeats 400000

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.isUnit_iff_inv_mem {kb Kb : Type u} [CommRing kb] [Field Kb] [Algebra kb Kb] (Rb : Subalgebra kb Kb) (x : Rb) :
    IsUnit x ↔ (x : Kb) ≠ 0 ∧ (x : Kb)⁻¹ ∈ Rb := by
  constructor
  · rintro ⟨u, rfl⟩
    have e : ((u : Rb) : Kb) * ((u⁻¹ : Rbˣ) : Rb) = 1 := by
      rw [← Subalgebra.coe_mul, Units.mul_inv, Subalgebra.coe_one]
    have h0 : ((u : Rb) : Kb) ≠ 0 := left_ne_zero_of_mul_eq_one e
    refine ⟨h0, ?_⟩
    rw [inv_eq_of_mul_eq_one_right e]
    exact ((u⁻¹ : Rbˣ) : Rb).2
  · rintro ⟨h0, hi⟩
    exact IsUnit.of_mul_eq_one (⟨_, hi⟩ : Rb)
      (Subtype.ext (by rw [Subalgebra.coe_mul, Subalgebra.coe_one]; exact mul_inv_cancel₀ h0))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.mem_nonunits_iff_mem_maximalIdeal {kb Kb : Type u} [CommRing kb] [Field Kb] [Algebra kb Kb] (Rb : Subalgebra kb Kb) [IsLocalRing Rb]
    (x : Rb) : (x : Kb) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn Rb ↔ x ∈ maximalIdeal Rb := by
  rw [mem_maximalIdeal, mem_nonunits_iff, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.isUnit_iff_inv_mem]
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn, Set.mem_setOf_eq, x.2, true_and]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.prod_pow_eq_prod_over_support {M : Type*} [CommMonoid M] {n : ℕ} (xs : Finset (Fin n)) (f : Fin n → M) (α : Fin n → ℕ)
    (h0 : ∀ l, l ∉ xs → α l = 0) :
    ∏ l, f l ^ α l = ∏ i : Fin xs.card, f (xs.orderEmbOfFin rfl i) ^ α (xs.orderEmbOfFin rfl i) := by
  rw [← Finset.prod_subset (Finset.subset_univ xs) (fun l _ hl => by rw [h0 l hl, pow_zero]),
    ← Finset.prod_coe_sort]
  exact (Fintype.prod_equiv (xs.orderIsoOfFin rfl).toEquiv
    (fun j => f (xs.orderEmbOfFin rfl j) ^ α (xs.orderEmbOfFin rfl j)) (fun i : xs => f i ^ α i)
    (fun j => by simp [Finset.coe_orderIsoOfFin_apply])).symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.centered_of_embedding {kb Kb : Type u} [CommRing kb] [Field Kb] [Algebra kb Kb] (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) [IsDomain O]
    (Rb : Subalgebra kb Kb) {S' : Type u} [CommRing S'] (z : Ideal S')
    [(z.map (Ideal.Quotient.mk (Ideal.span {(p : S')}))).IsPrime] (hpz : (p : S') ∈ z)
    (ιK : Kb →+* FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) (ιC : Kb →+* FractionRing O)
    (hemb : ∀ x ∈ Rb, ∃ o : O, ιC x = algebraMap O (FractionRing O) o ∧ (x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn Rb → V.v o < 1))
    (huo : ∀ Q : Ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.generatedSubring Rb z ιK), Q.IsPrime →
      (∀ (y : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.generatedSubring Rb z ιK) (x : Kb), x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn Rb →
        ιK x = algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) (y : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) → y ∈ Q) →
      ∀ y : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.generatedSubring Rb z ιK, y ∈ Q ↔ (y : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) ∈ maximalIdeal (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z))
    (sg : FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) →+* FractionRing O) (hsg : sg.comp ιK = ιC)
    (h1 : ∀ b : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.generatedSubring Rb z ιK, sg (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) (b : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.valuationSubring V) :
    ∀ b : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z, ∃ o : O, sg (algebraMap _ _ b) = algebraMap O _ o ∧ (b ∈ maximalIdeal (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) → V.v o < 1) := by
  let φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.generatedSubring Rb z ιK →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.valuationSubring V :=
    ((sg.comp (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)))).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.generatedSubring Rb z ιK).subtype).codRestrict
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.valuationSubring V) h1
  let Q : Ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.generatedSubring Rb z ιK) := (maximalIdeal (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.valuationSubring V)).comap φ
  have hQ : ∀ y : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.generatedSubring Rb z ιK, y ∈ Q ↔
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.valuationSubring V).valuation (sg (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) (y : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z))) < 1 := fun y =>
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.valuationSubring V).valuation_lt_one_iff (φ y)
  have hiff := huo Q (Ideal.comap_isPrime _ _) (fun y x hx hyx => by
    rw [hQ, ← hyx]
    have : sg (ιK x) = ιC x := by rw [← hsg]; rfl
    obtain ⟨o, ho, hlt⟩ := hemb x hx.1
    rw [this, ho, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.valuationSubring_valuation_lt_one_iff]
    exact hlt hx)
  intro b
  obtain ⟨b₀, s₀, hs₀, e⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.exists_fraction_representative z hpz b
  have hu := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltJacobianChartWithMonomialGenerator.isUnit_of_not_mem z hpz hs₀
  obtain ⟨os, hos⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.mem_valuationSubring_iff V _).1 (h1 ⟨_, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.quotientLocalizationMap_mem_generatedSubring Rb z ιK s₀⟩)
  obtain ⟨ob, hob⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.mem_valuationSubring_iff V _).1 (h1 ⟨_, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.quotientLocalizationMap_mem_generatedSubring Rb z ιK b₀⟩)
  have hsQ : ¬ (V.v os < 1) := by
    intro hlt
    have hm := (hiff ⟨_, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.quotientLocalizationMap_mem_generatedSubring Rb z ιK s₀⟩).1 ((hQ _).2 (by rw [hos, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.valuationSubring_valuation_lt_one_iff]; exact hlt))
    exact (mem_maximalIdeal _).1 hm hu
  have h1le : V.v 1 ≤ V.v os := by rw [map_one]; exact not_lt.mp hsQ
  obtain ⟨c, hc⟩ := V.dvd_of_le 1 os h1le
  refine ⟨ob * c, ?_, fun hb => ?_⟩
  · have e' : algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z s₀) *
        algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) b =
        algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z b₀) := by rw [← map_mul, e]
    have e2 := congrArg sg e'
    simp only [map_mul] at e2
    change sg (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z s₀)) * _ = _ at e2
    rw [hos, hob] at e2
    have e3 : algebraMap O (FractionRing O) c * algebraMap O (FractionRing O) os = 1 := by
      rw [← map_mul, mul_comm, ← hc, map_one]
    calc sg (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) b)
        = algebraMap O (FractionRing O) c * (algebraMap O (FractionRing O) os *
          sg (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) b)) := by rw [← mul_assoc, e3, one_mul]
      _ = algebraMap O (FractionRing O) (ob * c) := by rw [e2, map_mul, mul_comm]
  · have hbm : (⟨_, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.quotientLocalizationMap_mem_generatedSubring Rb z ιK b₀⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.generatedSubring Rb z ιK) ∈ Q := by
      rw [hiff]
      show _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z b₀ ∈ maximalIdeal (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)
      rw [← e]
      exact Ideal.mul_mem_left _ _ hb
    rw [hQ] at hbm
    change (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.valuationSubring V).valuation (sg (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z) (FractionRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.LocalizedQuotient p z)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.quotientLocalizationMap (p : S') z b₀))) < 1 at hbm
    rw [hob, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.valuationSubring_valuation_lt_one_iff] at hbm
    rw [map_mul]
    calc V.v ob * V.v c ≤ V.v ob * 1 := by gcongr; exact V.le_one c
      _ < 1 := by rw [mul_one]; exact hbm

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltSncDataOfUntiltJacobianChart.CenteredEmbedding
