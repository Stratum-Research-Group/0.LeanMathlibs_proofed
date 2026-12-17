import Desingularization.FunctorialResolution.ChainConstruction.FittingIdealInSpan
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.ChainConstruction

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.JetTubes Desingularization.FunctorialResolution Desingularization.FunctorialResolution.GroupoidQuotient

noncomputable section

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] [IsLocalization (nonZeroDivisors A) K]

lemma toFractionRing_algebraMap (b : A) (hb : b ∈ nonZeroDivisors A) (x : K) :
    awayToFraction b hb (algebraMap K (Localization.Away (algebraMap A K b)) x) = x := by
  rw [awayToFraction.eq_1]
  exact IsLocalization.Away.lift_eq _ _ x

lemma toFractionRing_algebraMap_base (b : A) (hb : b ∈ nonZeroDivisors A) (a : A) :
    awayToFraction b hb (algebraMap A (Localization.Away (algebraMap A K b)) a) = algebraMap A K a := by
  rw [IsScalarTower.algebraMap_apply A K (Localization.Away (algebraMap A K b)) a]
  exact toFractionRing_algebraMap b hb _

lemma toFractionRing_invSelf (b : A) (hb : b ∈ nonZeroDivisors A) :
    awayToFraction b hb (IsLocalization.Away.invSelf (S := Localization.Away (algebraMap A K b)) (algebraMap A K b)) =
      Ring.inverse (algebraMap A K b) := by
  have hu : IsUnit (algebraMap A K b) := IsLocalization.map_units K (⟨b, hb⟩ : nonZeroDivisors A)
  set z := awayToFraction b hb (IsLocalization.Away.invSelf (S := Localization.Away (algebraMap A K b)) (algebraMap A K b))
  have hz : algebraMap A K b * z = 1 := by
    have h1 := IsLocalization.Away.mul_invSelf (S := Localization.Away (algebraMap A K b)) (algebraMap A K b)
    have h2 := congrArg (awayToFraction b hb) h1
    rwa [map_mul, map_one, toFractionRing_algebraMap] at h2
  calc z = (Ring.inverse (algebraMap A K b) * algebraMap A K b) * z := by
        rw [mul_comm (Ring.inverse _), Ring.mul_inverse_cancel _ hu, one_mul]
    _ = Ring.inverse (algebraMap A K b) := by rw [mul_assoc, hz, mul_one]

def toFractionRingAlgHom (b : A) (hb : b ∈ nonZeroDivisors A) : Localization.Away (algebraMap A K b) →ₐ[A] K :=
  { awayToFraction b hb with commutes' := toFractionRing_algebraMap_base b hb }

lemma isIntegral_map_algHom {L : Type*} [CommRing L] [Algebra A L] (θ : L →ₐ[A] K) (E : Subalgebra A L) {c : L}
    (hc : IsIntegral E c) : IsIntegral (E.map θ) (θ c) := by
  let φ : E →+* E.map θ :=
    ((θ.comp E.val).codRestrict (E.map θ) (fun x => Subalgebra.mem_map.2 ⟨x, x.2, rfl⟩)).toRingHom
  exact IsIntegral.map_of_comp_eq φ θ.toRingHom (by ext x; rfl) hc

lemma toFractionRing_mem_blowupChartAlgebra {mc : ℕ} (cc : Fin mc → A) {𝔟 : Ideal A} (hspan : Ideal.span (Set.range cc) = 𝔟) (b : A)
    (hb : b ∈ nonZeroDivisors A) (y : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔟 b) :
    awayToFraction b hb (y : Localization.Away (algebraMap A K b)) ∈ centerChart (K := K) cc b := by
  set D := Algebra.adjoin A (Set.range (algebraMap A K) ∪
    (fun n => n * Ring.inverse (algebraMap A K b)) '' Set.range (algebraMap A K ∘ cc)) with hD
  have key : ∀ g ∈ 𝔟, algebraMap A K g * Ring.inverse (algebraMap A K b) ∈ D := by
    intro g hg
    rw [← hspan] at hg
    induction hg using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact Algebra.subset_adjoin (Or.inr ⟨algebraMap A K (cc i), ⟨i, rfl⟩, rfl⟩)
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, add_mul]; exact add_mem hx hy
    | smul a x _ hx =>
      rw [smul_eq_mul, map_mul, mul_assoc]
      exact mul_mem (Algebra.subset_adjoin (Or.inl ⟨a, rfl⟩)) hx
  set E := Algebra.adjoin A {x : Localization.Away (algebraMap A K b) | ∃ g ∈ 𝔟,
    x = algebraMap A (Localization.Away (algebraMap A K b)) g * IsLocalization.Away.invSelf (algebraMap A K b)} with hE
  let θ := toFractionRingAlgHom (K := K) b hb
  have hle : ∀ z ∈ E, θ z ∈ D := by
    intro z hz
    have hz' : θ z ∈ E.map θ := Subalgebra.mem_map.2 ⟨z, hz, rfl⟩
    rw [hE, AlgHom.map_adjoin] at hz'
    refine (Algebra.adjoin_le ?_) hz'
    rintro _ ⟨x, ⟨g, hg, rfl⟩, rfl⟩
    show awayToFraction b hb (algebraMap A _ g * IsLocalization.Away.invSelf (algebraMap A K b)) ∈ D
    rw [map_mul, toFractionRing_algebraMap_base, toFractionRing_invSelf]
    exact key g hg
  have hy : IsIntegral E (y : Localization.Away (algebraMap A K b)) := by
    exact y.2
  let φ : E →+* D := ((θ.comp E.val).codRestrict D (fun z => hle z z.2)).toRingHom
  have hint := IsIntegral.map_of_comp_eq φ θ.toRingHom (by ext x; rfl) hy
  rw [centerChart.eq_1, ChainConstruction.normalizedBlowupSubalgebra.eq_1, Subalgebra.mem_restrictScalars,
    mem_integralClosure_iff]
  exact hint

lemma toFractionRing_mem_span_of_mem_map {mc : ℕ} (cc : Fin mc → A) {𝔟 : Ideal A} (hspan : Ideal.span (Set.range cc) = 𝔟) (b : A)
    (hb : b ∈ nonZeroDivisors A) (IS : Ideal A) (y : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔟 b)
    (hy : y ∈ IS.map (algebraMap A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔟 b))) :
    awayToFraction b hb (y : Localization.Away (algebraMap A K b)) ∈
      Submodule.span (centerChart (K := K) cc b) (algebraMap A K '' (IS : Set A)) := by
  let M := Submodule.span (centerChart (K := K) cc b) (algebraMap A K '' (IS : Set A))
  let N := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔟 b
  let J : Ideal N :=
    { carrier := {z | awayToFraction b hb (z : Localization.Away (algebraMap A K b)) ∈ M}
      add_mem' := by
        intro x z hx hz
        simp only [Set.mem_ofPred_eq, Subalgebra.coe_add, map_add] at hx hz ⊢
        exact add_mem hx hz
      zero_mem' := by
        simp only [Set.mem_ofPred_eq, ZeroMemClass.coe_zero, map_zero]
        exact zero_mem _
      smul_mem' := by
        intro r x hx
        simp only [Set.mem_ofPred_eq, smul_eq_mul, Subalgebra.coe_mul, map_mul] at hx ⊢
        have h := Submodule.smul_mem M
          (⟨_, toFractionRing_mem_blowupChartAlgebra cc hspan b hb r⟩ : centerChart (K := K) cc b) hx
        exact h }
  have hIS : IS.map (algebraMap A N) ≤ J := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    show awayToFraction b hb ((algebraMap A N a : N) : Localization.Away (algebraMap A K b)) ∈ M
    rw [show ((algebraMap A N a : N) : Localization.Away (algebraMap A K b)) =
      algebraMap A (Localization.Away (algebraMap A K b)) a from rfl, toFractionRing_algebraMap_base]
    exact Submodule.subset_span ⟨a, ha, rfl⟩
  exact hIS hy

end

theorem normalized_chart_set_in_span : NormalizedChartSetInSpan.{u} := by
  intro k _ _ _ p _ _ A K _ _ _ _ _ hft hred 𝔠 IS Q q m _ S T6 hρ F ι Λ _ _ Ach ci cj hh J k₀ d s e hR hdim harcs hjet
    mc cc hspan hcc c c' hc hc' hc𝔠 hc'm hnz ρ hX
  rintro _ ⟨y, hy, rfl⟩
  have h1 : ρ y ∈ IS.map (algebraMap A (Q.Chart hc hc')) :=
    (Ideal.span_singleton_le_iff_mem _).2 (chartParameter_mem_map hR hc hc' hc'm)
      (weightedFittingIdeal_le_span_chartParameter k Q hc hc' s e (Ideal.mem_comap.1 hy))
  exact toFractionRing_mem_span_of_mem_map cc hspan (c * c') hnz IS y (mem_map_of_chartMap_mem_map hR hX y h1)

theorem exists_normalized_chart_generators_of_compatible_power_agree (hC : NormalizedChartSetsCompatible.{u}) (hP : NormalizedChartSetContainsPower.{u}) (hE : NormalizedChartSetsAgree.{u}) (hI : IntegralClosureFiniteType.{u}) : ExistsBlowupCenterGenerators.{u} := by
  exact exists_normalized_chart_generators_of_parts hC hP normalized_chart_set_in_span hE hI

end

end Desingularization.FunctorialResolution.ChainConstruction
