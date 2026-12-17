import Desingularization.FunctorialResolution.BlowupChartFiniteness.Gluing
import Desingularization.FunctorialResolution.NormalizedChartIdeals.FractionRingDiagonal
import Desingularization.FunctorialResolution.ChainConstruction.FiniteIntegralClosure
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.BlowupChartFiniteness

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.JetTubes Desingularization.FunctorialResolution Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.ChainConstruction Desingularization.FunctorialResolution.ValuativeIdealBounds

private lemma fg_adjoin_subalgebra_union_finite {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]
    (R : Subalgebra A K) (hR : R.FG) {S : Set K} (hS : S.Finite) :
    (Algebra.adjoin A ((R : Set K) ∪ S)).FG := by
  rw [Algebra.adjoin_union, Algebra.adjoin_eq]
  exact hR.sup (Subalgebra.fg_def.mpr ⟨S, hS, rfl⟩)

lemma adjoin_union_mul_inverse_eq {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (R : Subalgebra A K) (G F : Set K)
    (g' : K) (hFG : F ⊆ G) (hGF : ∀ w ∈ G, w ∈ Submodule.span R F) :
    Algebra.adjoin A ((R : Set K) ∪ (fun n => n * Ring.inverse g') '' G) =
      Algebra.adjoin A ((R : Set K) ∪ (fun n => n * Ring.inverse g') '' F) := by
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    rintro x (hx | ⟨w, hw, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl hx)
    · have key : ∀ v ∈ Submodule.span R F, v * Ring.inverse g' ∈
          Algebra.adjoin A ((R : Set K) ∪ (fun n => n * Ring.inverse g') '' F) := by
        intro v hv
        induction hv using Submodule.span_induction with
        | mem y hy => exact Algebra.subset_adjoin (Or.inr ⟨y, hy, rfl⟩)
        | zero => simp
        | add y z _ _ hy hz => rw [add_mul]; exact add_mem hy hz
        | smul r y _ hy =>
          rw [Subalgebra.smul_def, smul_eq_mul, mul_assoc]
          exact mul_mem (Algebra.subset_adjoin (Or.inl r.2)) hy
      exact key w (hGF w hw)
  · exact Algebra.adjoin_mono (Set.union_subset_union_right _ (Set.image_mono hFG))

private lemma centerChart_fg_of_finiteType {k A K : Type u} [Field k] [PerfectField k] [CommRing A] [Algebra k A]
    [CommRing K] [Algebra A K] [IsLocalization (nonZeroDivisors A) K] (hft : Algebra.FiniteType k A)
    (hred : IsReduced A) {mc : ℕ} (cc : Fin mc → A) (b : A) : (centerChart (K := K) cc b).FG := by
  rw [centerChart.eq_1, _root_.Desingularization.FunctorialResolution.ChainConstruction.normalizedBlowupSubalgebra.eq_1]
  apply _root_.Desingularization.FunctorialResolution.ChainConstruction.integralClosure_fg k A K hft hred
  rw [← Algebra.coe_bot]
  exact fg_adjoin_subalgebra_union_finite ⊥ Subalgebra.fg_bot ((Set.finite_range _).image _)

private lemma exists_finite_subset_span_of_subset_noetherian {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]
    (R : Subalgebra A K) [IsNoetherianRing R] (G : Set K) (hG : G ⊆ R) :
    ∃ F ⊆ G, F.Finite ∧ ∀ w ∈ G, w ∈ Submodule.span R F := by
  classical
  obtain ⟨T, hTs, hT⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := R) (M := R)
    (Subtype.val ⁻¹' G)).mp (IsNoetherian.noetherian _)
  refine ⟨Subtype.val '' (T : Set R), ?_, T.finite_toSet.image _, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact hTs ht
  · intro w hw
    have hmem : (⟨w, hG hw⟩ : R) ∈ Submodule.span R (Subtype.val ⁻¹' G : Set R) := Submodule.subset_span hw
    rw [hT] at hmem
    have h2 := Submodule.mem_map_of_mem (f := Algebra.linearMap R K) hmem
    rw [Submodule.map_span] at h2
    exact h2

private lemma awayToFraction_mem_centerChart {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]
    [IsLocalization (nonZeroDivisors A) K] {mc : ℕ} (cc : Fin mc → A) {𝔟 : Ideal A}
    (hspan : Ideal.span (Set.range cc) = 𝔟) (b : A) (hb : b ∈ nonZeroDivisors A)
    (y : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔟 b) :
    awayToFraction b hb (y : Localization.Away (algebraMap A K b)) ∈ centerChart (K := K) cc b := by
  set β : K := algebraMap A K b with hβ
  have hφbase : ∀ a : A, awayToFraction b hb (algebraMap A (Localization.Away β) a) = algebraMap A K a := by
    intro a
    rw [IsScalarTower.algebraMap_apply A K (Localization.Away β), awayToFraction.eq_1, IsLocalization.Away.lift_eq]
    rfl
  have hφinv : awayToFraction b hb (IsLocalization.Away.invSelf (S := Localization.Away β) β) = Ring.inverse β := by
    obtain ⟨u, hu⟩ : IsUnit β := IsLocalization.map_units K (⟨b, hb⟩ : nonZeroDivisors A)
    have hinv : Ring.inverse β = ↑u⁻¹ := by rw [← hu, Ring.inverse_unit]
    have h1 := congrArg (awayToFraction b hb) (IsLocalization.Away.mul_invSelf (S := Localization.Away β) β)
    rw [map_mul, map_one] at h1
    rw [hinv]
    apply Units.eq_inv_of_mul_eq_one_left
    have h2 : awayToFraction b hb (algebraMap K (Localization.Away β) β) = β := by
      rw [awayToFraction.eq_1, IsLocalization.Away.lift_eq]
      rfl
    rw [h2] at h1
    rw [hu]
    exact h1
  let θ : Localization.Away β →ₐ[A] K := { awayToFraction b hb with commutes' := hφbase }
  set E' : Subalgebra A K := Algebra.adjoin A (Set.range (algebraMap A K) ∪
    (fun n => n * Ring.inverse β) '' Set.range (algebraMap A K ∘ cc)) with hE'
  have hgen : ∀ g ∈ 𝔟, algebraMap A K g * Ring.inverse β ∈ E' := by
    intro g hg
    rw [← hspan] at hg
    induction hg using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact Algebra.subset_adjoin (Or.inr ⟨algebraMap A K (cc i), ⟨i, rfl⟩, rfl⟩)
    | zero => simp
    | add x z _ _ hx hz => rw [map_add, add_mul]; exact add_mem hx hz
    | smul a x _ hx =>
      rw [smul_eq_mul, map_mul, mul_assoc]
      exact mul_mem (Algebra.subset_adjoin (Or.inl ⟨a, rfl⟩)) hx
  set E : Subalgebra A (Localization.Away β) := Algebra.adjoin A {x | ∃ g ∈ 𝔟, x =
    algebraMap A (Localization.Away β) g * IsLocalization.Away.invSelf β} with hE
  have hmap : ∀ x : E, θ x ∈ E' := by
    rintro ⟨x, hx⟩
    have h1 : θ x ∈ E.map θ := Subalgebra.mem_map.mpr ⟨x, hx, rfl⟩
    rw [hE, AlgHom.map_adjoin] at h1
    refine (Algebra.adjoin_le ?_) h1
    rintro _ ⟨z, ⟨g, hg, rfl⟩, rfl⟩
    change awayToFraction b hb (algebraMap A (Localization.Away β) g * IsLocalization.Away.invSelf β) ∈ E'
    rw [map_mul, hφbase, hφinv]
    exact hgen g hg
  have hy : IsIntegral E (y : Localization.Away β) := by
    obtain ⟨z, hz⟩ := y
    rw [_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart.eq_1,
      Subalgebra.mem_restrictScalars, mem_integralClosure_iff] at hz
    exact hz
  have hint : IsIntegral E' (awayToFraction b hb (y : Localization.Away β)) :=
    IsIntegral.map_of_comp_eq (((θ.comp E.val).codRestrict E' hmap).toRingHom) (awayToFraction b hb)
      (by ext x; rfl) hy
  rw [centerChart.eq_1, _root_.Desingularization.FunctorialResolution.ChainConstruction.normalizedBlowupSubalgebra.eq_1,
    Subalgebra.mem_restrictScalars, mem_integralClosure_iff]
  exact hint

lemma chart_algebra_adjoin_image_fg {k A K : Type u} [Field k] [PerfectField k] [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
    [IsLocalization (nonZeroDivisors A) K] (hft : Algebra.FiniteType k A) (hred : IsReduced A) {mc : ℕ}
    (cc : Fin mc → A) {𝔟 : Ideal A} (hspan : Ideal.span (Set.range cc) = 𝔟) {b : A} (hb : b ∈ nonZeroDivisors A)
    (I : Ideal (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔟 b)) (g' : K) :
    (_root_.Desingularization.FunctorialResolution.ChainConstruction.normalizedBlowupSubalgebra (A := A) (centerChart (K := K) cc b : Set K)
      ((fun y : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔟 b => awayToFraction b hb (y : Localization.Away (algebraMap A K b))) '' (I : Set _))
      g').FG := by
  classical
  haveI : Algebra.FiniteType k A := hft
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have hRfg : (centerChart (K := K) cc b).FG := centerChart_fg_of_finiteType hft hred cc b
  haveI : IsNoetherianRing (centerChart (K := K) cc b) := isNoetherianRing_of_fg hRfg
  obtain ⟨F, hFG, hFfin, hspanF⟩ := exists_finite_subset_span_of_subset_noetherian (centerChart (K := K) cc b)
    ((fun y : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := K) 𝔟 b =>
      awayToFraction b hb (y : Localization.Away (algebraMap A K b))) '' (I : Set _)) (by
        rintro _ ⟨y, -, rfl⟩
        exact awayToFraction_mem_centerChart cc hspan b hb y)
  rw [_root_.Desingularization.FunctorialResolution.ChainConstruction.normalizedBlowupSubalgebra.eq_1]
  apply _root_.Desingularization.FunctorialResolution.ChainConstruction.integralClosure_fg k A K hft hred
  rw [adjoin_union_mul_inverse_eq (centerChart (K := K) cc b) _ F g' hFG hspanF]
  exact fg_adjoin_subalgebra_union_finite _ hRfg (hFfin.image _)

theorem localized_chart_algebra_fg : GeneratorChartFG.{u} := by
  intro k _ _ _ p _ _ A K _ _ _ _ _ hft hred 𝔠 IS Q q m _ S T6 hρ F ι Λ _ _ Ach ci cj hh J k₀ d s e _ _ _ _ mc cc hspan _ c c' hc hc'
    _ _ hnz ρ _ g _ _
  exact chart_algebra_adjoin_image_fg hft hred cc hspan hnz _ _

end Desingularization.FunctorialResolution.BlowupChartFiniteness
