import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.DominantCoefficient
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.AdicCompletionLimits
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.AdicCompletionRegularity
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ExpansionInPowers
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.MonomialChartUniformization
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ClosedBallIdeal
open scoped NNReal IntermediateField
open IsLocalRing

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.DominatedCompletion

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}

private noncomputable def localizationEquivAmbientSubring {κ : Subfield Ω} {l : IntermediateField κ Ω} (S : CoordinateChart p w κ l) :
    S.S ≃+* S.ambientSubring :=
  RingEquiv.ofBijective
    ({ toFun := fun s => ⟨((s : l) : Ω), Subalgebra.mem_map.2 ⟨(s : l), s.2, rfl⟩⟩
       map_one' := rfl
       map_mul' := fun _ _ => rfl
       map_zero' := rfl
       map_add' := fun _ _ => rfl } : S.S →+* S.ambientSubring)
    ⟨fun a b h => by
      have h' := congrArg (fun z : S.ambientSubring => (z : Ω)) h
      exact Subtype.ext (Subtype.ext h'), fun f => by
      obtain ⟨y, hy, hyf⟩ := Subalgebra.mem_map.1 f.2
      exact ⟨⟨y, hy⟩, Subtype.ext hyf⟩⟩

private theorem ambientSubring_isRegularLocalRing_and_dominated {κ : Subfield Ω} {l : IntermediateField κ Ω} (S : CoordinateChart p w κ l) :
    ∃ (_ : IsRegularLocalRing S.ambientSubring) (_ : ∀ f : S.ambientSubring, w (f : Ω) ≤ 1),
      (∀ f : S.ambientSubring, f ∈ maximalIdeal S.ambientSubring ↔ w (f : Ω) < 1) ∧
      ∃ (n : ℕ) (v : Fin n → S.ambientSubring), Ideal.span (Set.range v) = maximalIdeal S.ambientSubring ∧ ringKrullDim S.ambientSubring = n := by
  obtain ⟨hreg, -, -, hle, hmax, hsp, hdim⟩ := S.regm
  let e := localizationEquivAmbientSubring S
  have : IsRegularLocalRing S.ambientSubring := IsRegularLocalRing.of_ringEquiv e
  refine ⟨this, fun f => ?_, fun f => ?_, _, e ∘ Fin.append S.x S.y, ?_, ?_⟩
  · obtain ⟨s, rfl⟩ := e.surjective f
    exact hle s
  · obtain ⟨s, rfl⟩ := e.surjective f
    have h1 := hmax s
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at h1 ⊢
    rw [isUnit_map_iff e s]
    exact h1
  · rw [Set.range_comp]
    have e1 := Ideal.map_span e (Set.range (Fin.append S.x S.y))
    rw [← e1, hsp]
    exact map_ringEquiv_maximalIdeal e
  · rw [← ringKrullDim_eq_of_ringEquiv e, hdim]

theorem isNoetherianRing_completionSubring (hc : ThickLocalUniformization.IsCompleteValuation w) {κ : Subfield Ω} {l : IntermediateField κ Ω} (S : CoordinateChart p w κ l) :
    ∃ hw : ∀ f : S.ambientSubring, w (f : Ω) ≤ 1, IsNoetherianRing (AdicCompletionMembership.completionSubring w S.ambientSubring hw) := by
  obtain ⟨hreg, hw, hdom, n, v, hsp, hdim⟩ := ambientSubring_isRegularLocalRing_and_dominated S
  have := hreg
  refine ⟨hw, ?_⟩
  have := (adicCompletionNoetherianDimPrime S.ambientSubring n v hsp hdim).1
  let Φ' : AdicCompletion (maximalIdeal S.ambientSubring) S.ambientSubring →+* AdicCompletionMembership.completionSubring w S.ambientSubring hw :=
    (CompletionIsomorphism.completionRingHom w S.ambientSubring hw hdom hc).codRestrict _ (CompletionIsomorphism.completionRingHom_mem_completionSubring w S.ambientSubring hw hdom hc)
  refine isNoetherianRing_of_surjective _ _ Φ' ?_
  rintro ⟨y, hy⟩
  obtain ⟨ξ, hξ⟩ := CompletionIsomorphism.exists_completionRingHom_eq_of_mem w S.ambientSubring hw hdom hc y hy
  exact ⟨ξ, Subtype.ext hξ⟩

theorem exists_eq_sum_mul_of_isNoetherianRing {H : Type*} [CommRing H] [IsNoetherianRing H] (ψ : ℕ → H) :
    ∃ N : ℕ, ∀ k, ∃ c : Fin (N + 1) → H, ψ k = ∑ j, c j * ψ (j : ℕ) := by
  let J : ℕ →o Ideal H := ⟨fun n => Ideal.span (ψ '' Set.Iic n),
    fun a b h => Ideal.span_mono (Set.image_mono (Set.Iic_subset_Iic.2 h))⟩
  obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.mpr (inferInstance : IsNoetherian H H) J
  refine ⟨N, fun k => ?_⟩
  have hk : ψ k ∈ J N := by
    rw [hN (max N k) (le_max_left _ _)]
    exact Ideal.subset_span ⟨k, Set.mem_Iic.2 (le_max_right _ _), rfl⟩
  have e : ψ '' Set.Iic N = Set.range (fun j : Fin (N + 1) => ψ (j : ℕ)) := by
    ext y
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, Nat.lt_succ_of_le hi⟩, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨j, Set.mem_Iic.2 (Nat.lt_succ_iff.1 j.2), rfl⟩
  change ψ k ∈ Ideal.span (ψ '' Set.Iic N) at hk
  rw [e] at hk
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun H).1 hk
  exact ⟨c, by rw [← hc]; simp [smul_eq_mul]⟩

private theorem prod_boundaryCoord_zpow_ne_zero {κ : Subfield Ω} {l : IntermediateField κ Ω} (S : CoordinateChart p w κ l)
    (a : Fin (Desingularization.rationalRank (Desingularization.restrict w l)) → ℤ) : (∏ i, ((S.x i : S.S) : l) ^ a i) ≠ 0 := by
  have hCH : RegularChartData.IsRegularChartData (Desingularization.restrict w l) S.S S.x := ⟨S.chart.1, S.chart.2.1⟩
  exact Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hCH.coord_ne_zero i)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.DominatedCompletion

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

open Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.DominatedCompletion

variable (p : ℕ) [Fact p.Prime]

theorem existsDominantCoeffInCompletion : ExistsDominantCoeffInCompletion.{u} p := by
  intro Ω _ _ _ w hc κ l hκ hv hT hMonomialChartUniformization C S1 φ hCS1 hφ hne
  classical
  obtain ⟨hw1, hN1⟩ := isNoetherianRing_completionSubring hc S1
  let ψ : ℕ → AdicCompletionMembership.completionSubring w S1.ambientSubring hw1 := fun k => ⟨φ k, hφ k⟩
  obtain ⟨N, hgen⟩ := exists_eq_sum_mul_of_isNoetherianRing ψ
  have hgenΩ : ∀ k, ∃ c : Fin (N + 1) → Ω, (∀ j, c j ∈ adicCompletion w S1.ambientSubring) ∧ φ k = ∑ j, c j * φ (j : ℕ) := by
    intro k
    obtain ⟨c, hc⟩ := hgen k
    refine ⟨fun j => (c j : Ω), fun j => (c j).2, ?_⟩
    have := congrArg (fun z : AdicCompletionMembership.completionSubring w S1.ambientSubring hw1 => (z : Ω)) hc
    simpa [ψ] using this
  let J : Finset ℕ := (Finset.range (N + 1)).filter (fun j => φ j ≠ 0)
  have hJ0 : ∀ j : Fin (N + 1), (j : ℕ) ∉ J → φ j = 0 := by
    intro j hj
    by_contra h0
    exact hj (Finset.mem_filter.2 ⟨Finset.mem_range.2 j.2, h0⟩)
  have hJne : J.Nonempty := by
    obtain ⟨k, hk⟩ := hne
    obtain ⟨c, -, hck⟩ := hgenΩ k
    by_contra hJ
    rw [Finset.not_nonempty_iff_eq_empty] at hJ
    apply hk
    rw [hck]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [hJ0 j (by rw [hJ]; exact Finset.notMem_empty _), mul_zero]
  obtain ⟨S', hCS', hS1S', -, -, hMh⟩ := existsRefiningChartMonomial p Ω w hc κ l hκ hv hT hMonomialChartUniformization C S1 ∅ ∅ (J.image φ)
    hCS1 (by simp) (by simp) (by
      intro m hm
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hm
      exact ⟨hφ j, (Finset.mem_filter.1 hj).2⟩)
  have hmono : ∀ j, ∃ (e : Ω) (a : Fin (Desingularization.rationalRank (Desingularization.restrict w l)) → ℤ), j ∈ J →
      e ∈ adicCompletion w S'.ambientSubring ∧ e ≠ 0 ∧ e⁻¹ ∈ adicCompletion w S'.ambientSubring ∧ φ j = e * ∏ i, S'.boundary p w i ^ a i := by
    intro j
    by_cases hj : j ∈ J
    · obtain ⟨e, he, he0, hei, a, ha⟩ := hMh (φ j) (Finset.mem_image.2 ⟨j, hj, rfl⟩)
      exact ⟨e, a, fun _ => ⟨he, he0, hei, ha⟩⟩
    · exact ⟨0, 0, fun h => absurd h hj⟩
  choose e a he using hmono
  let monl : ℕ → l := fun j => ∏ i, ((S'.x i : S'.S) : l) ^ a j i
  have hmonl : ∀ j, ((monl j : l) : Ω) = ∏ i, S'.boundary p w i ^ a j i := by
    intro j
    simp [monl, CoordinateChart.boundary]
    exact Finset.prod_congr rfl fun i _ => map_zpow₀ l.val _ _
  have hmonl0 : ∀ j, monl j ≠ 0 := fun j => prod_boundaryCoord_zpow_ne_zero S' (a j)
  let Ml : Finset Ω := J.image (fun j => ((monl j : l) : Ω)) ∪
    ((J ×ˢ J).image (fun q => ((monl q.1 + monl q.2 : l) : Ω))).filter (· ≠ 0)
  obtain ⟨S'', hCS'', hS'S'', -, hMl, hMh2⟩ := existsRefiningChartMonomial p Ω w hc κ l hκ hv hT hMonomialChartUniformization C S' ∅ Ml
    (J.image φ) hCS' (by simp) (by
      intro m hm
      rcases Finset.mem_union.1 hm with hm | hm
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hm
        exact ⟨(monl j).2, fun h => hmonl0 j (Subtype.ext h)⟩
      · obtain ⟨hm1, hm0⟩ := Finset.mem_filter.1 hm
        obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hm1
        exact ⟨(monl q.1 + monl q.2).2, hm0⟩) (by
      intro m hm
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hm
      exact ⟨ClosedBallIdeal.adicCompletion_mono w (fun x hx => hS1S' hx) (hφ j), (Finset.mem_filter.1 hj).2⟩)
  obtain ⟨j0, hj0, hmax⟩ := J.exists_max_image (fun j => w ((monl j : l) : Ω)) hJne
  have hCH : RegularChartData.IsRegularChartData (Desingularization.restrict w l) S''.S S''.x := ⟨S''.chart.1, S''.chart.2.1⟩
  have isMono : ∀ j ∈ J, Desingularization.IsUnitTimesMonomial S''.S S''.x (monl j) := by
    intro j hj
    obtain ⟨gl, hgl, hm⟩ := hMl _ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨j, hj, rfl⟩))
    have : gl = monl j := Subtype.ext hgl
    rw [← this]
    exact hm
  have hratio : ∀ j ∈ J, ((monl j / monl j0 : l) : Ω) ∈ S''.ambientSubring := by
    intro j hj
    have hs : monl j + monl j0 = 0 ∨ Desingularization.IsUnitTimesMonomial S''.S S''.x (monl j + monl j0) := by
      by_cases h0 : monl j + monl j0 = 0
      · exact Or.inl h0
      · right
        obtain ⟨gl, hgl, hm⟩ := hMl _ (Finset.mem_union_right _ (Finset.mem_filter.2
          ⟨Finset.mem_image.2 ⟨(j, j0), Finset.mem_product.2 ⟨hj, hj0⟩, rfl⟩,
            fun h => h0 (Subtype.ext h)⟩))
        have : gl = monl j + monl j0 := Subtype.ext hgl
        rw [← this]
        exact hm
    have hvle : Desingularization.restrict w l (monl j / monl j0) ≤ 1 := by
      show w ((monl j / monl j0 : l) : Ω) ≤ 1
      rw [IntermediateField.coe_div, map_div₀]
      have hpos : 0 < w ((monl j0 : l) : Ω) := by
        rw [pos_iff_ne_zero, ne_eq, map_eq_zero]
        exact fun h => hmonl0 j0 (Subtype.ext h)
      exact (div_le_one hpos).2 (hmax j hj)
    have hmem := hCH.div_mem_of_valuation_le_one (hmonl0 j0) (Or.inr (isMono j hj)) (isMono j0 hj0) hs hvle
    exact Subalgebra.mem_map.2 ⟨_, hmem, rfl⟩
  obtain ⟨_, hw'', -, -⟩ := ambientSubring_isRegularLocalRing_and_dominated S''
  have hle1 : S1.ambientSubring ≤ S''.ambientSubring := fun x hx => hS'S'' (hS1S' hx)
  have hle' : S'.ambientSubring ≤ S''.ambientSubring := fun x hx => hS'S'' hx
  let Hs := AdicCompletionMembership.completionSubring w S''.ambientSubring hw''
  let q : ℕ → Ω := fun j => if j ∈ J then e j * (e j0)⁻¹ * ((monl j / monl j0 : l) : Ω) else 0
  have hq : ∀ j, q j ∈ adicCompletion w S''.ambientSubring := by
    intro j
    by_cases hj : j ∈ J
    · have h1 : e j ∈ Hs := ClosedBallIdeal.adicCompletion_mono w hle' (he j hj).1
      have h2 : (e j0)⁻¹ ∈ Hs := ClosedBallIdeal.adicCompletion_mono w hle' (he j0 hj0).2.2.1
      have h3 : ((monl j / monl j0 : l) : Ω) ∈ Hs := AdicCompletionMembership.mem_adicCompletion_of_mem w _ (hratio j hj)
      have : q j = e j * (e j0)⁻¹ * ((monl j / monl j0 : l) : Ω) := if_pos hj
      rw [this]
      exact Hs.mul_mem (Hs.mul_mem h1 h2) h3
    · have : q j = 0 := if_neg hj
      rw [this]
      exact Hs.zero_mem
  have hφq : ∀ j : Fin (N + 1), φ j = q j * φ j0 := by
    intro j
    by_cases hj : (j : ℕ) ∈ J
    · have : q j = e j * (e j0)⁻¹ * ((monl j / monl j0 : l) : Ω) := if_pos hj
      rw [this, (he j hj).2.2.2, (he j0 hj0).2.2.2, ← hmonl, ← hmonl, IntermediateField.coe_div]
      have h1 : (e j0) ≠ 0 := (he j0 hj0).2.1
      have h2 : ((monl j0 : l) : Ω) ≠ 0 := fun h => hmonl0 j0 (Subtype.ext h)
      field_simp
    · have : q j = 0 := if_neg hj
      rw [this, zero_mul, hJ0 j hj]
  refine ⟨S'', hCS'', fun x hx => hS'S'' (hS1S' hx), j0, (Finset.mem_filter.1 hj0).2,
    hMh2 _ (Finset.mem_image.2 ⟨j0, hj0, rfl⟩), fun k => ?_⟩
  obtain ⟨c, hcm, hck⟩ := hgenΩ k
  refine ⟨∑ j : Fin (N + 1), c j * q j, ?_, ?_⟩
  · refine Hs.sum_mem fun j _ => Hs.mul_mem ?_ (hq j)
    exact ClosedBallIdeal.adicCompletion_mono w hle1 (hcm j)
  · rw [hck, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hφq j]
    ring

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
