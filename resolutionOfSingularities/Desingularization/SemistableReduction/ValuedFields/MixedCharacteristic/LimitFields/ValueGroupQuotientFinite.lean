import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.LimitFields.LimitFieldClosed
open IntermediateField
open scoped NNReal
open Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.Tilting Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.GoodBasis Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ValuationTower

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.DenseSubfieldLimit

theorem denseRange_valuation {p : ℕ} [Fact p.Prime] {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} [MixedCharValuedField p w]
    (hG : type_of% ((fun {A B : Prop} (_ : A → B) (x : A) => x)
      (TiltOfAlgebraicClosure.tilt_isAlgClosedNontrivialCountableValued (p := p) (k := k) (w := w)) _))
    (M : IntermediateField (TiltOfAlgebraicClosure.completedAlgebraicClosureTilt p w k) (tiltMaximalIdeal p w)) (a b : ℝ≥0)
    (ha : 0 < a) (hab : a < b) : ∃ c ∈ M, c ≠ 0 ∧ a < tiltFieldValuation p w c ∧ tiltFieldValuation p w c < b := by
  have hG' := TiltOfAlgebraicClosure.tilt_isAlgClosedNontrivialCountableValued (p := p) (k := k) (w := w) hG
  obtain ⟨γ, h0, h1, h2⟩ := Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.CountableValuedDensity.dense_of_isAlgClosedNontrivialCountableValued hG' ha hab
  exact ⟨algebraMap _ _ γ, M.algebraMap_mem γ, (map_ne_zero _).2 h0, h1, h2⟩

theorem valueGroup_quotient_finite : RationalRankFinite.{u} := by
  intro p _ k Ω _ _ _ _ _ w _ L n τb E H
  have : IsAlgClosed k := H.ground.1
  obtain ⟨d₀, B⟩ := H.basis
  have hK0L : baseField k τb ≤ L := adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact B.mem i)
  obtain ⟨m, hm⟩ := exists_bound_of_algDependent (K₀ := baseField k τb) H.vff.1 B.alg
  refine ⟨m, fun x hx => ?_⟩
  have happ : ∀ z : Fin (m + 1) → tiltMaximalIdeal p w, (∀ i, z i ∈ (lattice L τb).toSubfield) → (∀ i, tiltFieldValuation p w (z i) ≤ 1) →
      ∃ (u : Fin (m + 1) → (lattice (baseField k τb) τb).toSubfield) (i₀ : Fin (m + 1)), u i₀ = 1 ∧
        tiltFieldValuation p w (∑ j, u j • z j) ≤ tiltToQuotient p w := by
    intro z hzL hz1
    choose z₀ hz₀ hzz using fun i => isIntegral_limitField H.iL (hzL i) (hz1 i)
    choose a ha haz using fun i => hz₀ i 0
    obtain ⟨g, ⟨i₁, hi₁⟩, hg⟩ := hm a ha
    obtain ⟨i₀, -, hmax⟩ :=
      Finset.exists_max_image Finset.univ (fun i => w (g i : Ω)) ⟨i₁, Finset.mem_univ _⟩
    have hg0 : (g i₀ : Ω) ≠ 0 := by
      intro h0
      have h1 := hmax i₁ (Finset.mem_univ _)
      simp only [h0, map_zero, nonpos_iff_eq_zero, map_eq_zero] at h1
      exact hi₁ (Subtype.ext h1)
    have hcm : ∀ i, (g i : Ω) / (g i₀ : Ω) ∈ level (baseField k τb) τb 0 := fun i => div_mem (g i).2 (g i₀).2
    have hc1 : ∀ i, w ((g i : Ω) / (g i₀ : Ω)) ≤ 1 := fun i => by
      rw [map_div₀]; exact div_le_one_of_le₀ (hmax i (Finset.mem_univ _)) zero_le
    choose u hu huc using fun i => H.iK.onto 0 _ (hcm i) (hc1 i)
    have hu' : ∀ i, (if i = i₀ then 1 else u i) ∈ valuationBound (baseField k τb) τb := fun i => by
      split_ifs
      · exact one_mem _
      · exact hu i
    have huc' : ∀ i, w ((pthRoot 0 (if i = i₀ then 1 else u i) : Ω) - (g i : Ω) / (g i₀ : Ω)) ≤ tiltToQuotient p w :=
      fun i => by
        split_ifs with h
        · rw [h, div_self hg0, root_one]; simp
        · exact huc i
    refine ⟨fun i => ⟨inclusionMap p w (if i = i₀ then 1 else u i), inclusion_mem_lattice (hu' i)⟩, i₀, Subtype.ext (by simp), ?_⟩
    have h1 : ∑ j, (⟨inclusionMap p w (if j = i₀ then 1 else u j), inclusion_mem_lattice (hu' j)⟩ :
          (lattice (baseField k τb) τb).toSubfield) • z j =
        inclusionMap p w (∑ j, (if j = i₀ then 1 else u j) * z₀ j) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Subfield.smul_def, smul_eq_mul, map_mul, ← hzz j]
    rw [h1, fracValuation_algebraMap]
    have h2 := valuation_sum_le_half Finset.univ (fun j => (if j = i₀ then 1 else u j) * z₀ j)
      (fun j => (g j : Ω) / (g i₀ : Ω) * a j) (fun j _ => half_mul (huc' j) (haz j))
    have h3 : ∑ j, (g j : Ω) / (g i₀ : Ω) * a j = 0 := by
      have : ∑ j, (g j : Ω) / (g i₀ : Ω) * a j = (∑ j, (g j : Ω) * a j) / (g i₀ : Ω) := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [this, hg, zero_div]
    rw [h3, sub_zero, norm_root_le_iff_pow, pow_zero, pow_one] at h2
    exact h2
  have hnl := algDependent_of_approx (v := tiltFieldValuation p w) (K := (lattice (baseField k τb) τb).toSubfield) isComplete_fracValuation
    (fun z hz => limitField_isClosed H.iK hz)
    (fun a b ha hab => by
      obtain ⟨c, hc, -, h1, h2⟩ := denseRange_valuation H.ground (lattice (baseField k τb) τb) a b ha hab
      exact ⟨c, hc, h1, h2⟩)
    (Lb := (lattice L τb).toSubfield) (limitField_mono hK0L) (ρ := tiltToQuotient p w) sqrtNormP_lt_one happ x hx
  obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.1 hnl
  refine ⟨fun i => (g i : tiltMaximalIdeal p w), fun i => (g i).2, fun h => hi (Subtype.ext (congrFun h i)), ?_⟩
  rw [← hg]
  exact Finset.sum_congr rfl fun j _ => by rw [Subfield.smul_def, smul_eq_mul]

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.DenseSubfieldLimit
