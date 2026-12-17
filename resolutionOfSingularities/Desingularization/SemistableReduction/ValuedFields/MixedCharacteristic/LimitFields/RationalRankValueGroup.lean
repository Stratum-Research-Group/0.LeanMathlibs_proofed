import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.LimitFields.ValueGroupQuotientFinite
open IntermediateField
open scoped NNReal
open Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.Tilting Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.GoodBasis Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ValuationTower

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.DenseSubfieldLimit

theorem isValueIndependent_map {C K C' K' : Type u} [Field C] [Field K] [Field C'] [Field K'] {vC : Valuation C ℝ≥0}
    {v : Valuation K ℝ≥0} {vC' : Valuation C' ℝ≥0} {v' : Valuation K' ℝ≥0}
    (hK : ∀ x : K, x ≠ 0 → ∃ x' : K', x' ≠ 0 ∧ v' x' = v x)
    (hC : ∀ γ' : C', γ' ≠ 0 → ∃ γ : C, γ ≠ 0 ∧ vC γ = vC' γ') {m : ℕ} {x : Fin m → K}
    (h : Desingularization.SemistableReduction.PositiveCharUniformization.IsValueIndependent vC v x) : ∃ x' : Fin m → K', Desingularization.SemistableReduction.PositiveCharUniformization.IsValueIndependent vC' v' x' := by
  choose x' hx0 hx using fun i => hK (x i) (h.1 i)
  refine ⟨x', hx0, fun a γ' hγ' hprod => ?_⟩
  obtain ⟨γ, hγ, hγv⟩ := hC γ' hγ'
  refine h.2 a γ hγ ?_
  rw [hγv, ← hprod]
  exact Finset.prod_congr rfl fun i _ => by rw [hx]

variable {p : ℕ} [Fact p.Prime] {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} [MixedCharValuedField p w]
variable {n : ℕ} {τb : Fin n → tiltIntegers p w} {L : IntermediateField k Ω}

theorem valueGroup_limitField_le_field (h : ValuationRingData L τb) {x : tiltMaximalIdeal p w} (hx : x ∈ lattice L τb) (hx0 : x ≠ 0) :
    ∃ a ∈ L, a ≠ 0 ∧ w a = tiltFieldValuation p w x := by
  have key : ∀ x ∈ lattice L τb, x ≠ 0 → tiltFieldValuation p w x ≤ 1 → ∃ a ∈ L, a ≠ 0 ∧ w a = tiltFieldValuation p w x := by
    intro x hx hx0 h1
    obtain ⟨z, hz, rfl⟩ := isIntegral_limitField h hx h1
    obtain ⟨a, ha, -, hav⟩ := (h.values _).1 ⟨z, hz, rfl⟩
    refine ⟨a, ha, ?_, by rw [hav, fracValuation_algebraMap]⟩
    rintro rfl
    rw [map_zero] at hav
    exact hx0 (by rw [tiltValuation_eq_zero.1 hav.symm, map_zero])
  rcases le_total (tiltFieldValuation p w x) 1 with h1 | h1
  · exact key x hx hx0 h1
  · obtain ⟨a, ha, ha0, hav⟩ := key x⁻¹ (inv_mem hx) (inv_ne_zero hx0) (by
      rw [map_inv₀]; exact inv_le_one_of_one_le₀ h1)
    exact ⟨a⁻¹, inv_mem ha, inv_ne_zero ha0, by rw [map_inv₀, hav, map_inv₀, inv_inv]⟩

theorem valueGroup_field_le_extension (h : ValuationRingData L τb) {M : IntermediateField (TiltOfAlgebraicClosure.completedAlgebraicClosureTilt p w k) (tiltMaximalIdeal p w)} (hd : IsDenseIn M (lattice L τb))
    {a : Ω} (ha : a ∈ L) (ha0 : a ≠ 0) : ∃ x ∈ M, x ≠ 0 ∧ tiltFieldValuation p w x = w a := by
  have key : ∀ a ∈ L, a ≠ 0 → w a ≤ 1 → ∃ x ∈ M, x ≠ 0 ∧ tiltFieldValuation p w x = w a := by
    intro a ha ha0 h1
    obtain ⟨z, hz, hzv⟩ := (h.values _).2 ⟨a, ha, h1, rfl⟩
    have hpos : 0 < tiltFieldValuation p w (inclusionMap p w z) := by
      rw [fracValuation_algebraMap, hzv]; exact pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 ha0)
    obtain ⟨y, hy, hlt⟩ := hd _ (inclusion_mem_lattice hz) _ hpos
    have hyv : tiltFieldValuation p w y = tiltFieldValuation p w (inclusionMap p w z) :=
      Valuation.map_eq_of_sub_lt _ (by rw [Valuation.map_sub_swap]; exact hlt)
    refine ⟨y, hy, ?_, by rw [hyv, fracValuation_algebraMap, hzv]⟩
    rintro rfl
    rw [map_zero] at hyv
    exact hpos.ne hyv
  rcases le_total (w a) 1 with h1 | h1
  · exact key a ha ha0 h1
  · obtain ⟨x, hx, hx0, hxv⟩ := key a⁻¹ (inv_mem ha) (inv_ne_zero ha0) (by
      rw [map_inv₀]; exact inv_le_one_of_one_le₀ h1)
    exact ⟨x⁻¹, inv_mem hx, inv_ne_zero hx0, by rw [map_inv₀, hxv, map_inv₀, inv_inv]⟩

theorem valueGroup_completion_le_base [IsAlgClosed k] (γ : TiltOfAlgebraicClosure.completedAlgebraicClosureTilt p w k) (hγ : γ ≠ 0) :
    ∃ γ' : k, γ' ≠ 0 ∧ w (algebraMap k Ω γ') = tiltFieldValuation p w (γ : tiltMaximalIdeal p w) := by
  have h1 : PositiveCharacteristic.restrictChart (tiltFieldValuation p w) (TiltOfAlgebraicClosure.completedAlgebraicClosureTilt p w k) γ ∈ Set.range (w.comap (algebraMap k Ω)) := by
    rw [← TiltOfAlgebraicClosure.range_tilt (p := p)]; exact ⟨γ, rfl⟩
  obtain ⟨γ', hγ'⟩ := h1
  refine ⟨γ', ?_, hγ'⟩
  rintro rfl
  rw [map_zero] at hγ'
  exact hγ ((map_eq_zero _).1 hγ'.symm)

theorem valueGroup_base_le_completion [IsAlgClosed k] (γ' : k) (hγ' : γ' ≠ 0) :
    ∃ γ : TiltOfAlgebraicClosure.completedAlgebraicClosureTilt p w k, γ ≠ 0 ∧ tiltFieldValuation p w (γ : tiltMaximalIdeal p w) = w (algebraMap k Ω γ') := by
  have h1 : (w.comap (algebraMap k Ω)) γ' ∈ Set.range (PositiveCharacteristic.restrictChart (tiltFieldValuation p w) (TiltOfAlgebraicClosure.completedAlgebraicClosureTilt p w k)) := by
    rw [TiltOfAlgebraicClosure.range_tilt]; exact ⟨γ', rfl⟩
  obtain ⟨γ, hγ⟩ := h1
  refine ⟨γ, ?_, hγ⟩
  rintro rfl
  rw [map_zero] at hγ
  exact hγ' ((map_eq_zero _).1 hγ.symm)

theorem rationalRank_eq [IsAlgClosed k] (h : ValuationRingData L τb) {M : IntermediateField (TiltOfAlgebraicClosure.completedAlgebraicClosureTilt p w k) (tiltMaximalIdeal p w)}
    (hM : M ≤ lattice L τb) (hd : IsDenseIn M (lattice L τb)) :
    rationalRank (TiltOfAlgebraicClosure.completedAlgebraicClosureTilt p w k) (restrict (tiltFieldValuation p w) M) = rationalRank k (restrict w L) := by
  unfold rationalRank
  congr 1
  ext m
  constructor
  · rintro ⟨x, hx⟩
    exact isValueIndependent_map (fun x hx0 => by
      obtain ⟨a, ha, ha0, hav⟩ := valueGroup_limitField_le_field h (hM x.2) (by exact_mod_cast hx0)
      exact ⟨⟨a, ha⟩, fun h0 => ha0 (congrArg Subtype.val h0), hav⟩) (fun γ' hγ' => by
      obtain ⟨γ, hγ, hv⟩ := valueGroup_base_le_completion (p := p) (w := w) γ' hγ'
      exact ⟨γ, hγ, hv⟩) hx
  · rintro ⟨x, hx⟩
    exact isValueIndependent_map (fun x hx0 => by
      obtain ⟨y, hy, hy0, hyv⟩ := valueGroup_field_le_extension h hd x.2 (by exact_mod_cast hx0)
      exact ⟨⟨y, hy⟩, fun h0 => hy0 (congrArg Subtype.val h0), hyv⟩) (fun γ hγ => by
      obtain ⟨γ', hγ', hv⟩ := valueGroup_completion_le_base (p := p) (w := w) γ hγ
      exact ⟨γ', hγ', hv⟩) hx

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.DenseSubfieldLimit
