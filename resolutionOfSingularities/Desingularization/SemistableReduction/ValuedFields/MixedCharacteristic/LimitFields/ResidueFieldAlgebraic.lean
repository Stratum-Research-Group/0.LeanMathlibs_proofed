import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.LimitFields.ResidueRelation
open IntermediateField
open scoped NNReal
open Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.Tilting Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.GoodBasis Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ValuationTower

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.DenseSubfieldLimit

variable {p : ℕ} [Fact p.Prime] {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} [MixedCharValuedField p w]
variable {n : ℕ} {τb : Fin n → tiltIntegers p w} {L : IntermediateField k Ω}

theorem coe_aeval {C F : Type*} [Field C] [Field F] [Algebra C F] (M : IntermediateField C F) {m : ℕ} (W : Fin m → M)
    (P : MvPolynomial (Fin m) C) :
    ((MvPolynomial.aeval W P : M) : F) = MvPolynomial.aeval (fun i => (W i : F)) P :=
  (MvPolynomial.aeval_algebraMap_apply (B := F) W P).symm

theorem residueField_extension_to_field [IsAlgClosed k] (h : ValuationRingData L τb) {M : IntermediateField (TiltOfAlgebraicClosure.completedAlgebraicClosureTilt p w k) (tiltMaximalIdeal p w)}
    (hM : M ≤ lattice L τb) {m : ℕ} {W : Fin m → M} (hW : IsResidueAlgIndependent (TiltOfAlgebraicClosure.completedAlgebraicClosureTilt p w k) (restrict (tiltFieldValuation p w) M) W) :
    ∃ W' : Fin m → L, IsResidueAlgIndependent k (restrict w L) W' := by
  have hu : ∀ i, tiltFieldValuation p w (W i : tiltMaximalIdeal p w) = 1 := fun i => isResidueAlgIndependent_of_isUnit hW i
  choose W₀ hW₀ hWW using fun i => isIntegral_limitField h (hM (W i).2) (hu i).le
  choose a ha hra using fun i => h.res.1 (W₀ i) (hW₀ i)
  refine ⟨fun i => ⟨a i, ha i⟩, fun P' hP1 hP2 => ?_⟩
  obtain ⟨d₁, hd₁⟩ := hP2
  have hc : ∀ d, ∃ c₀ : tiltIntegers p w, inclusionMap p w c₀ ∈ TiltOfAlgebraicClosure.completedAlgebraicClosureTilt p w k ∧ untilt p w c₀ = algebraMap k Ω (P'.coeff d) := by
    intro d
    obtain ⟨z, hz, hzs⟩ := TiltOfAlgebraicClosure.exists_sharp_eq_of_mem_tilt (p := p) (w := w) (P'.coeff d)
    have hz1 : tiltFieldValuation p w z ≤ 1 := by rw [← norm_fracSharp, hzs]; exact hP1 d
    obtain ⟨z₀, rfl⟩ := integers_fracValuation.exists_of_le_one hz1
    exact ⟨z₀, hz, by rw [← hzs, untiltField_algebraMap]⟩
  choose c₀ hcb hcs using hc
  have hval : ∀ d, tiltFieldValuation p w (inclusionMap p w (c₀ d)) = w (algebraMap k Ω (P'.coeff d)) := fun d => by
    rw [fracValuation_algebraMap, ← valuation_untilt, hcs]
  have h1 := hW (∑ d ∈ P'.support, MvPolynomial.monomial d (⟨inclusionMap p w (c₀ d), hcb d⟩ : TiltOfAlgebraicClosure.completedAlgebraicClosureTilt p w k)) (by
    intro e
    rw [coeff_mk]
    split_ifs
    · exact (hval e).le.trans (hP1 e)
    · simp) ⟨d₁, by
      have hmem : d₁ ∈ P'.support := MvPolynomial.mem_support_iff.2 fun h0 => by
        rw [h0, map_zero] at hd₁; exact zero_ne_one hd₁
      rw [coeff_mk, if_pos hmem]
      exact (hval d₁).trans hd₁⟩
  have h2 : tiltFieldValuation p w (inclusionMap p w (∑ d ∈ P'.support, c₀ d * ∏ i, W₀ i ^ d i)) = 1 := by
    rw [← h1]
    show _ = tiltFieldValuation p w ((MvPolynomial.aeval W _ : M) : tiltMaximalIdeal p w)
    rw [coe_aeval, aeval_mk, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [map_mul, map_prod]
    congr 1
    exact Finset.prod_congr rfl fun i _ => by rw [map_pow, ← hWW i]
  rw [fracValuation_algebraMap] at h2
  have h3 := (relation.aeval P'.support (c₀ := c₀) (c' := fun d => algebraMap k Ω (P'.coeff d)) (W₀ := W₀) (a := a)
    (fun d _ => by unfold relation; rw [hcs, sub_self, map_zero]; exact one_pos) hra).isUnit_iff.1 h2
  show w ((MvPolynomial.aeval _ P' : L) : Ω) = 1
  rw [coe_aeval, aeval_eq_sum_support]
  exact h3

theorem residueField_field_to_extension (h : ValuationRingData L τb) {M : IntermediateField (TiltOfAlgebraicClosure.completedAlgebraicClosureTilt p w k) (tiltMaximalIdeal p w)}
    (hd : IsDenseIn M (lattice L τb)) {m : ℕ} {W' : Fin m → L} (hW : IsResidueAlgIndependent k (restrict w L) W') :
    ∃ W : Fin m → M, IsResidueAlgIndependent (TiltOfAlgebraicClosure.completedAlgebraicClosureTilt p w k) (restrict (tiltFieldValuation p w) M) W := by
  have hu : ∀ i, w (W' i : Ω) = 1 := fun i => isResidueAlgIndependent_of_isUnit hW i
  choose z hz hrz using fun i => h.res.2 (W' i) (W' i).2 (hu i).le
  choose y hy hyz using fun i => hd _ (inclusion_mem_lattice (hz i)) 1 one_pos
  have hy1 : ∀ i, tiltFieldValuation p w (y i) ≤ 1 := fun i => by
    have : y i = inclusionMap p w (z i) - (inclusionMap p w (z i) - y i) := by ring
    rw [this]
    exact ((tiltFieldValuation p w).map_sub _ _).trans (max_le (by rw [fracValuation_algebraMap]; exact tiltValuation_le_one _) (hyz i).le)
  choose y₀ hy₀ using fun i => integers_fracValuation.exists_of_le_one (hy1 i)
  have hry : ∀ i, relation (y₀ i) (W' i : Ω) := fun i => relation.of_dist_lt (hrz i) (by
    rw [← fracValuation_algebraMap, map_sub, hy₀, Valuation.map_sub_swap]; exact hyz i)
  refine ⟨fun i => ⟨y i, hy i⟩, fun P hP1 hP2 => ?_⟩
  obtain ⟨d₁, hd₁⟩ := hP2
  have hc : ∀ d, ∃ (c₀ : tiltIntegers p w) (c' : k), inclusionMap p w c₀ = ((P.coeff d : TiltOfAlgebraicClosure.completedAlgebraicClosureTilt p w k) : tiltMaximalIdeal p w) ∧ relation c₀ (algebraMap k Ω c') := by
    intro d
    obtain ⟨c₀, hc₀⟩ := integers_fracValuation.exists_of_le_one (hP1 d)
    obtain ⟨c, hcm, hcl⟩ := TiltOfAlgebraicClosure.MemTiltSubring.sharp (P.coeff d).2 1 one_pos
    obtain ⟨c', rfl⟩ := IntermediateField.mem_bot.1 hcm
    refine ⟨c₀, c', hc₀, ?_⟩
    unfold relation
    rw [← untiltField_algebraMap]
    have e : algebraMap (tiltIntegers p w) (tiltMaximalIdeal p w) c₀ = ((P.coeff d : TiltOfAlgebraicClosure.completedAlgebraicClosureTilt p w k) : tiltMaximalIdeal p w) := hc₀
    rw [e]
    exact hcl
  choose c₀ c' hcc hrc using hc
  have h1 := hW (∑ d ∈ P.support, MvPolynomial.monomial d (c' d)) (by
    intro e
    rw [coeff_mk]
    split_ifs
    · exact (hrc e).le_one
    · simp) ⟨d₁, by
      have hmem : d₁ ∈ P.support := MvPolynomial.mem_support_iff.2 fun h0 => by
        rw [h0, map_zero] at hd₁; exact zero_ne_one hd₁
      rw [coeff_mk, if_pos hmem]
      refine (hrc d₁).isUnit_iff.1 ?_
      rw [← fracValuation_algebraMap]
      have e : algebraMap (tiltIntegers p w) (tiltMaximalIdeal p w) (c₀ d₁) = ((P.coeff d₁ : TiltOfAlgebraicClosure.completedAlgebraicClosureTilt p w k) : tiltMaximalIdeal p w) := hcc d₁
      rw [e]
      exact hd₁⟩
  have h2 : w (∑ d ∈ P.support, algebraMap k Ω (c' d) * ∏ i, (W' i : Ω) ^ d i) = 1 := by
    rw [← h1]
    show _ = w ((MvPolynomial.aeval W' _ : L) : Ω)
    rw [coe_aeval, aeval_mk]
  have h3 := (relation.aeval P.support (c₀ := c₀) (c' := fun d => algebraMap k Ω (c' d)) (W₀ := y₀)
    (a := fun i => (W' i : Ω)) (fun d _ => hrc d) hry).isUnit_iff.2 h2
  show tiltFieldValuation p w ((MvPolynomial.aeval _ P : M) : tiltMaximalIdeal p w) = 1
  rw [coe_aeval, aeval_eq_sum_support, ← h3, ← fracValuation_algebraMap, map_sum (algebraMap (tiltIntegers p w) (tiltMaximalIdeal p w))]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [map_mul, map_prod]
  congr 1
  · exact (hcc d).symm
  · exact Finset.prod_congr rfl fun i _ => by rw [map_pow, hy₀ i]

theorem residueField_isAlgebraic : RationalRankAddResidueTranscendenceDegreeEq.{u} := by
  intro p _ k Ω _ _ _ _ _ w _ L n τb E H M hM hd
  have : IsAlgClosed k := H.ground.1
  refine ⟨rationalRank_eq H.iL hM hd, ?_⟩
  unfold residueTranscendenceDegree
  congr 1
  ext m
  exact ⟨fun ⟨W, hW⟩ => residueField_extension_to_field H.iL hM hW, fun ⟨W, hW⟩ => residueField_field_to_extension H.iL hd hW⟩

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.DenseSubfieldLimit
