import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.HahnEmbedding
import Desingularization.SemistableReduction.EquivariantFamilies.LargeCompleteField
import Desingularization.HahnEmbedding.HahnSeriesAlgClosed
import Desingularization.SemistableReduction.EquivariantFamilies.HahnEmbedding
import Desingularization.SemistableReduction.LevelModels.HahnEmbedding.TranscendentalUniformizer
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.RationalRankResidueTrdeg
import Desingularization.SemistableReduction.LevelModels.HahnEmbedding.CharacterTwist
open scoped NNReal
open Polynomial IntermediateField
universe u
namespace Desingularization.SemistableReduction.LevelSubrings.HahnEmbedding
open Desingularization.SemistableReduction.EquivariantActions Desingularization.AbsorbingWords

section
variable {kk κ : Type u} [Field kk] [Field κ] [Algebra kk κ]

theorem norm_algebraMap_eq_one (c : kk) (hc : c ≠ 0) : ‖algebraMap kk (Desingularization.AbsorbingWords.RealHahnSeries κ) c‖ = 1 := by
  rw [Desingularization.AbsorbingWords.RealHahnSeries.algebraMap_eq_C]; exact Desingularization.AbsorbingWords.RealHahnSeries.norm_C_of_ne_zero ((_root_.map_ne_zero _).2 hc)

theorem norm_aeval_eq_pow_natTrailingDegree (y : Desingularization.AbsorbingWords.RealHahnSeries κ) (hy0 : y ≠ 0) (hy : ‖y‖ < 1) (p : kk[X]) (hp : p ≠ 0) :
    ‖aeval y p‖ = ‖y‖ ^ p.natTrailingDegree := by
  classical
  have hpos : 0 < ‖y‖ := norm_pos_iff.2 hy0
  rw [aeval_eq_sum_range]
  have hm : p.natTrailingDegree ∈ Finset.range (p.natDegree + 1) :=
    Finset.mem_range.2 (Nat.lt_succ_of_le (natTrailingDegree_le_natDegree p))
  rw [← Finset.add_sum_erase _ _ hm]
  have hterm : ‖p.coeff p.natTrailingDegree • y ^ p.natTrailingDegree‖ = ‖y‖ ^ p.natTrailingDegree := by
    rw [Algebra.smul_def, norm_mul, norm_algebraMap_eq_one (p.coeff p.natTrailingDegree)
      (show p.trailingCoeff ≠ 0 from trailingCoeff_nonzero_iff_nonzero.2 hp), one_mul, norm_pow]
  have hrest : ‖∑ i ∈ (Finset.range (p.natDegree + 1)).erase p.natTrailingDegree, p.coeff i • y ^ i‖ <
      ‖y‖ ^ p.natTrailingDegree := by
    rcases ((Finset.range (p.natDegree + 1)).erase p.natTrailingDegree).eq_empty_or_nonempty with he | hne
    · rw [he, Finset.sum_empty, norm_zero]; exact pow_pos hpos _
    obtain ⟨i, hi, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hne (fun i => p.coeff i • y ^ i)
    refine lt_of_le_of_lt hle ?_
    rw [Algebra.smul_def, norm_mul, norm_pow]
    have him : i ≠ p.natTrailingDegree := Finset.ne_of_mem_erase hi
    by_cases hci : p.coeff i = 0
    · rw [hci, map_zero, norm_zero, zero_mul]; exact pow_pos hpos _
    · rw [norm_algebraMap_eq_one _ hci, one_mul]
      have hmi : p.natTrailingDegree < i := lt_of_le_of_ne (natTrailingDegree_le_of_ne_zero hci) (Ne.symm him)
      exact pow_lt_pow_right_of_lt_one₀ hpos hy hmi
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hterm]; exact (ne_of_lt hrest).symm), hterm]
  exact max_eq_left hrest.le

theorem transcendental_of_norm_lt_one (y : Desingularization.AbsorbingWords.RealHahnSeries κ) (hy0 : y ≠ 0) (hy : ‖y‖ < 1) : Transcendental kk y := by
  rintro ⟨p, hp, h0⟩
  have := norm_aeval_eq_pow_natTrailingDegree (kk := kk) y hy0 hy p hp
  rw [h0, norm_zero] at this
  exact (pow_pos (norm_pos_iff.2 hy0) _).ne this

theorem norm_ratFunc_aeval_eq_of_norm_eq (y t : Desingularization.AbsorbingWords.RealHahnSeries κ) (hy0 : y ≠ 0) (hy : ‖y‖ < 1) (ht0 : t ≠ 0) (hyt : ‖y‖ = ‖t‖)
    (r : RatFunc kk) : ‖aeval y r.num / aeval y r.denom‖ = ‖aeval t r.num / aeval t r.denom‖ := by
  have ht : ‖t‖ < 1 := hyt ▸ hy
  by_cases hr : r.num = 0
  · simp [hr]
  rw [norm_div, norm_div, norm_aeval_eq_pow_natTrailingDegree y hy0 hy _ hr, norm_aeval_eq_pow_natTrailingDegree y hy0 hy _ r.denom_ne_zero,
    norm_aeval_eq_pow_natTrailingDegree t ht0 ht _ hr, norm_aeval_eq_pow_natTrailingDegree t ht0 ht _ r.denom_ne_zero, hyt]

end

theorem mem_of_isAlgebraic_of_isAlgClosed {E : Type u} [Field E] (H : Subfield E) [IsAlgClosed H] {z : E}
    (hz : IsAlgebraic H z) : z ∈ H := by
  have hint := hz.isIntegral
  have h1 := IsAlgClosed.degree_eq_one_of_irreducible H (minpoly.irreducible hint)
  have h2 : (minpoly H z).natDegree = 1 := natDegree_eq_of_degree_eq_some h1
  obtain ⟨c, hc⟩ := minpoly.natDegree_eq_one_iff.1 h2
  rw [← hc]; exact c.2

theorem eqOn_adjoin_singleton_of_eq_algebraMap_of_eq {kk E L : Type u} [Field kk] [Field E] [Field L] [Algebra kk E] (f₁ f₂ : E →+* L) (π : E)
    (hc : ∀ c : kk, f₁ (algebraMap kk E c) = f₂ (algebraMap kk E c)) (hπ : f₁ π = f₂ π) :
    ∀ z ∈ IntermediateField.adjoin kk {π}, f₁ z = f₂ z := by
  let K' : IntermediateField kk E := (RingHom.eqLocusField f₁ f₂).toIntermediateField hc
  have hle : IntermediateField.adjoin kk {π} ≤ K' := by
    rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]; exact hπ
  exact fun z hz => hle hz

noncomputable def hahnFieldCharacterTwist {κ : Type u} [Field κ] (χ : Multiplicative ℝ →* κˣ) : Desingularization.AbsorbingWords.RealHahnSeries κ →+* Desingularization.AbsorbingWords.RealHahnSeries κ := characterTwist χ

theorem exists_rat_of_coeff_ne_zero_of_root_realHahnSeries {κ : Type u} [Field κ] [IsAlgClosed κ] (x : Desingularization.AbsorbingWords.RealHahnSeries κ) (h : (Desingularization.AbsorbingWords.RealHahnSeries κ)[X]) (h0 : h ≠ 0)
    (hfix : ∀ χ : Multiplicative ℝ →* κˣ, χ (Multiplicative.ofAdd 1) = 1 → h.map (hahnFieldCharacterTwist χ) = h) (hx : h.eval x = 0)
    (γ₀ : ℝ) (hγ : x.coeff γ₀ ≠ 0) : ∃ q : ℚ, γ₀ = (q : ℝ) :=
  exists_rat_of_coeff_ne_zero_of_root (κ := κ) x h h0 hfix hx γ₀ hγ

theorem hahnFieldCharacterTwist_eq_self {κ : Type u} [Field κ] (χ : Multiplicative ℝ →* κˣ) (x : Desingularization.AbsorbingWords.RealHahnSeries κ)
    (h : ∀ γ, x.coeff γ ≠ 0 → χ (Multiplicative.ofAdd γ) = 1) : hahnFieldCharacterTwist χ x = x :=
  characterTwist_eq_self χ x h

section
variable {kk : Type u} [Field kk] [IsAlgClosed kk] (p : ℕ) [Fact p.Prime] [CharP kk p] (g : ValuedGround kk)

include p in
theorem exists_isHahnEmbedding :
    ∃ (κ : Type u) (_ : Field κ) (_ : Algebra kk κ) (_ : IsAlgClosed κ) (_ : Algebra g.Eb (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ)),
      ¬ (AlgebraicIndependent.matroid kk κ).IsRkFinite Set.univ ∧ IsHahnEmbedding g κ := by
  obtain ⟨κ, _, _, _, hinf, hemb⟩ := existsHahnEmbedding.{u} kk
  obtain ⟨P, hP⟩ := hemb g.Eb (by rw [trdeg_carrier_eq_one kk g]; exact Cardinal.one_lt_aleph0) g.vE g.triv
  have hPn : ∀ c, ‖P c‖ = ((g.vE c : ℝ≥0) : ℝ) := fun c => by
    rw [← coe_nnnorm]; exact congrArg NNReal.toReal (hP c)
  have hB := (largeAndComplete kk κ p hinf).1
  let f : kk →+* κ := algebraMap kk κ
  let t : Desingularization.AbsorbingWords.RealHahnSeries κ := Desingularization.AbsorbingWords.RealHahnSeries.map f (Desingularization.AbsorbingWords.RealHahnSeries.single 1 (1 : kk))
  have ht : ‖t‖ = Real.exp (-1) := by rw [Desingularization.AbsorbingWords.RealHahnSeries.norm_map, Desingularization.AbsorbingWords.RealHahnSeries.norm_single_of_ne_zero _ one_ne_zero]
  have hy : ‖P g.π‖ = Real.exp (-1) := by rw [hPn, g.nrm]
  have hexp : Real.exp (-1) < 1 := by
    have := Real.exp_lt_exp.2 (show (-1 : ℝ) < 0 by norm_num); rwa [Real.exp_zero] at this
  have hy0 : P g.π ≠ 0 := fun h => by rw [h, norm_zero] at hy; exact (Real.exp_pos _).ne hy
  have ht0 : t ≠ 0 := fun h => by rw [h, norm_zero] at ht; exact (Real.exp_pos _).ne ht
  have hyT := transcendental_of_norm_lt_one (kk := kk) (P g.π) hy0 (hy ▸ hexp)
  have htT := transcendental_of_norm_lt_one (kk := kk) t ht0 (ht ▸ hexp)
  let ey := RatFunc.algEquivOfTranscendental (P g.π) hyT
  let et := RatFunc.algEquivOfTranscendental t htT
  let σ : kk⟮P g.π⟯ →ₐ[kk] Desingularization.AbsorbingWords.RealHahnSeries κ := (kk⟮t⟯).val.comp (et.toAlgHom.comp ey.symm.toAlgHom)
  have hσ : ∀ z : kk⟮P g.π⟯, ‖σ z‖ = ‖(z : Desingularization.AbsorbingWords.RealHahnSeries κ)‖ := by
    intro z
    have hz : z = ey (ey.symm z) := (ey.apply_symm_apply z).symm
    show ‖((et (ey.symm z) : kk⟮t⟯) : Desingularization.AbsorbingWords.RealHahnSeries κ)‖ = _
    conv_rhs => rw [hz]
    rw [RatFunc.algEquivOfTranscendental_apply, RatFunc.algEquivOfTranscendental_apply]
    exact (norm_ratFunc_aeval_eq_of_norm_eq (P g.π) t hy0 (hy ▸ hexp) ht0 (hy.trans ht.symm) _).symm
  have hσy : σ (AdjoinSimple.gen kk (P g.π)) = t := by
    show ((et (ey.symm (AdjoinSimple.gen kk (P g.π))) : kk⟮t⟯) : Desingularization.AbsorbingWords.RealHahnSeries κ) = t
    rw [RatFunc.algEquivOfTranscendental_symm_gen, RatFunc.algEquivOfTranscendental_X]
  have htr : Algebra.trdeg kk kk⟮P g.π⟯ < Cardinal.aleph0 := by
    have := Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.RankTranscendenceBounds.trdeg_adjoin_le_card (k := kk) ({P g.π} : Finset (Desingularization.AbsorbingWords.RealHahnSeries κ))
    rw [Finset.coe_singleton, Finset.card_singleton] at this
    exact lt_of_le_of_lt this (by exact_mod_cast Cardinal.natCast_lt_aleph0 (n := 1))
  obtain ⟨j, hjn, hjσ⟩ := hB.ext kk⟮P g.π⟯ htr σ hσ
  let P' : g.Eb →ₐ[kk] Desingularization.AbsorbingWords.RealHahnSeries κ := j.toAlgHom.comp P
  have hP'π : P' g.π = t := by
    show j (P g.π) = t
    have := hjσ (AdjoinSimple.gen kk (P g.π))
    rw [hσy] at this
    exact this
  let H₀ : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ) := (Desingularization.AbsorbingWords.RealHahnSeries.map f).fieldRange
  have : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries kk) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed kk
  have : IsAlgClosed H₀ := IsAlgClosed.of_ringEquiv _ _ (Desingularization.AbsorbingWords.RealHahnSeries.map f).rangeRestrictFieldEquiv
  have hconst : ∀ c : kk, P' (algebraMap kk g.Eb c) ∈ H₀ := fun c => by
    rw [P'.commutes, Desingularization.AbsorbingWords.RealHahnSeries.algebraMap_eq_C, ← Desingularization.AbsorbingWords.RealHahnSeries.map_C]; exact RingHom.mem_fieldRange.2 ⟨_, rfl⟩
  have htrans : ∀ (F : IntermediateField kk g.Eb), (∀ z ∈ F, P' z ∈ H₀) → ∀ x : g.Eb, IsAlgebraic F x →
      P' x ∈ H₀ := by
    intro F hF x hx
    obtain ⟨q, hq0, hqx⟩ := hx
    let φ : F →+* H₀ := ((P' : g.Eb →+* Desingularization.AbsorbingWords.RealHahnSeries κ).comp (F.val : F →+* g.Eb)).codRestrict H₀ (fun z => hF z z.2)
    apply mem_of_isAlgebraic_of_isAlgClosed H₀
    refine ⟨q.map φ, (Polynomial.map_ne_zero_iff φ.injective).2 hq0, ?_⟩
    rw [aeval_def, eval₂_map]
    have e : (algebraMap H₀ (Desingularization.AbsorbingWords.RealHahnSeries κ)).comp φ = (P' : g.Eb →+* Desingularization.AbsorbingWords.RealHahnSeries κ).comp (algebraMap F g.Eb) := by ext z; rfl
    rw [e]
    show Polynomial.eval₂ ((P' : g.Eb →+* Desingularization.AbsorbingWords.RealHahnSeries κ).comp (algebraMap F g.Eb)) ((P' : g.Eb →+* Desingularization.AbsorbingWords.RealHahnSeries κ) x) q = 0
    rw [← hom_eval₂, ← aeval_def, hqx, map_zero]
  have hF₁ : ∀ z ∈ IntermediateField.adjoin kk {g.π}, P' z ∈ H₀ := by
    let K' : IntermediateField kk g.Eb := (H₀.comap (P' : g.Eb →+* Desingularization.AbsorbingWords.RealHahnSeries κ)).toIntermediateField hconst
    have hle : IntermediateField.adjoin kk {g.π} ≤ K' := by
      rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      show P' g.π ∈ H₀
      rw [hP'π]; exact RingHom.mem_fieldRange.2 ⟨_, rfl⟩
    exact fun z hz => hle hz
  have hE₀ : ∀ z ∈ g.E₀, P' z ∈ H₀ := fun z hz => htrans _ hF₁ z (g.tr1 z hz)
  have hall : ∀ z : g.Eb, P' z ∈ H₀ := fun z => htrans g.E₀ hE₀ z (g.algc z)
  have hsupp : ∀ (c : g.Eb) (γ : ℝ), (P' c).coeff γ ≠ 0 → ∃ q : ℚ, γ = (q : ℝ) := by
    intro c γ hγ
    obtain ⟨q, hq0, hqc⟩ := (isAlgebraic_over_adjoin_uniformizer g).isAlgebraic c
    let φ : IntermediateField.adjoin kk ({g.π} : Set g.Eb) →+* Desingularization.AbsorbingWords.RealHahnSeries κ :=
      (P' : g.Eb →+* Desingularization.AbsorbingWords.RealHahnSeries κ).comp (algebraMap (IntermediateField.adjoin kk ({g.π} : Set g.Eb)) g.Eb)
    refine exists_rat_of_coeff_ne_zero_of_root_realHahnSeries (P' c) (q.map φ) ((Polynomial.map_ne_zero_iff φ.injective).2 hq0) ?_ ?_ γ hγ
    · intro χ hχ
      rw [Polynomial.map_map]
      congr 1
      refine RingHom.ext fun z => ?_
      refine eqOn_adjoin_singleton_of_eq_algebraMap_of_eq (kk := kk) ((hahnFieldCharacterTwist χ).comp (P' : g.Eb →+* Desingularization.AbsorbingWords.RealHahnSeries κ)) (P' : g.Eb →+* Desingularization.AbsorbingWords.RealHahnSeries κ) g.π ?_ ?_ z z.2
      · intro a
        show hahnFieldCharacterTwist χ (P' (algebraMap kk g.Eb a)) = P' (algebraMap kk g.Eb a)
        rw [P'.commutes, Desingularization.AbsorbingWords.RealHahnSeries.algebraMap_eq_C]
        refine hahnFieldCharacterTwist_eq_self χ _ fun δ hδ => ?_
        by_cases h0 : δ = 0
        · rw [h0]; simp
        · exact absurd (Desingularization.AbsorbingWords.RealHahnSeries.coeff_C_of_ne_zero h0 _) hδ
      · show hahnFieldCharacterTwist χ (P' g.π) = P' g.π
        rw [hP'π]
        refine hahnFieldCharacterTwist_eq_self χ _ fun δ hδ => ?_
        by_cases h1 : δ = 1
        · rw [h1]; exact hχ
        · refine absurd ?_ hδ
          show f ((Desingularization.AbsorbingWords.RealHahnSeries.single 1 (1 : kk)).coeff δ) = 0
          rw [Desingularization.AbsorbingWords.RealHahnSeries.coeff_single_of_ne h1, map_zero]
    · rw [eval_map]
      show Polynomial.eval₂ ((P' : g.Eb →+* Desingularization.AbsorbingWords.RealHahnSeries κ).comp (algebraMap _ g.Eb)) ((P' : g.Eb →+* Desingularization.AbsorbingWords.RealHahnSeries κ) c) q = 0
      rw [← hom_eval₂, ← aeval_def, hqc, map_zero]
  letI inst : Algebra g.Eb (Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.RealHahnSeriesField κ) := (P' : g.Eb →+* Desingularization.AbsorbingWords.RealHahnSeries κ).toAlgebra
  refine ⟨κ, inferInstance, inferInstance, inferInstance, inst, hinf,
    ⟨fun c => ?_, fun c => ?_, fun c γ => ?_, fun c γ hγ => hsupp c γ hγ⟩⟩
  · show ‖j (P c)‖ = _
    rw [hjn, hPn]
  · show P' (algebraMap kk g.Eb c) = _
    rw [P'.commutes, Desingularization.AbsorbingWords.RealHahnSeries.algebraMap_eq_C]; rfl
  · obtain ⟨z, hz⟩ := RingHom.mem_fieldRange.1 (hall c)
    refine ⟨z.coeff γ, ?_⟩
    show (P' c).coeff γ = _
    rw [← hz, Desingularization.AbsorbingWords.RealHahnSeries.coeff_map]

end

end Desingularization.SemistableReduction.LevelSubrings.HahnEmbedding
