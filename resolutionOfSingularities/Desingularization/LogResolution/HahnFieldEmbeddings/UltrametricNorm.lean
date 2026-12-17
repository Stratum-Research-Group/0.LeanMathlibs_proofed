import Desingularization.LogResolution.HahnFieldEmbeddings.GaussTupleOfSmallTranscendenceDegree
import Desingularization.HahnEmbedding.HahnSeriesSphericallyComplete
open scoped NNReal

namespace Desingularization.LogResolution.AdditiveWords.IsometricHahnEmbedding
universe u

section
variable {E : Type*} [NormedField E] [IsUltrametricDist E]

theorem norm_add_eq_right_of_norm_lt {a b : E} (h : ‖a‖ < ‖b‖) : ‖a + b‖ = ‖b‖ := by
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := a) (y := b) h.ne
  rwa [max_eq_right h.le] at this

theorem norm_sub_le_max (a b : E) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  simpa [sub_eq_add_neg, norm_neg] using IsUltrametricDist.norm_add_le_max a (-b)

theorem norm_sub_eq_left_of_norm_lt {a b : E} (h : ‖a‖ < ‖b‖) : ‖b - a‖ = ‖b‖ := by
  rw [sub_eq_add_neg, add_comm]
  exact norm_add_eq_right_of_norm_lt (by rwa [norm_neg])

end

section
variable {k κ S : Type u} [Field k] [Field κ] [Algebra k κ] [NormedField S] [IsUltrametricDist S]
  [Algebra k S]

theorem exists_norm_sub_eq_of_trdeg_lt [IsAlgClosed κ] (hinf : ¬ (AlgebraicIndependent.matroid k κ).IsRkFinite Set.univ)
    (L : IntermediateField k S) (hL : Algebra.trdeg k L < Cardinal.aleph0)
    (σ : L →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (hσ : ∀ z : L, ‖σ z‖ = ‖(z : S)‖) (x : S) (hx : ∀ c : L, x ≠ c) :
    ∃ x' : Desingularization.AbsorbingWords.RealHahnSeries κ, ∀ c : L, ‖x' - σ c‖ = ‖x - c‖ := by
  by_cases hmin : ∃ c₀ : L, ∀ c : L, ‖x - c₀‖ ≤ ‖x - c‖
  · obtain ⟨c₀, hc₀⟩ := hmin
    set ρ := ‖x - (c₀ : S)‖ with hρdef
    have hρ : 0 < ρ := norm_pos_iff.2 (sub_ne_zero.2 (hx c₀))
    let L' : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ) := σ.fieldRange
    let f : L →ₐ[k] L' := σ.codRestrict L'.toSubalgebra (fun z => ⟨z, rfl⟩)
    have hf : Function.Surjective f := by
      rintro ⟨y, z, rfl⟩
      exact ⟨z, rfl⟩
    have hL' : Algebra.trdeg k L' < Cardinal.aleph0 :=
      (trdeg_le_of_surjective f hf).trans_lt hL
    obtain ⟨ρn, hρn⟩ : ∃ t : ℝ≥0, (t : ℝ) = ρ := ⟨⟨ρ, hρ.le⟩, rfl⟩
    have hρn0 : 0 < ρn := by
      rw [← NNReal.coe_pos, hρn]
      exact hρ
    obtain ⟨b, hb1, hb2⟩ := LargeResidueField.exists_isGaussTuple_of_trdeg_lt_infinite hinf L' hL' 1 (fun _ => ρn) (fun _ => hρn0)
    have hb : ‖b 0‖ = ρ := by
      have := congrArg (fun t : ℝ≥0 => (t : ℝ)) (hb1 0)
      simpa [PushedBall.normValuation, hρn] using this
    have key : ∀ d : L', ‖b 0 - d‖ = max ρ ‖(d : Desingularization.AbsorbingWords.RealHahnSeries κ)‖ := by
      intro d
      apply le_antisymm
      · rw [← hb]
        exact norm_sub_le_max _ _
      · let p : MvPolynomial (Fin 1) L' := MvPolynomial.X 0 - MvPolynomial.C d
        have he : MvPolynomial.eval₂ (L'.val : L' →+* Desingularization.AbsorbingWords.RealHahnSeries κ) b p = b 0 - d := by simp [p]
        have h0 := hb2 p 0
        have h1 := hb2 p (Finsupp.single 0 1)
        rw [he] at h0 h1
        have c0 : p.coeff 0 = -d := by simp [p]
        have c1 : p.coeff (Finsupp.single 0 1) = 1 := by
          rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_X, MvPolynomial.coeff_C,
            if_neg (Finsupp.single_ne_zero.2 one_ne_zero).symm, sub_zero, if_pos rfl]
        rw [c0] at h0
        rw [c1] at h1
        simp only [Finset.univ_unique, Finset.prod_singleton, Fin.default_eq_zero,
          Finsupp.single_eq_same, pow_one, map_one, one_mul] at h1
        simp only [Finsupp.coe_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one,
          map_neg, Valuation.map_neg] at h0
        have h1' : ρ ≤ ‖b 0 - d‖ := by
          have := NNReal.coe_le_coe.2 h1
          simpa [PushedBall.normValuation, hρn] using this
        have h0' : ‖(d : Desingularization.AbsorbingWords.RealHahnSeries κ)‖ ≤ ‖b 0 - d‖ := by
          have := NNReal.coe_le_coe.2 h0
          simpa [PushedBall.normValuation] using this
        exact max_le h1' h0'
    refine ⟨σ c₀ + b 0, fun c => ?_⟩
    have e1 : σ c₀ + b 0 - σ c = b 0 - (⟨σ (c - c₀), (c - c₀), rfl⟩ : L') := by
      simp only [map_sub]
      ring
    rw [e1, key]
    simp only
    rw [hσ]
    push_cast
    by_cases hcc : ρ < ‖(c : S) - c₀‖
    · rw [max_eq_right hcc.le]
      have : x - c = (x - c₀) - (c - c₀) := by ring
      symm
      rw [this, ← norm_neg, neg_sub, norm_sub_eq_left_of_norm_lt hcc]
    · push Not at hcc
      rw [max_eq_left hcc]
      apply le_antisymm
      · exact hc₀ c
      · have : x - c = (x - c₀) - (c - c₀) := by ring
        rw [this]
        exact (norm_sub_le_max _ _).trans (max_le le_rfl hcc)
  · push Not at hmin
    have hS := Desingularization.AbsorbingWords.hahnSeriesSphericallyComplete κ (Set.range fun c : L => (σ c, ‖x - c‖)) ⟨_, 0, rfl⟩ (by
      rintro _ ⟨c, rfl⟩ _ ⟨c', rfl⟩
      have hd : ‖σ c - σ c'‖ ≤ max ‖x - c‖ ‖x - c'‖ := by
        rw [← map_sub, hσ]
        push_cast
        have : (c : S) - c' = (x - c') - (x - c) := by ring
        rw [this, max_comm]
        exact norm_sub_le_max _ _
      rcases le_total ‖x - (c : S)‖ ‖x - (c' : S)‖ with h | h
      · refine ⟨σ c, Metric.mem_closedBall_self (norm_nonneg _), ?_⟩
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact hd.trans (max_le h le_rfl)
      · refine ⟨σ c', ?_, Metric.mem_closedBall_self (norm_nonneg _)⟩
        rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
        exact hd.trans (max_le le_rfl h))
    obtain ⟨x', hx'⟩ := hS
    simp only [Set.mem_iInter, Set.mem_range] at hx'
    have hle : ∀ c : L, ‖x' - σ c‖ ≤ ‖x - c‖ := fun c => by
      have := hx' _ ⟨c, rfl⟩
      rwa [Metric.mem_closedBall, dist_eq_norm] at this
    refine ⟨x', fun c => ?_⟩
    obtain ⟨c', hc'⟩ := hmin c
    have e2 : ‖(c' : S) - c‖ = ‖x - c‖ := by
      have : (c' : S) - c = (x - c) - (x - c') := by ring
      rw [this, norm_sub_eq_left_of_norm_lt hc']
    have e3 : ‖σ c' - σ c‖ = ‖x - c‖ := by
      rw [← map_sub, hσ]
      push_cast
      exact e2
    have : x' - σ c = (x' - σ c') + (σ c' - σ c) := by ring
    rw [this, norm_add_eq_right_of_norm_lt ((hle c').trans_lt (hc'.trans_eq e3.symm)), e3]

end
end Desingularization.LogResolution.AdditiveWords.IsometricHahnEmbedding
