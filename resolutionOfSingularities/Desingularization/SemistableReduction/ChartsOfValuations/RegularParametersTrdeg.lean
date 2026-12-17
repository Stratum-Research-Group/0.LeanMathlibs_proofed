import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.ChartsOfValuations.RegularParametersCardinality
import Desingularization.SemistableReduction.ChartsOfValuations.ChartExistenceProperties
import Desingularization.SemistableReduction.ChartsOfValuations.LocalUniformizationReductions
open scoped NNReal
open Polynomial

universe u
namespace Desingularization.SemistableReduction.Charts
open Desingularization.SemistableReduction.LocalMonomialization

theorem trdegEqOfRegularParameters_of_existsMonogenicPresentation {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    [Desingularization.PerfectBaseField k] [IsAlgClosed Ω] (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1)
    (hP : ExistsMonogenicPresentation k Ω w) : TrdegEqOfRegularParameters k Ω w := by
  classical
  intro K B hB ι _ z s W hz hW hWi hmax hsep hdim
  obtain ⟨θ, G, hGm, hroot, -, hctr⟩ := hP B hB.1 hB.2.1 ι z s W hz hW hWi hmax hsep
  set R := localizationAtCenterSubalgebra w B with hRdef
  set zw : ι ⊕ Fin s → Ω := Sum.elim z W with hzwdef
  set D := Algebra.adjoin k (insert θ (Set.range zw)) with hDdef
  have hzwR : ∀ i, zw i ∈ R := by
    rintro (i | l)
    · exact (hz i).1
    · exact hW l
  have hR1 : ∀ f ∈ R, w f ≤ 1 := valuation_le_one_of_mem_localizationAtCenterSubalgebra hB.2.1
  have hR2 : ∀ f ∈ R, w f = 1 → f⁻¹ ∈ R := fun f hf h => inv_mem_localizationAtCenterSubalgebra hf h
  have hθR : θ ∈ R := hctr ▸ le_localizationAtCenterSubalgebra D (Algebra.subset_adjoin (Set.mem_insert _ _))
  have hind : AlgebraicIndependent k zw := by
    rw [algebraicIndependent_iff_injective_aeval]
    by_contra hinj
    rw [injective_iff_map_eq_zero] at hinj
    push Not at hinj
    obtain ⟨F, hF, hF0⟩ := hinj
    have : IsLocalRing R := RegularChartDimension.isLocalRing_of_le_one_of_inv_mem R hR1 hR2
    let zw' : ι ⊕ Fin s → R := fun i => ⟨zw i, hzwR i⟩
    letI : Algebra (MvPolynomial (ι ⊕ Fin s) k) R := (MvPolynomial.aeval (R := k) zw').toRingHom.toAlgebra
    have hal : ∀ F, algebraMap (MvPolynomial (ι ⊕ Fin s) k) R F = MvPolynomial.aeval zw' F := fun F => rfl
    have hint := RegularChartDimension.isIntegral_mvPolynomial_of_mem_adjoin R zw hzwR hal θ hθR G hGm hroot
    have hmem := RegularChartDimension.mem_maximalIdeal_iff_valuation_lt_one R hR1 hR2
    set m := IsLocalRing.maximalIdeal R with hm
    have hmh : m.height = (Fintype.card ι : ℕ∞) := by
      have := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := R)
      rw [hdim] at this
      exact_mod_cast this
    have : m.FiniteHeight :=
      Ideal.finiteHeight_iff_lt.2 (Or.inr (by rw [hmh]; exact ENat.natCast_lt_top _))
    obtain ⟨lp, hlast, hlen⟩ := m.exists_ltSeries_length_eq_height
    rw [hmh] at hlen
    have hlen' : lp.length = Fintype.card ι := by exact_mod_cast hlen
    let c : Fin (lp.length + 1) → Ideal (MvPolynomial (ι ⊕ Fin s) k) := fun j =>
      (lp j).asIdeal.comap (algebraMap (MvPolynomial (ι ⊕ Fin s) k) R)
    let I : Fin (lp.length + 1 + 1) → Ideal (MvPolynomial (ι ⊕ Fin s) k) := Fin.cons ⊥ c
    have hI : ∀ j, (I j).IsPrime := by
      intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp only [I, Fin.cons_zero]; exact Ideal.isPrime_bot
      · simp only [I, Fin.cons_succ, c]; exact Ideal.comap_isPrime _ _
    have hs : ∀ j : Fin (lp.length + 1), I j.castSucc < I j.succ := by
      intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · simp only [I, Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ, c]
        rw [bot_lt_iff_ne_bot]
        intro hb
        apply hF0
        have h0 : F ∈ (lp 0).asIdeal.comap (algebraMap (MvPolynomial (ι ⊕ Fin s) k) R) := by
          rw [Ideal.mem_comap, hal]
          have : MvPolynomial.aeval zw' F = 0 := Subtype.ext (by rw [RegularChartDimension.coe_aeval_mk]; exact hF)
          rw [this]; exact Ideal.zero_mem _
        rw [hb] at h0
        exact (Submodule.mem_bot _).1 h0
      · rw [← Fin.succ_castSucc]
        simp only [I, Fin.cons_succ, c]
        exact RegularChartDimension.comap_lt_comap_of_isIntegral hctr hint _ _ (lp.step j)
    set Jd := Ideal.span (Set.range fun i : ι => (MvPolynomial.X (Sum.inl i) : MvPolynomial (ι ⊕ Fin s) k))
      with hJd
    have hJQ : Jd ≤ m.comap (algebraMap (MvPolynomial (ι ⊕ Fin s) k) R) := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, Ideal.mem_comap, hal, hmem, RegularChartDimension.coe_aeval_mk]
      simpa [zw] using (hz i).2
    have hQJ : m.comap (algebraMap (MvPolynomial (ι ⊕ Fin s) k) R) ≤ Jd := by
      intro F hF
      rw [Ideal.mem_comap, hal, hmem, RegularChartDimension.coe_aeval_mk] at hF
      have h1 := RegularChartDimension.sub_rename_aeval_mem_span_X_inl (k := k) F
      set σF := MvPolynomial.aeval (Sum.elim (fun _ => (0 : MvPolynomial (Fin s) k)) MvPolynomial.X) F
      have h2 := hJQ h1
      rw [Ideal.mem_comap, hal, hmem, RegularChartDimension.coe_aeval_mk, map_sub] at h2
      have h3 : w (MvPolynomial.aeval zw (MvPolynomial.rename Sum.inr σF)) < 1 := by
        have : MvPolynomial.aeval zw (MvPolynomial.rename Sum.inr σF) = MvPolynomial.aeval zw F -
            (MvPolynomial.aeval zw F - MvPolynomial.aeval zw (MvPolynomial.rename Sum.inr σF)) := by ring
        rw [this]
        exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hF h2)
      rw [MvPolynomial.aeval_rename] at h3
      have h4 : σF = 0 := by
        by_contra hne
        have h5 := hWi σF hne
        have hc : zw ∘ Sum.inr = W := rfl
        rw [hc, h5] at h3
        exact lt_irrefl _ h3
      rw [h4, map_zero, sub_zero] at h1
      exact h1
    have hQprime : (m.comap (algebraMap (MvPolynomial (ι ⊕ Fin s) k) R)).IsPrime :=
      Ideal.comap_isPrime _ _
    have hlastI : I (Fin.last _) ≤ m.comap (algebraMap (MvPolynomial (ι ⊕ Fin s) k) R) := by
      rw [← Fin.succ_last]
      simp only [I, Fin.cons_succ, c]
      have : lp (Fin.last lp.length) = lp.last := rfl
      rw [this, hlast]
    have hN := RegularChartDimension.le_height_of_chain (lp.length + 1) I hI hs _ hlastI
    have hJtop : Jd ≠ ⊤ := fun h => hQprime.ne_top (top_le_iff.1 (h ▸ hJQ))
    have hh1 := Ideal.height_mono hQJ
    have hh2 := Ideal.height_le_spanFinrank Jd hJtop
    have hh3 : Jd.spanFinrank ≤ Fintype.card ι := by
      have a := Submodule.spanFinrank_span_le_ncard_of_finite
        (R := MvPolynomial (ι ⊕ Fin s) k) (Set.finite_range fun i : ι =>
          (MvPolynomial.X (Sum.inl i) : MvPolynomial (ι ⊕ Fin s) k))
      have b : (Set.range fun i : ι => (MvPolynomial.X (Sum.inl i) : MvPolynomial (ι ⊕ Fin s) k)).ncard
          ≤ Fintype.card ι := by
        rw [← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image, Set.ncard_coe_finset]
        exact Finset.card_image_le.trans (by simp)
      exact a.trans b
    have hfin : ((lp.length + 1 : ℕ) : ℕ∞) ≤ (Fintype.card ι : ℕ∞) :=
      hN.trans (hh1.trans (hh2.trans (by exact_mod_cast hh3)))
    rw [hlen'] at hfin
    norm_cast at hfin
    omega
  refine ⟨hind, ?_⟩
  have hRK : R ≤ K.toSubalgebra := localizationAtCenterSubalgebra_le_intermediateField hB.le_toSubalgebra
  have hKD : ∀ a ∈ K, IsIntegral (IntermediateField.adjoin k (Set.range zw)) a := by
    have iD := RegularChartDimension.isIntegral_adjoin_range_of_mem_adjoin zw θ G hGm hroot
    have iB : ∀ b ∈ B, IsIntegral (IntermediateField.adjoin k (Set.range zw)) b := by
      intro b hb
      have hbD : b ∈ localizationAtCenterSubalgebra w D := hctr ▸ le_localizationAtCenterSubalgebra B hb
      obtain ⟨g', hg', h', hh', -, rfl⟩ := hbD
      rw [div_eq_mul_inv]
      exact (iD g' hg').mul (iD h' hh').inv
    intro a ha
    obtain ⟨g, hg, h, hh, rfl⟩ := (hB.2.2 a).1 ha
    rw [div_eq_mul_inv]
    exact (iB g hg).mul (iB h hh).inv
  have := RegularChartDimension.card_eq_trdeg_of_isIntegral K zw (fun i => hRK (hzwR i)) hind hKD
  simpa using this

end Desingularization.SemistableReduction.Charts
