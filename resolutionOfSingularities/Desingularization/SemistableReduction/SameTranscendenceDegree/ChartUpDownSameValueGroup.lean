import Desingularization.SemistableReduction.SameTranscendenceDegree.MonomialDenominators
import Desingularization.SemistableReduction.GoodOpenLoci.IntegralCoeffsValuationEval
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.GoodCharts
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.GoodCharts.MonomialDenominatorDescent

theorem chartUpDownSameValueGroup_of_descendChart_toricRefinement {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) (hUp : Charts.ExistsChartOfAdjoinHenselRoot k Ω w) (hD : DescendChart k Ω w) (hR : ToricRefinement k Ω w) :
    ChartUpDownSameValueGroup k Ω w := by
  classical
  intro l l' K S θ G i T w₀ θ₀ U' g a₁ y q f ψ' N ρ Rp hK hT hT1 hstd hl' hRp hti hU' hθ hw₀ hθ₀
    hf hfar hρ hθr hyK hy hyN hgK ha₁ ha₁U hg hOut A hA Ψ hΨ
  obtain ⟨c', hc'⟩ : ∃ c', c' = MvPolynomial.aeval ![w₀, θ₀] q := ⟨_, rfl⟩
  rw [← hc'] at hl' hfar
  obtain ⟨nu0, hnu⟩ : ∃ nu0, nu0 = boundaryScaleAt S i w₀ := ⟨_, rfl⟩
  rw [← hnu] at hti
  have hnuc : (nu0 = w₀ ∧ ∃ j, i = Sum.inl j) ∨ (nu0 = 1 ∧ ∀ j, i ≠ Sum.inl j) := by
    rw [hnu]; exact boundaryScaleAt_eq_self_or_eq_one S i w₀
  have hSR : S.R = localizationAtCenterSubalgebra w (Algebra.adjoin k (insert θ (Set.range S.coordinates))) := hstd.2.2.2.2
  have hθR : θ ∈ S.R := by
    rw [hSR]; exact le_localizationAtCenterSubalgebra _ (Algebra.subset_adjoin (Set.mem_insert _ _))
  have htR : ∀ j, S.coordinates j ∈ S.R := S.coordinates_mem
  have hθ1 : w θ ≤ 1 := S.valuation_le_one hθR
  have hθ₀1 : w θ₀ ≤ 1 := by
    have e : θ₀ = θ - (θ - θ₀) := by ring
    rw [e]; exact Valuation.map_sub_le w hθ1 hθ.le
  have h1U : w (1 + U') = 1 := Valuation.map_one_add_of_lt w hU'
  have hw₀1 : w w₀ ≤ 1 := by
    rcases hnuc with ⟨h, -⟩ | ⟨h, -⟩
    · have e : S.coordinates i = w₀ * (1 + U') := by rw [hti, h]; ring
      have h2 := S.valuation_le_one (htR i); rw [e, map_mul, h1U, mul_one] at h2; exact h2
    · have e : w₀ = S.coordinates i - U' := by rw [hti, h]; ring
      rw [e]; exact Valuation.map_sub_le w (S.valuation_le_one (htR i)) hU'.le
  have hw₀ne : (∃ j, i = Sum.inl j) → w₀ ≠ 0 := by
    rintro ⟨j, rfl⟩ h0
    have e : S.coordinates (Sum.inl j) = 0 := by
      rw [hti, hnu, boundaryScaleAt_inl, h0]; ring
    exact S.monomialCoordinates_ne_zero j e
  have hc'1 : w c' ≤ 1 := by
    rw [hc', MvPolynomial.aeval_def, ← MvPolynomial.eval_map]
    refine Desingularization.SemistableReduction.OneParameterFlows.JetSeparation.valuation_eval_le_one w (Desingularization.SemistableReduction.OneParameterFlows.JetSeparation.hasIntegralCoeffs_map_algebraMap w (fun c hc => hw c hc) q) (fun j => ?_)
    fin_cases j
    · simpa using hw₀1
    · simpa using hθ₀1
  obtain ⟨s, hs⟩ : ∃ s : Set Ω, s = insert c' (Set.range (updateCoord S i T)) := ⟨_, rfl⟩
  rw [← hs] at hl'
  have hupd : ∀ j, (j = i ∧ updateCoord S i T j = T) ∨ (j ≠ i ∧ updateCoord S i T j = S.coordinates j) := by
    intro j
    by_cases h : j = i
    · subst h; exact Or.inl ⟨rfl, updateCoord_self S j T⟩
    · exact Or.inr ⟨h, updateCoord_of_ne S T h⟩
  have hs1 : ∀ z ∈ s, w z ≤ 1 := by
    rw [hs]; rintro z (rfl | ⟨j, rfl⟩)
    · exact hc'1
    · rcases hupd j with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
      · exact hT1
      · exact S.valuation_le_one (htR j)
  have hsfin : s.Finite := by rw [hs]; exact (Set.finite_range _).insert c'
  obtain ⟨A', hA'⟩ : ∃ A' : Subalgebra k Ω, A' = Algebra.adjoin k s := ⟨_, rfl⟩
  have hAff : IsAffineModel w l' A' := by rw [hl', hA']; exact isAffineModel_adjoin hw hsfin hs1
  have hsl' : ∀ z ∈ s, z ∈ l' := by rw [hl']; exact fun z hz => subset_adjoin k s hz
  have hc's : c' ∈ s := by rw [hs]; exact Set.mem_insert _ _
  have hupds : ∀ j, updateCoord S i T j ∈ s := by rw [hs]; exact fun j => Set.mem_insert_of_mem _ ⟨j, rfl⟩
  have hc'l' : c' ∈ l' := hsl' _ hc's
  have hTs : T ∈ s := by rw [← updateCoord_self S i T]; exact hupds i
  have hts : ∀ j, j ≠ i → S.coordinates j ∈ s := fun j h => by rw [← updateCoord_of_ne S T h]; exact hupds j
  have hadjl' : Algebra.adjoin k (Set.range (updateCoord S i T)) ≤ l'.toSubalgebra :=
    Algebra.adjoin_le (by rintro _ ⟨j, rfl⟩; exact hsl' _ (hupds j))
  have hfl' : ∀ n, f.coeff n ∈ l' := fun n => hadjl' (hf n)
  have hf'l' : (derivative f).eval c' ∈ l' := eval_mem_of_coeff_mem (coeff_derivative_mem_of_coeff_mem hfl') hc'l'
  have hDl' : ∀ n, (hasseDeriv n f).eval c' ∈ l' := fun n =>
    eval_mem_of_coeff_mem (coeff_hasseDeriv_mem_of_coeff_mem hfl' n) hc'l'
  have hupdw₀ : ∀ j, updateCoord S i w₀ j ∈ l' := by
    intro j
    by_cases h : j = i
    · subst h; rw [updateCoord_self]; exact hw₀
    · rw [updateCoord_of_ne S w₀ h]; exact hsl' _ (hts j h)
  obtain ⟨p0, hp0, m0, hm0, hw₀q⟩ := (hAff.2.2 w₀).1 hw₀
  have hm0l' : m0 ∈ l' := hAff.le_toSubalgebra hm0
  obtain ⟨Ψ', hΨ'⟩ : ∃ Ψ' : Finset Ω, Ψ' = (({w₀, θ₀, m0, a₁, (derivative f).eval c'} ∪
      Finset.univ.image (updateCoord S i w₀) ∪
      (Finset.range (f.natDegree + 1)).image (fun n => (hasseDeriv n f).eval c')) : Finset Ω).filter
      (· ≠ 0) := ⟨_, rfl⟩
  have hΨ'l' : ∀ a ∈ Ψ', a ∈ l' ∧ a ≠ 0 := by
    rw [hΨ']; intro a ha
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range] at ha
    refine ⟨?_, ha.2⟩
    rcases ha.1 with ((rfl | rfl | rfl | rfl | rfl) | ⟨j, rfl⟩) | ⟨n, -, rfl⟩
    exacts [hw₀, hθ₀, hm0l', ha₁, hf'l', hupdw₀ j, hDl' n]
  have a₁0 : a₁ ≠ 0 := by rintro rfl; simp at ha₁U
  obtain ⟨C'', ⟨hC''den, hC''sees, hC''ψ, hC''β⟩, -⟩ := hOut (l' ⊔ k⟮U'⟯) rfl A' hAff Ψ' hΨ'l'
  obtain ⟨β'', hβ''m, hβ''w, hβ''R⟩ := hC''β hU'
  have inΨ' : ∀ z, z ≠ 0 → (z = w₀ ∨ z = θ₀ ∨ z = m0 ∨ z = a₁ ∨ z = (derivative f).eval c' ∨
      (∃ j, z = updateCoord S i w₀ j) ∨ ∃ n, n ≤ f.natDegree ∧ z = (hasseDeriv n f).eval c') → z ∈ Ψ' := by
    intro z hz h
    rw [hΨ']
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
    refine ⟨?_, hz⟩
    rcases h with rfl | rfl | rfl | rfl | rfl | ⟨j, rfl⟩ | ⟨n, hn, rfl⟩
    · exact Or.inl (Or.inl (Or.inl rfl))
    · exact Or.inl (Or.inl (Or.inr (Or.inl rfl)))
    · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
    · exact Or.inl (Or.inr ⟨j, rfl⟩)
    · exact Or.inr ⟨n, Nat.lt_succ_of_le hn, rfl⟩
  have monoΨ' : ∀ z ∈ Ψ', C''.IsMonomial z := fun z hz => (hC''sees z hz).1
  have memΨ' : ∀ z, (z ≠ 0 → z ∈ Ψ') → w z ≤ 1 → z ∈ C''.R := by
    intro z hz h1
    by_cases h0 : z = 0
    · rw [h0]; exact zero_mem _
    · exact (hC''sees z (hz h0)).2.1 h1
  have hA'R : A' ≤ C''.R := le_sup_left.trans hC''den.1
  have hU'R : U' ∈ C''.R := hC''den.1 ((le_sup_right : Algebra.adjoin k {U'} ≤ _)
    (Algebra.subset_adjoin (Set.mem_singleton U')))
  have hsR : ∀ z ∈ s, z ∈ C''.R := fun z hz => hA'R (by rw [hA']; exact Algebra.subset_adjoin hz)
  have hw₀R : w₀ ∈ C''.R := memΨ' w₀ (fun h => inΨ' _ h (Or.inl rfl)) hw₀1
  have hθ₀R : θ₀ ∈ C''.R := memΨ' θ₀ (fun h => inΨ' _ h (Or.inr (Or.inl rfl))) hθ₀1
  have hnuR : nu0 ∈ C''.R := by
    rcases hnuc with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    exacts [hw₀R, one_mem _]
  have htR'' : ∀ j, S.coordinates j ∈ C''.R := by
    intro j
    by_cases h : j = i
    · subst h; rw [hti]; exact add_mem hw₀R (mul_mem hnuR hU'R)
    · exact hsR _ (hts j h)
  have hTR'' : T ∈ C''.R := hsR _ hTs
  have hc'R'' : c' ∈ C''.R := hsR _ hc's
  have hw₀mono : w₀ ≠ 0 → C''.IsMonomial w₀ := fun h => monoΨ' _ (inΨ' _ h (Or.inl rfl))
  have hnumono : C''.IsMonomial nu0 := by
    rcases hnuc with ⟨h, hj⟩ | ⟨h, -⟩ <;> rw [h]
    · exact hw₀mono (hw₀ne hj)
    · exact C''.isMonomial_one
  have hxmono'' : ∀ j, C''.IsMonomial (S.x j) := by
    intro j
    by_cases h : Sum.inl j = i
    · subst h
      have hw0 : w₀ ≠ 0 := hw₀ne ⟨j, rfl⟩
      have e : S.x j = w₀ * (1 + U') := by
        change S.coordinates (Sum.inl j) = _; rw [hti, hnu, boundaryScaleAt_inl]; ring
      rw [e]; exact (hw₀mono hw0).mul (C''.isMonomial_of_valuation_eq_one (add_mem (one_mem _) hU'R) h1U)
    · have e : S.x j = updateCoord S i w₀ (Sum.inl j) := (updateCoord_of_ne S w₀ h).symm
      rw [e]
      exact monoΨ' _ (inΨ' _ (by rw [← e]; exact S.monomialCoordinates_ne_zero j) (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Or.inl ⟨_, rfl⟩)))))))
  have hf'ne : (derivative f).eval c' ≠ 0 := hfar.2.1
  have hf'mono'' : C''.IsMonomial ((derivative f).eval c') :=
    monoΨ' _ (inΨ' _ hf'ne (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  have hDmono'' : ∀ n, (hasseDeriv n f).eval c' ≠ 0 → C''.IsMonomial ((hasseDeriv n f).eval c') := by
    intro n hn
    refine monoΨ' _ (inΨ' _ hn (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨n, ?_, rfl⟩)))))))
    by_contra hlt
    exact hn (by rw [hasseDeriv_eq_zero_of_lt_natDegree f n (not_le.mp hlt), eval_zero])
  have ha₁mono : C''.IsMonomial a₁ := monoΨ' _ (inΨ' _ a₁0 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have hm0mono : m0 ≠ 0 → C''.IsMonomial m0 := fun h => monoΨ' _ (inΨ' _ h (Or.inr (Or.inr (Or.inl rfl))))
  have hH : IsHenselianRoot w C''.R (specializeCoeffs G S.coordinates) θ₀ θ :=
    ⟨hstd.1.map _, coeff_specializeCoeffs_mem G S.coordinates C''.R htR'', hθ₀R, hstd.2.2.1, hstd.2.2.2.1, hθ⟩
  obtain ⟨C3, hC3R, -, -, -, hC3mono, -, hC3den⟩ := hUp (l' ⊔ k⟮U'⟯) ((l' ⊔ k⟮U'⟯) ⊔ k⟮θ⟯) C''
    (specializeCoeffs G S.coordinates) θ₀ θ rfl hH
  have h23 : C''.R ≤ C3.R := by rw [hC3R]; exact le_sup_left.trans (le_localizationAtCenterSubalgebra _)
  have hθ3 : θ ∈ C3.R := by
    rw [hC3R]; exact le_localizationAtCenterSubalgebra _ ((le_sup_right : Algebra.adjoin k {θ} ≤ _)
      (Algebra.subset_adjoin (Set.mem_singleton θ)))
  have hSR3 : S.R ≤ C3.R := by
    rw [hSR]; apply centerSubalgebra_le_localRing; apply Algebra.adjoin_le
    rintro z (rfl | ⟨j, rfl⟩)
    · exact hθ3
    · exact h23 (htR'' j)
  have hRp3 : Rp ≤ C3.R := by
    rw [hRp]; apply centerSubalgebra_le_localRing; apply Algebra.adjoin_le
    rintro z (rfl | rfl | rfl | rfl | ⟨j, rfl⟩)
    · exact h23 hTR''
    · exact hθ3
    · exact h23 hθ₀R
    · exact h23 hU'R
    · by_cases h : j = i
      · subst h; rw [updateCoord_self]; exact h23 hw₀R
      · rw [updateCoord_of_ne S w₀ h]; exact h23 (htR'' j)
  obtain ⟨Ψ3, hΨ3⟩ : ∃ Ψ3 : Finset Ω, Ψ3 = ({β'' ^ N / ψ'.eval U', β'' / a₁} ∪
      ((Finset.range (f.natDegree + 1)).filter (fun n => (hasseDeriv n f).eval c' ≠ 0)).image
        (fun n => (nu0 * β'') ^ (n - 1) * (hasseDeriv n f).eval c' / (derivative f).eval c') :
      Finset Ω) := ⟨_, rfl⟩
  have hΨ3mono : ∀ z ∈ Ψ3, C3.IsMonomial z := by
    rw [hΨ3]; intro z hz
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_filter, Finset.mem_range] at hz
    apply hC3mono
    rcases hz with (rfl | rfl) | ⟨n, ⟨-, hn⟩, rfl⟩
    · exact (hβ''m.pow N).div hC''ψ
    · exact hβ''m.div ha₁mono
    · exact (((hnumono.mul hβ''m).pow _).mul (hDmono'' n hn)).div hf'mono''
  obtain ⟨C4, h34, hC4sees, hC4mono, -, -, hC4den⟩ := hR _ C3 Ψ3 hΨ3mono
  have h24 : C''.R ≤ C4.R := h23.trans h34
  have mono4 : ∀ z, C''.IsMonomial z → C4.IsMonomial z := fun z h => hC4mono _ (hC3mono _ h)
  have hSR4 : S.R ≤ C4.R := hSR3.trans h34
  have hRp4 : Rp ≤ C4.R := hRp3.trans h34
  have hx4 : ∀ j, C4.IsMonomial (S.x j) := fun j => mono4 _ (hxmono'' j)
  have hSmono4 : ∀ a, S.IsMonomial a → C4.IsMonomial a := fun a ha => isMonomial_of_localRing_le hSR4 hx4 ha
  have hTR4 : T ∈ C4.R := h24 hTR''
  have hc'R4 : c' ∈ C4.R := h24 hc'R''
  have hu4 : U' / β'' ∈ C4.R := h24 hβ''R
  have hβ''ne : β'' ≠ 0 := hβ''m.ne_zero
  have sees4 : ∀ z ∈ Ψ3, w z < 1 → z ∈ C4.R := fun z hz h => (hC4sees z hz).2.1 h.le
  have inΨ3a : β'' ^ N / ψ'.eval U' ∈ Ψ3 := by rw [hΨ3]; simp
  have inΨ3b : β'' / a₁ ∈ Ψ3 := by rw [hΨ3]; simp
  have inΨ3c : ∀ n, n ≤ f.natDegree → (hasseDeriv n f).eval c' ≠ 0 →
      (nu0 * β'') ^ (n - 1) * (hasseDeriv n f).eval c' / (derivative f).eval c' ∈ Ψ3 := by
    intro n hn h0; rw [hΨ3]
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_filter, Finset.mem_range]
    exact Or.inr ⟨n, ⟨Nat.lt_succ_of_le hn, h0⟩, rfl⟩
  have hKK' : K ≤ (l' ⊔ k⟮U'⟯) ⊔ k⟮θ⟯ := by
    rw [hK]
    refine sup_le (fun z hz => ?_) (IntermediateField.adjoin_simple_le_iff.2 (C3.mem_field_of_mem_localRing (h23 hTR'')))
    obtain ⟨g1, hg1, h1, hh1, -, rfl⟩ := S.exists_eq_div hz
    exact div_mem (C3.mem_field_of_mem_localRing (hSR3 hg1)) (C3.mem_field_of_mem_localRing (hSR3 hh1))
  have hlK : l ≤ K := by rw [hK]; exact le_sup_left
  have hTK : T ∈ K := by rw [hK]; exact (le_sup_right : k⟮T⟯ ≤ _) (mem_adjoin_simple_self k T)
  have hDK : A ⊔ Algebra.adjoin k {T} ≤ K.toSubalgebra :=
    sup_le (fun a ha => (show a ∈ K from hlK (S.mem_field_of_mem_localRing (hA.1 ha))))
      (Algebra.adjoin_le (Set.singleton_subset_iff.2 (show T ∈ K from hTK)))
  have hDR : A ⊔ Algebra.adjoin k {T} ≤ C4.R :=
    sup_le (hA.1.trans hSR4) (Algebra.adjoin_le (Set.singleton_subset_iff.2 hTR4))
  have hDenD : ∀ g ∈ S.R ⊔ Algebra.adjoin k {T}, C4.HasMonomialDenominator (A ⊔ Algebra.adjoin k {T}) g :=
    hasMonomialDenominator_of_mem_sup C4 _ _ _ (fun g hg => MonomialChart.HasMonomialDenominator.of_localRing_le hSR4 hx4 le_sup_left (hA.2 g hg))
      (hasMonomialDenominator_of_mem_adjoin C4 _ (by
        rintro z rfl
        exact MonomialChart.HasMonomialDenominator.of_mem ((le_sup_right : Algebra.adjoin k {z} ≤ _)
          (Algebra.subset_adjoin (Set.mem_singleton z)))))
  have hTST : T ∈ S.R ⊔ Algebra.adjoin k {T} :=
    (le_sup_right : Algebra.adjoin k {T} ≤ _) (Algebra.subset_adjoin (Set.mem_singleton T))
  have hfco : ∀ n, f.coeff n ∈ S.R ⊔ Algebra.adjoin k {T} := by
    intro n
    refine Algebra.adjoin_le ?_ (hf n)
    rintro _ ⟨j, rfl⟩
    rcases hupd j with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
    · exact hTST
    · exact (le_sup_left : S.R ≤ _) (htR j)
  obtain ⟨τ, hτd⟩ : ∃ τ, τ = MvPolynomial.aeval ![S.coordinates i, θ] q := ⟨_, rfl⟩
  have hτ : τ ∈ S.R ⊔ Algebra.adjoin k {T} := by
    have h : τ ∈ Algebra.adjoin k (Set.range ![S.coordinates i, θ]) := by
      rw [Algebra.adjoin_range_eq_range_aeval, hτd]; exact ⟨q, rfl⟩
    refine (le_sup_left : S.R ≤ _) (Algebra.adjoin_le ?_ h)
    rintro _ ⟨j, rfl⟩
    fin_cases j
    · simpa using htR i
    · simpa using hθR
  obtain ⟨E, hE⟩ : ∃ E : Subalgebra k Ω, E = (S.R ⊔ Algebra.adjoin k {T}) ⊔ Algebra.adjoin k {c'} :=
    ⟨_, rfl⟩
  have hRLeE : S.R ≤ E := by rw [hE]; exact le_sup_left.trans le_sup_left
  have hTMemE : T ∈ E := by rw [hE]; exact (le_sup_left : _ ≤ (S.R ⊔ Algebra.adjoin k {T}) ⊔ _) hTST
  have hc'E : c' ∈ E := by
    rw [hE]; exact (le_sup_right : Algebra.adjoin k {c'} ≤ _) (Algebra.subset_adjoin (Set.mem_singleton c'))
  have hsE : ∀ z ∈ s, z ∈ E := by
    rw [hs]; rintro z (rfl | ⟨j, rfl⟩)
    · exact hc'E
    · rcases hupd j with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
      · exact hTMemE
      · exact hRLeE (htR j)
  have hA'E : A' ≤ E := by rw [hA']; exact Algebra.adjoin_le hsE
  have hER : E ≤ C4.R := by
    rw [hE]
    exact sup_le (sup_le hSR4 (Algebra.adjoin_le (Set.singleton_subset_iff.2 hTR4)))
      (Algebra.adjoin_le (Set.singleton_subset_iff.2 hc'R4))
  have hw₀den : C4.HasMonomialDenominator E w₀ := by
    by_cases h0 : w₀ = 0
    · rw [h0]; exact MonomialChart.HasMonomialDenominator.of_mem (zero_mem _)
    · have hm0ne : m0 ≠ 0 := by rintro rfl; exact h0 (by rw [hw₀q, div_zero])
      rw [hw₀q]
      exact MonomialChart.HasMonomialDenominator.div (MonomialChart.HasMonomialDenominator.of_mem (hA'E hp0)) (MonomialChart.HasMonomialDenominator.of_mem (hA'E hm0))
        (mono4 _ (hm0mono hm0ne))
  have hnu4 : C4.IsMonomial nu0 := mono4 _ hnumono
  have hnuden : C4.HasMonomialDenominator E nu0 := by
    rcases hnuc with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · exact hw₀den
    · exact MonomialChart.HasMonomialDenominator.of_mem (one_mem _)
  have hU'den : C4.HasMonomialDenominator E U' := by
    have e : U' = (S.coordinates i - w₀) / nu0 := by
      rw [eq_div_iff hnu4.ne_zero, hti]; ring
    have h := MonomialChart.HasMonomialDenominator.div (hasMonomialDenominator_sub C4 (MonomialChart.HasMonomialDenominator.of_mem (hRLeE (htR i))) hw₀den) hnuden hnu4
    rwa [← e] at h
  have hden4 : C4.HasMonomialDenominatorsOver ((A' ⊔ Algebra.adjoin k {U'}) ⊔ Algebra.adjoin k {θ}) :=
    hC4den _ (hC3den _ hC''den)
  have hDenE : C4.HasMonomialDenominatorsOver E := by
    refine MonomialChart.HasMonomialDenominatorsOver.of_hasMonomialDenominator hden4 hER ?_
    refine hasMonomialDenominator_of_mem_sup C4 _ _ _ (hasMonomialDenominator_of_mem_sup C4 _ _ _ (fun g hg => MonomialChart.HasMonomialDenominator.of_mem (hA'E hg)) ?_) ?_
    · exact hasMonomialDenominator_of_mem_adjoin C4 _ (by rintro z rfl; exact hU'den)
    · exact hasMonomialDenominator_of_mem_adjoin C4 _ (by rintro z rfl; exact MonomialChart.HasMonomialDenominator.of_mem (hRLeE hθR))
  rw [hE] at hDenE
  obtain ⟨r, hrRp, hr⟩ := hθr
  have hr4 : r ∈ C4.R := hRp4 hrRp
  obtain ⟨V₀, hV₀, V₁, hV₁, hV⟩ := Desingularization.SemistableReduction.OneParameterFlows.JetSeparation.exists_aeval_sub_aeval_eq_sum_mul_sub q ![w₀, θ₀] ![S.coordinates i, θ]
  have hPQ4 : Algebra.adjoin k (Set.range ![w₀, θ₀] ∪ Set.range ![S.coordinates i, θ]) ≤ C4.R := by
    apply Algebra.adjoin_le
    rintro _ (⟨j, rfl⟩ | ⟨j, rfl⟩) <;> fin_cases j
    · simpa using h24 hw₀R
    · simpa using h24 hθ₀R
    · simpa using hSR4 (htR i)
    · simpa using hSR4 hθR
  have hv4 : U' / β'' * (V₀ + r * V₁) ∈ C4.R :=
    mul_mem hu4 (add_mem (hPQ4 hV₀) (mul_mem hr4 (hPQ4 hV₁)))
  have hτc : τ - c' = nu0 * β'' * (U' / β'' * (V₀ + r * V₁)) := by
    have e1 : τ - c' = (S.coordinates i - w₀) * (V₀ + r * V₁) := by
      rw [hτd, hc', hV]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination V₁ * hr
    have e2 : β'' * (U' / β'') = U' := by field_simp
    rw [e1, hti]
    linear_combination (-(nu0 * (V₀ + r * V₁))) * e2
  have hwnb : w (nu0 * β'') = w (S.coordinates i - w₀) := by
    rw [map_mul, hβ''w, ← map_mul, hti]; ring_nf
  have hf'pos : 0 < w ((derivative f).eval c') := by
    rw [pos_iff_ne_zero]; exact (Valuation.ne_zero_iff w).2 hf'ne
  have hInFull : ∀ n, 2 ≤ n →
      C4.IsMultipleOfFullMonomial ((τ - c') ^ (n - 1) * (hasseDeriv n f).eval c' /
        (derivative f).eval c') ∧
      w ((τ - c') ^ (n - 1) * (hasseDeriv n f).eval c' /
        (derivative f).eval c') < 1 := by
    intro n hn
    by_cases h0 : (hasseDeriv n f).eval c' = 0
    · rw [h0, mul_zero, zero_div]; exact ⟨C4.isMultipleOfFullMonomial_zero, by simp⟩
    have hnd : n ≤ f.natDegree := by
      by_contra hlt
      exact h0 (by rw [hasseDeriv_eq_zero_of_lt_natDegree f n (not_le.mp hlt), eval_zero])
    have hMw : w ((nu0 * β'') ^ (n - 1) * (hasseDeriv n f).eval c' / (derivative f).eval c') < 1 := by
      rw [map_div₀, map_mul, map_pow, hwnb, div_lt_one hf'pos]
      have hD0 : 0 < w ((hasseDeriv n f).eval c') := by
        rw [pos_iff_ne_zero]; exact (Valuation.ne_zero_iff w).2 h0
      have h1 : w (S.coordinates i - w₀) ^ (n - 1) < ρ ^ (n - 1) :=
        pow_lt_pow_left₀ hρ zero_le (by omega)
      calc w (S.coordinates i - w₀) ^ (n - 1) * w ((hasseDeriv n f).eval c')
          < ρ ^ (n - 1) * w ((hasseDeriv n f).eval c') := mul_lt_mul_of_pos_right h1 hD0
        _ = w ((hasseDeriv n f).eval c') * ρ ^ (n - 1) := mul_comm _ _
        _ ≤ w ((derivative f).eval c') := hfar.2.2 n hn
    have hM := (hC4sees _ (inΨ3c n hnd h0)).2.2 hMw
    have e : (τ - c') ^ (n - 1) * (hasseDeriv n f).eval c' /
        (derivative f).eval c' = (U' / β'' * (V₀ + r * V₁)) ^ (n - 1) *
        ((nu0 * β'') ^ (n - 1) * (hasseDeriv n f).eval c' / (derivative f).eval c') := by
      generalize U' / β'' * (V₀ + r * V₁) = V at hτc ⊢
      rw [hτc]; ring
    rw [e]
    refine ⟨hM.mul_left (pow_mem hv4 _), ?_⟩
    rw [map_mul, map_pow]
    exact mul_lt_one_of_nonneg_of_lt_one_right (pow_le_one₀ zero_le (C4.valuation_le_one hv4)) zero_le hMw
  have hΨ4 : ∀ a ∈ Ψ, a ∈ K ∧ C4.IsMonomial a := fun a ha => ⟨hlK (hΨ a ha).1, hSmono4 _ (hΨ a ha).2⟩
  obtain ⟨C, hCden, hCsees, hCtr, hCβ⟩ := hD l K ((l' ⊔ k⟮U'⟯) ⊔ k⟮θ⟯) S T (A ⊔ Algebra.adjoin k {T}) f
    τ c' C4 Ψ hK hT hKK' hDK hDR hDenD hfco hτ hfar.1 hDenE
    (mono4 _ hf'mono'') hInFull hΨ4
  have hy4 : C4.IsMonomial y := by
    obtain ⟨r', hr'Rp, hyr⟩ := hy
    have hMonomial4 : C4.IsMonomial (ψ'.eval U') := mono4 _ hC''ψ
    have hP0 : ψ'.eval U' ≠ 0 := hMonomial4.ne_zero
    have hPpos : 0 < w (ψ'.eval U') := by
      rw [pos_iff_ne_zero]; exact (Valuation.ne_zero_iff w).2 hP0
    have hlt : w (β'' ^ N / ψ'.eval U') < 1 := by
      rw [map_div₀, map_pow, hβ''w, div_lt_one hPpos]; exact hyN
    have e : (y - ψ'.eval U') / ψ'.eval U' = β'' ^ N / ψ'.eval U' * ((U' / β'') ^ N * r') := by
      have e2 : β'' * (U' / β'') = U' := by field_simp
      rw [hyr, add_sub_cancel_left]
      calc U' ^ N * r' / ψ'.eval U' = (β'' * (U' / β'')) ^ N * r' / ψ'.eval U' := by rw [e2]
        _ = _ := by ring
    refine hMonomial4.of_valuation_sub_div_lt_one (by rw [e]; exact mul_mem (sees4 _ inΨ3a hlt) (mul_mem (pow_mem hu4 N) (hRp4 hr'Rp)))
      (by
        rw [e, map_mul]
        exact mul_lt_one_of_nonneg_of_lt_one_left zero_le hlt
          (C4.valuation_le_one (mul_mem (pow_mem hu4 N) (hRp4 hr'Rp))))
  obtain ⟨r', hr'Rp, hgr⟩ := hg
  have hb : w (β'' / a₁) < 1 := by
    have ha₁pos : 0 < w a₁ := lt_of_le_of_lt zero_le ha₁U
    rw [map_div₀, hβ''w, div_lt_one ha₁pos]; exact ha₁U
  have hgβ : g / (a₁ * β'') ∈ C4.R := by
    have e : g / (a₁ * β'') = U' / β'' + U' / β'' * (U' / β'') * (β'' / a₁) * r' := by
      rw [hgr]; field_simp
    rw [e]
    exact add_mem hu4 (mul_mem (mul_mem (mul_mem hu4 hu4) (sees4 _ inΨ3b hb)) (hRp4 hr'Rp))
  obtain ⟨β0, hβ0m, hβ0w, hβ0R⟩ := hCβ g hgK (a₁ * β'') (mono4 _ (ha₁mono.mul hβ''m)) hgβ
  exact ⟨C, hCden, hCsees, (hCtr y hyK).2.1 hy4, β0, hβ0m, by rw [hβ0w, map_mul, hβ''w], hβ0R⟩

end Desingularization.SemistableReduction.GoodCharts
