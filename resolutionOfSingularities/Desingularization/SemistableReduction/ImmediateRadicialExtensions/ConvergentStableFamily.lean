import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.DoubleExpansionGaussNormBounds
open scoped NNReal
open PowerSeries Filter Topology

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields

open Desingularization.SemistableReduction.AlgClosedValuedFields.NewtonMaps

theorem existsConvergentStableFamily_of_pBasis_of_taylor {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hO : ExistsAlmostOrthogonalPBasis k p) (hT : ExistsTaylorMapWithHasseBound k p) : ExistsConvergentStableFamily k := by
  intro K _ _ v hV hTh hOv S hS0
  obtain ⟨hEss, hk, -⟩ := hV
  haveI := hEss
  obtain ⟨θ, Λ, Λ', A, hFam, hΛΛ', hFG, hfrac, hstab, hover⟩ := hOv
  have hc : ∀ g, coeff 0 (θ g) = g := hFam.const
  have hΛ0 : 0 < Λ := hFam.pos
  have hinZ : ∀ g, g ≠ 0 → ∀ m, 0 < m → v (coeff m (θ g)) * Λ ^ m < v g := hFam.coeff_mul_pow_degree_lt
  obtain ⟨c0, hc0, hgrp⟩ := hFam.grp
  have hgrp' : ∀ g l m, v (coeff m (θ (coeff l (θ g))) - ((m + l).choose l : K) *
      coeff (m + l) (θ g)) * Λ ^ (m + l) ≤ c0 * v g := hgrp
  have hover' : ∀ g ∈ A, ∃ C : ℝ≥0, ∀ l m, v (coeff m (θ (coeff l (θ g)))) * Λ' ^ (m + l) ≤ C :=
    hover
  have hstab' : ∀ g ∈ A, ∀ m, coeff m (θ g) ∈ A := hstab
  set c0' : ℝ≥0 := (c0 + 1) / 2 with hc0'def
  have hc0c0' : c0 < c0' := by rw [hc0'def]; rw [lt_div_iff₀ (by norm_num)]; linarith
  have hc0'1 : c0' < 1 := by rw [hc0'def, div_lt_one (by norm_num)]; linarith
  set N := (Algebra.trdeg k K).toNat
  obtain ⟨c, hc1, hcN⟩ := exists_one_lt_pow_mul_le_one hc0'1 (4 * N + 4)
  obtain ⟨n, τ, hAlmostOrthogonalPBasis, hsep⟩ := hO K v hEss hTh c hc1
  have hnN : n ≤ N := le_trdeg_of_algebraicIndependent hsep.1
  obtain ⟨hcc0, hcx, hx2⟩ := sq_mul_lt_one_of_pow_mul_le_one hc1 hnN hc0c0' hcN
  obtain ⟨T, hTc, hTτ, hTbd⟩ := hT K n τ hsep
  have hTay := hTbd v c hc1.le hAlmostOrthogonalPBasis
  have hτ0 : ∀ i, τ i ≠ 0 := fun i => hsep.1.ne_zero i
  have hsep' := hsep.2
  have hT1 : ∀ j y, v (taylorPartialDeriv T j y) * v (τ j) ≤ c ^ 2 * v y := by
    intro j y
    have := hTay y (Finsupp.single j 1)
    simp only [Finsupp.degree_single, mul_one] at this
    have hp : ∏ i, v (τ i) ^ (Finsupp.single j 1 : Fin n →₀ ℕ) i = v (τ j) := by
      rw [Finset.prod_eq_single j]
      · simp
      · intro b _ hb; simp [Finsupp.single_apply, Ne.symm hb]
      · simp
    rw [hp] at this; exact this
  have hch : ∀ j g, coeffwiseDerivative T j (θ g) = ∑ i, θ (taylorPartialDeriv T i g) * coeffwiseDerivative T j (θ (τ i)) := fun j g =>
    coeffwiseDerivative_algHom_eq_sum hTc hTτ hsep' θ (fun g => by rw [← coeff_zero_eq_constantCoeff_apply]; exact hc g) j g
  choose τa hτa τh hτh hτh0 hτeq using fun i => exists_ne_zero_eq_div A hfrac (τ i)
  have hτa0 : ∀ i, τa i ≠ 0 := fun i h0 => hτ0 i (by rw [hτeq i, h0, zero_div])
  choose sa hsa sh hsh hsh0 hseq using fun s : S => exists_ne_zero_eq_div A hfrac (s : K)
  have hsa0 : ∀ s : S, sa s ≠ 0 := fun s h0 => hS0 (by
    have := hseq s; rw [h0, zero_div] at this; rw [← this]; exact s.2)
  obtain ⟨G, hG⟩ := hFG
  have hsG : ∀ s : G, (s : K) ∈ A := fun s => hG ▸ Algebra.subset_adjoin s.2
  choose da hda dh hdh hdh0 hdeq using fun (s : G) (j : Fin n) => exists_ne_zero_eq_div A hfrac (taylorPartialDeriv T j s)
  have sev := fun {a : K} (ha : a ∈ A) (ha0 : a ≠ 0) =>
    eventually_constantCoeffStrictlyDominates (v := v) θ hc A hΛΛ' hinZ hover' ha ha0
  have ev0 : ∀ᶠ r in 𝓝 Λ, r < Λ' ∧ (∀ i, ConstantCoeffStrictlyDominates v r (θ (τh i))) ∧
      ∀ s j, ConstantCoeffStrictlyDominates v r (θ (dh s j)) :=
    (eventually_lt_nhds hΛΛ').and ((Filter.eventually_all.2 fun i => sev (hτh i) (hτh0 i)).and
      (Filter.eventually_all.2 fun s => Filter.eventually_all.2 fun j => sev (hdh s j) (hdh0 s j)))
  obtain ⟨b0, hb0, hP0⟩ := exists_gt_forall_Ioo_of_eventually ev0
  obtain ⟨ρ₀, hρ₀1, hρ₀2⟩ := exists_between hb0
  obtain ⟨hρ₀Λ', hτhs0, hdhs0⟩ := hP0 ρ₀ hρ₀1 hρ₀2
  have hτB : ∀ i, τ i ∈ strictDenominatorSubalgebra (v := v) θ A ρ₀ := fun i => ⟨τa i, hτa i, τh i, hτh i, hτhs0 i, hτeq i⟩
  have hdB : ∀ (s : G) j, taylorPartialDeriv T j s ∈ strictDenominatorSubalgebra (v := v) θ A ρ₀ :=
    fun s j => ⟨da s j, hda s j, dh s j, hdh s j, hdhs0 s j, hdeq s j⟩
  choose m hm0 hmk using fun s : G => exists_smul_differentialCorrection_eq_zero hTc hTτ hsep' (strictDenominatorSubalgebra (v := v) θ A ρ₀)
    (exists_eq_div_strictDenominatorSubalgebra θ A ρ₀ hfrac) hτB ⟨s, mem_strictDenominatorSubalgebra_of_mem (hsG s)⟩ (fun j => hdB s j)
  choose ma hma mh hmh hmhs hmeq using fun s : G => (m s).2
  have hma0 : ∀ s, ma s ≠ 0 := fun s h0 => hm0 s (Subtype.ext (by
    show ((m s : _) : K) = 0; rw [hmeq s, h0, zero_div]))
  have hinZ' : ∀ g m, weightedCoeff v Λ (θ g) m ≤ v g := by
    intro g m
    by_cases hg : g = 0
    · simp [hg, weightedCoeff]
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h, weightedCoeff_zero, hc]
    · exact (hinZ g hg m h).le
  have hnall := weightedCoeffTendstoZero_of_forall_eq_div (v := v) θ hc A hfrac hΛΛ' hinZ hover'
  have hdetΛ : ConstantCoeffStrictlyDominates v Λ (normalizedJacobian T θ τ).det :=
    constantCoeffStrictlyDominates_det_normalizedJacobian θ hc hτ0 hTτ hinZ' hgrp' hT1 hch (fun _ _ _ => hnall _) (fun _ => hnall _) hcc0
  have hτnull0 : ∀ i, WeightedCoeffTendstoZero v ρ₀ (θ (τ i)) := fun i => by
    rw [hτeq i]
    exact weightedCoeffTendstoZero_div θ hc (weightedCoeffTendstoZero_of_iterate_bounded θ hc hρ₀Λ' (hover' _ (hτa i))) (hτhs0 i)
      (weightedCoeffTendstoZero_of_iterate_bounded θ hc hρ₀Λ' (hover' _ (hτh i)))
  choose Bτ _ hBτ using fun i => exists_pos_bound_weightedCoeff (hτnull0 i)
  have hdetbd := weightedCoeffBounded_det (normalizedJacobian T θ τ) _ (weightedCoeffBounded_normalizedJacobian hτ0 hT1 θ Bτ hBτ)
  have evdet := eventually_constantCoeffStrictlyDominates_nhds hρ₀1 hdetΛ hdetbd
  have ev : ∀ᶠ r in 𝓝 Λ, r < ρ₀ ∧ ConstantCoeffStrictlyDominates v r (normalizedJacobian T θ τ).det ∧ (∀ i, ConstantCoeffStrictlyDominates v r (θ (τa i))) ∧
      (∀ s : S, ConstantCoeffStrictlyDominates v r (θ (sa s)) ∧ ConstantCoeffStrictlyDominates v r (θ (sh s))) ∧ (∀ s : G, ConstantCoeffStrictlyDominates v r (θ (ma s))) ∧
      (∀ i l m, v (coeff m (θ (coeff l (θ (τa i)))) - ((m + l).choose l : K) *
        coeff (m + l) (θ (τa i))) * r ^ (m + l) ≤ c0' * v (τa i)) ∧
      (∀ i l m, v (coeff m (θ (coeff l (θ (τh i)))) - ((m + l).choose l : K) *
        coeff (m + l) (θ (τh i))) * r ^ (m + l) ≤ c0' * v (τh i)) :=
    (eventually_lt_nhds hρ₀1).and (evdet.and ((Filter.eventually_all.2 fun i => sev (hτa i) (hτa0 i)).and
      ((Filter.eventually_all.2 fun s => (sev (hsa s) (hsa0 s)).and (sev (hsh s) (hsh0 s))).and
      ((Filter.eventually_all.2 fun s => sev (hma s) (hma0 s)).and
      ((Filter.eventually_all.2 fun i => eventually_coeff_comp_sub_choose_mul_le θ hc hΛΛ' hΛ0 hc0c0' hgrp' (τa i) (hτa0 i)
          _ (hover' _ (hτa i)).choose_spec).and
        (Filter.eventually_all.2 fun i => eventually_coeff_comp_sub_choose_mul_le θ hc hΛΛ' hΛ0 hc0c0' hgrp' (τh i) (hτh0 i)
          _ (hover' _ (hτh i)).choose_spec))))))
  obtain ⟨b, hb, hP⟩ := exists_gt_forall_Ioo_of_eventually ev
  obtain ⟨ρ, hρ1, hρ2, hirr⟩ := exists_radius_between_no_pow_in_value_set v hk hEss hb
  obtain ⟨hρρ₀, hdet, hτas, hss, hmas, hga, hgh⟩ := hP ρ hρ1 hρ2
  have hρ0 : 0 < ρ := lt_trans hΛ0 hρ1
  have hle : strictDenominatorSubalgebra (v := v) θ A ρ₀ ≤ strictDenominatorSubalgebra (v := v) θ A ρ := by
    rintro _ ⟨a, ha, h, hh, hs, rfl⟩; exact ⟨a, ha, h, hh, constantCoeffStrictlyDominates_of_le hρρ₀.le hs, rfl⟩
  have hτA : ∀ i, τ i ∈ strictDenominatorSubalgebra (v := v) θ A ρ := fun i => hle (hτB i)
  have hτs : ∀ i, ConstantCoeffStrictlyDominates v ρ (θ (τ i)) := fun i => by
    rw [hτeq i]; exact constantCoeffStrictlyDominates_div θ hc (hτas i) (constantCoeffStrictlyDominates_of_le hρρ₀.le (hτhs0 i))
  have hex : ∃ g : K, g ≠ 0 ∧ ¬ ConstantCoeffStrictlyDominates v ρ (θ g) := by
    obtain ⟨g, hg0, mm, hmm, hgm⟩ := hFam.exits ρ hρ1
    refine ⟨g, hg0, fun hs => ?_⟩
    have := hs.2 mm hmm
    rw [weightedCoeff_zero, hc] at this
    exact absurd hgm (not_le.2 this)
  have hrb : ∀ i d, MvWeightedCoeffBounded v (fun _ => ρ) (doubleExpansionRingHom θ (τ i) - taylorSubst θ T (fun _ => 0) (τ i))
      (c0' * v (τ i)) d := fun i d => by
    rw [hτeq i]
    exact mvWeightedCoeffBounded_doubleExpansion_sub_taylorSubst_div θ hc T hTc hc0'1.le (hτas i) (constantCoeffStrictlyDominates_of_le hρρ₀.le (hτhs0 i)) (hga i) (hgh i) d
  have hdgen : ∀ s ∈ G, ∀ j, taylorPartialDeriv T j s ∈ strictDenominatorSubalgebra (v := v) θ A ρ := fun s hs j => hle (hdB ⟨s, hs⟩ j)
  have hkah : ∀ s (hs : s ∈ G), differentialCorrection (T := T) (strictDenominatorSubalgebra (v := v) θ A ρ) hτA
      ⟨s, mem_strictDenominatorSubalgebra_of_mem (hG ▸ Algebra.subset_adjoin hs)⟩ (fun j => hdgen s hs j) = 0 := by
    intro s hs
    have hmC : ((m ⟨s, hs⟩ : strictDenominatorSubalgebra (v := v) θ A ρ₀) : K)⁻¹ ∈ strictDenominatorSubalgebra (v := v) θ A ρ :=
      ⟨mh ⟨s, hs⟩, hmh _, ma ⟨s, hs⟩, hma _, hmas _, by rw [hmeq, inv_div]⟩
    have hm0' : ((m ⟨s, hs⟩ : strictDenominatorSubalgebra (v := v) θ A ρ₀) : K) ≠ 0 := fun h0 =>
      hm0 ⟨s, hs⟩ (Subtype.ext h0)
    exact differentialCorrection_inclusion_eq_zero_of_smul (T := T) _ _ hle hτB ⟨s, mem_strictDenominatorSubalgebra_of_mem (hsG ⟨s, hs⟩)⟩ (fun j => hdB ⟨s, hs⟩ j)
      (m ⟨s, hs⟩) (hmk ⟨s, hs⟩) hmC hm0'
  have hSA : ∀ s ∈ S, s ∈ strictDenominatorSubalgebra (v := v) θ A ρ ∧ ConstantCoeffStrictlyDominates v ρ (θ s) := by
    intro s hs
    have e : s = sa ⟨s, hs⟩ / sh ⟨s, hs⟩ := hseq ⟨s, hs⟩
    refine ⟨⟨sa ⟨s, hs⟩, hsa _, sh ⟨s, hs⟩, hsh _, (hss ⟨s, hs⟩).2, e⟩, ?_⟩
    rw [e]; exact constantCoeffStrictlyDominates_div θ hc (hss ⟨s, hs⟩).1 (hss ⟨s, hs⟩).2
  obtain ⟨h1, h2, h3⟩ := isConvergentStableFamily_strictDenominatorSubalgebra θ hc T hTc hτ0 hTτ hsep' hTay A G hG hfrac hstab' hover'
    (lt_trans hρρ₀ hρ₀Λ') hρ0 hirr hex hτA hτs hdet hcx hx2 hrb hdgen hkah S hSA
  exact ⟨θ, ρ, _, strictDenominatorSubalgebra (v := v) θ A ρ, h1, h2, h3⟩

end Desingularization.SemistableReduction.AlgClosedValuedFields
