import Foliation.Curves.Local.Derivations.MonomialFieldCommonDenominator
import Foliation.Curves.Local.Derivations.PerronPositiveBasis

namespace Foliation.Curves.Local.Derivations
open Polynomial

universe u
variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

theorem residueCoordAlgClosure_le_monomialField : residueCoordAlgClosure F ≤ monomialField F := by
  intro x hx
  rw [monomialField, IntermediateField.mem_restrictScalars]
  exact IntermediateField.algebraMap_mem _ (⟨x, hx⟩ : residueCoordAlgClosure F)

theorem xpow_mem_monomialField {γ : ℝ} (hγ : γ ∈ divisibleValueGroup K) : F.valuePow γ ∈ monomialField F := by
  rw [monomialField, IntermediateField.mem_restrictScalars]
  exact IntermediateField.subset_adjoin _ _ ⟨γ, hγ, rfl⟩

theorem t_mem_residueCoordAlgClosure (j : Fin F.residueTrdeg) : F.residueCoord j ∈ residueCoordAlgClosure F :=
  le_relAlgClosure _ (IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩)

theorem frameField_le_monomialField (hF : F.IsMonomialFrame) : frameField F ≤ monomialField F := by
  rw [frameField, IntermediateField.adjoin_le_iff]
  rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
  · rw [← hF.valuePow_valueCoord i]; exact xpow_mem_monomialField (addValReal_x_mem_divisibleValueGroup hF i)
  · exact residueCoordAlgClosure_le_monomialField (t_mem_residueCoordAlgClosure j)

theorem frameFieldAlgClosure_le_relAlgClosure_monomialField (hF : F.IsMonomialFrame) : frameFieldAlgClosure F ≤ relAlgClosure (monomialField F) := relAlgClosure_mono (frameField_le_monomialField hF)

section
variable [IsUltrametricDist Ω]

theorem norm_le_one_of_mem_residueCoordAlgClosure (hL1 : MonomialExpansionFacts K F) {c : Ω} (hc : c ∈ residueCoordAlgClosure F) : ‖c‖ ≤ 1 := by
  by_cases h0 : c = 0
  · rw [h0, norm_zero]; exact zero_le_one
  · rw [hL1.1 c hc h0]

theorem exists_norm_eval_lt_one_of_monic_monomialField (hac : IsAlgClosed Ω) (hL1 : MonomialExpansionFacts K F) (P : Polynomial Ω) (hPm : P.Monic)
    (hPd : 0 < P.natDegree) (hP : ∀ i, P.coeff i ∈ normLeOneIn (monomialField F)) :
    ∃ b ∈ normLeOneIn (monomialField F), ‖P.eval b‖ < 1 := by
  classical
  set n := P.natDegree with hn
  have hex : ∀ i, ∃ c ∈ residueCoordAlgClosure F, ‖P.coeff i - c‖ < 1 := fun i => hL1.2.1 _ (hP i).2
  choose cc hcc hcc' using hex
  let a : Fin n → residueCoordAlgClosure F := fun i => ⟨cc i, hcc i⟩
  let Pκ : Polynomial (residueCoordAlgClosure F) := X ^ n + ∑ i : Fin n, C (a i) * X ^ (i : ℕ)
  have hlt : degree (∑ i : Fin n, C (a i) * X ^ (i : ℕ)) < n := degree_sum_fin_lt a
  have hmon : Pκ.Monic := monic_X_pow_add hlt
  have hdegκ : Pκ.degree = n := by
    rw [degree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow]
  let Pb := Pκ.map (algebraMap (residueCoordAlgClosure F) Ω)
  have hdeg : Pb.degree ≠ 0 := by
    rw [degree_map, hdegκ]; exact_mod_cast hPd.ne'
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_root Pb hdeg
  have hint : IsIntegral (residueCoordAlgClosure F) β := ⟨Pκ, hmon, by rw [eval₂_eq_eval_map]; exact hβ⟩
  have hβκ : β ∈ residueCoordAlgClosure F := by
    show β ∈ relAlgClosure (IntermediateField.adjoin k (Set.range F.residueCoord))
    rw [← relAlgClosure_relAlgClosure]
    exact (mem_relAlgClosure_iff _ β).2 hint
  have hβ1 : ‖β‖ ≤ 1 := norm_le_one_of_mem_residueCoordAlgClosure hL1 hβκ
  refine ⟨β, ⟨residueCoordAlgClosure_le_monomialField hβκ, hβ1⟩, ?_⟩
  have hPb : Pb.eval β = β ^ n + ∑ i ∈ Finset.range n, cc i * β ^ i := by
    simp only [Pb, Pκ, Polynomial.map_add, Polynomial.map_pow, map_X, Polynomial.map_sum,
      Polynomial.map_mul, map_C, eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C]
    congr 1
    exact Fin.sum_univ_eq_sum_range (fun i => cc i * β ^ i) n
  have hPe : P.eval β = β ^ n + ∑ i ∈ Finset.range n, P.coeff i * β ^ i := by
    rw [eval_eq_sum_range, Finset.sum_range_succ, ← hn]
    have : P.coeff n = 1 := hPm
    rw [this, one_mul, add_comm]
  have hdiff : P.eval β = ∑ i ∈ Finset.range n, (P.coeff i - cc i) * β ^ i := by
    have h0 : Pb.eval β = 0 := hβ
    rw [← sub_zero (P.eval β), ← h0, hPe, hPb]
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hdiff]
  apply norm_finset_sum_lt_one
  intro i _
  rw [norm_mul, norm_pow]
  calc ‖P.coeff i - cc i‖ * ‖β‖ ^ i ≤ ‖P.coeff i - cc i‖ * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hβ1) (norm_nonneg _)
    _ < 1 := by rw [mul_one]; exact hcc' i

end

theorem sum_natCast_mul_mem_addSubmonoid_closure_range {r : ℕ} (b : Fin r → ℝ) (n : Fin r → ℕ) :
    (∑ i, (n i : ℝ) * b i) ∈ AddSubmonoid.closure (Set.range b) :=
  AddSubmonoid.sum_mem _ fun i _ => by
    rw [← nsmul_eq_mul]
    exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Set.mem_range_self i)) _

theorem existsBaseWithRequirements (K : IntermediateField k Ω) (F : MonomialFrame K) (h : IsStandardFramedSetup K F) (hE2b : HenselizationInNormalForm K)
    (hE4E6 : IntegersOfAlgClosureEqHenselizationIn K) (hL1 : MonomialExpansionFacts K F) (hD1 : ValueGroupAndRankBounds K F) : ExistsBaseWithRequirements K F := by
  classical
  haveI : IsUltrametricDist Ω := h.1.2.1
  have hSet : IsCompletedAlgClosureSetup K := h.1.2.2
  have hF : F.IsMonomialFrame := h.2
  have hac : IsAlgClosed Ω := hSet.isAlgClosed
  have htriv : ∀ c : k, ‖algebraMap k Ω c‖ ≤ 1 := fun c => by
    by_cases hc : c = 0
    · rw [hc, _root_.map_zero, norm_zero]; exact zero_le_one
    · rw [hSet.norm_algebraMap_eq_one c hc]
  intro S E Ep cs hS hE hEp hcs

  have hdiv : ∀ a ∈ monomialField F, a ≠ 0 → ∀ n : ℕ, 0 < n →
      ∃ b ∈ monomialField F, b ≠ 0 ∧ (n : ℝ) * addValReal b = addValReal a := by
    intro a _ ha0 n hn
    have hva : addValReal a ∈ divisibleValueGroup K := hD1.1 a ha0
    have hγ : addValReal a / n ∈ divisibleValueGroup K := by
      have := (divisibleValueGroup K).smul_mem ((n : ℚ)⁻¹) hva
      rw [Rat.smul_def] at this
      convert this using 1; push_cast; ring
    refine ⟨F.valuePow (addValReal a / n), xpow_mem_monomialField hγ, hF.valuePow_ne_zero _ hγ, ?_⟩
    rw [hF.addValReal_valuePow _ hγ]
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  have hOL := hE4E6 h.1 (monomialField F) hdiv (fun P hPm hPd hP => exists_norm_eval_lt_one_of_monic_monomialField hac hL1 P hPm hPd hP)
  set O := integerSubalgebraOfField (monomialField F) htriv with hO
  have hOle : ∀ s ∈ O, ‖s‖ ≤ 1 := fun s hs => hs.2
  have hOint : IsIntegrallyClosed O := isIntegrallyClosed_integerSubalgebraOfField _ htriv

  have hSh : ∀ x ∈ S, ∃ T : Finset Ω, (↑T : Set Ω) ⊆ normLeOneIn (monomialField F) ∧
      ∀ H : Subalgebra k Ω, IsDominatedHenselianSubring H → (↑T : Set Ω) ⊆ H → x ∈ H := by
    intro x hx
    have hx1 : x ∈ normLeOneIn (relAlgClosure (monomialField F)) := ⟨frameFieldAlgClosure_le_relAlgClosure_monomialField hF (hS hx).1, (hS hx).2⟩
    rw [hOL] at hx1
    obtain ⟨P, Q, G, η, hc, hGm, hG0, hG1, hηr, hη1, hQ1, hxe⟩ := hE2b h.1 O hOle hOint x hx1
    exact mem_of_hensel_root_of_unit_fraction_coeffs (normLeOneIn (monomialField F)) hc hGm hG0 hG1 hηr hη1 hQ1 hxe
  choose! Th hThO hTh using hSh
  set T := S.biUnion Th with hT
  have hTO : ∀ f ∈ T, f ∈ normLeOneIn (monomialField F) := by
    intro f hf
    obtain ⟨x, hx, hfx⟩ := Finset.mem_biUnion.1 hf
    exact hThO x hx hfx

  have hTe := fun f (hf : f ∈ T) => exists_finite_data_of_mem_integers_monomialField hF hL1 (hTO f hf).1 (hTO f hf).2
  choose! Pf Cf hPf hCf hmem using hTe

  set Pall := Ep ∪ T.biUnion Pf with hPall
  have hPallG : ∀ p ∈ Pall, p ∈ divisibleValueGroup K ∧ 0 < p := by
    intro p hp
    rcases Finset.mem_union.1 hp with hp | hp
    · exact hEp p hp
    · obtain ⟨f, hf, hpf⟩ := Finset.mem_biUnion.1 hp
      exact hPf f hf p hpf
  obtain ⟨N, hN, hNW⟩ := exists_common_denominator_of_mem_divisibleValueGroup hF (E ∪ Pall) (by
    intro w hw
    rcases Finset.mem_union.1 hw with hw | hw
    · exact hE w hw
    · exact (hPallG w hw).1)
  set g : Fin F.valueRank → ℝ := fun i => addValReal (F.valueCoord i) / (N : ℝ) with hg
  obtain ⟨bb, hbb_ind, hbb_cl, hbb_pos, hbb_P⟩ := perronPositiveBasisExists F.valueRank g (linearIndependent_addValReal_x_div_natCast hF hN) Pall
    (fun p hp => ⟨hNW p (Finset.mem_union_right _ hp), (hPallG p hp).2⟩)
  set Cs := cs ∪ T.biUnion Cf with hCs
  let b : BaseChart F := ⟨IntermediateField.adjoin k (Set.range F.residueCoord ∪ (↑Cs : Set Ω)), bb⟩
  have hLat : b.lattice = AddSubgroup.closure (Set.range g) := hbb_cl
  have hgam : ∀ i, b.exponent i ∈ divisibleValueGroup K := fun i => by
    have : bb i ∈ AddSubgroup.closure (Set.range g) := by
      rw [← hbb_cl]; exact AddSubgroup.subset_closure (Set.mem_range_self i)
    exact mem_divisibleValueGroup_of_mem_closure_addValReal_x_div_natCast hF N this
  have hCsκ : (↑Cs : Set Ω) ⊆ residueCoordAlgClosure F := by
    intro c hc
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hc) with hc | hc
    · exact hcs hc
    · obtain ⟨f, hf, hcf⟩ := Finset.mem_biUnion.1 hc
      exact hCf f hf (Finset.mem_coe.2 hcf)
  have hkapκ : b.residueField ≤ residueCoordAlgClosure F := by
    show IntermediateField.adjoin k (Set.range F.residueCoord ∪ (↑Cs : Set Ω)) ≤ residueCoordAlgClosure F
    rw [IntermediateField.adjoin_le_iff]
    rintro c (⟨j, rfl⟩ | hc)
    · exact t_mem_residueCoordAlgClosure j
    · exact hCsκ hc
  have hkapR : (b.residueField : Set Ω) ⊆ b.baseRing := fun c hc => subset_henselizationIn_self _ (Or.inl hc)
  have hR : IsDominatedHenselianSubring b.baseRing := by
    apply isDominatedHenselianSubring_henselizationIn_of_norm_le_one hac htriv
    rintro c (hc | ⟨i, rfl⟩)
    · exact norm_le_one_of_mem_residueCoordAlgClosure hL1 (hkapκ hc)
    · exact (norm_xpow_lt_one_of_pos hF (hgam i) (hbb_pos i)).le
  have hmonP : ∀ p ∈ Pall, p ∈ AddSubmonoid.closure (Set.range b.exponent) := by
    intro p hp
    obtain ⟨n, rfl⟩ := hbb_P p hp
    exact sum_natCast_mul_mem_addSubmonoid_closure_range bb n
  refine ⟨b, ⟨hkapκ, ⟨Cs, rfl⟩, hbb_pos, hbb_ind, hgam, fun i => ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [hLat]; exact addValReal_x_mem_closure_addValReal_x_div_natCast i hN
  ·
    intro x hx
    refine hTh x hx b.baseRing hR fun f hf => ?_
    have hfT : f ∈ T := Finset.mem_biUnion.2 ⟨x, hx, hf⟩
    refine hmem f hfT b hgam hR hkapR (fun p hp => hmonP p ?_) ?_
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨f, hfT, hp⟩)
    · intro c hc
      apply IntermediateField.subset_adjoin
      exact Or.inr (Finset.mem_coe.2 (Finset.mem_union_right _
        (Finset.mem_biUnion.2 ⟨f, hfT, Finset.mem_coe.1 hc⟩)))
  · intro e he
    rw [hLat]; exact hNW e (Finset.mem_union_left _ he)
  · intro e he
    have hep : e ∈ Pall := Finset.mem_union_left _ he
    refine ⟨xpow_mem_baseRing_of_mem_closure_gam hF b hgam (hmonP e hep), ?_⟩
    exact norm_xpow_lt_one_of_pos hF (hEp e he).1 (hEp e he).2
  · intro c hc
    apply IntermediateField.subset_adjoin
    exact Or.inr (Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_coe.1 hc)))

end Foliation.Curves.Local.Derivations
