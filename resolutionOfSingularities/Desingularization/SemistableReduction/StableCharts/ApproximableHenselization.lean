import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.RationalFunctionField
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.LocalMonomialization.IntegerSubalgebra Desingularization.SemistableReduction.FormalFlows.LocalHenselizationToricRefinement
namespace ApproximableElements
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem finite_setOf_mem_valuation_eval_lt_coeff {S : Set Ω} (hS1 : ∀ s ∈ S, w s ≤ 1)
    (hS2 : ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → w (s - s') = 1) (p : Polynomial Ω) (M : ℝ≥0)
    (hM : ∃ i, w (p.coeff i) = M) : {s | s ∈ S ∧ w (p.eval s) < M}.Finite := by
  classical
  by_contra hinf
  obtain ⟨s, hs, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (p.natDegree + 1)
  obtain ⟨i₀, hi₀⟩ := hM
  have hM0 : M ≠ 0 := by
    obtain ⟨c, hc⟩ : s.Nonempty := Finset.card_pos.1 (by omega)
    intro h; have := (hs hc).2; simp [h] at this
  have hinj : Set.InjOn (id : Ω → Ω) s := Set.injOn_id _
  have hint : ∀ i ∈ s, ∀ n, w ((Lagrange.basis s id i).coeff n) ≤ 1 := by
    intro i hi n
    have hl : Lagrange.basis s id i ∈ Polynomial.lifts w.integer.subtype := by
      refine Subsemiring.prod_mem _ fun j hj => ?_
      have hj' : j ≠ i := Finset.ne_of_mem_erase hj
      have hjs : j ∈ s := Finset.mem_of_mem_erase hj
      have h1 : w (i - j) = 1 := hS2 i (hs hi).1 j (hs hjs).1 hj'.symm
      have hinv : (i - j)⁻¹ ∈ w.integer := by
        rw [Valuation.mem_integer_iff, map_inv₀, h1, inv_one]
      have hneg : -j ∈ w.integer := by
        rw [Valuation.mem_integer_iff, Valuation.map_neg]; exact hS1 j (hs hjs).1
      have e : Lagrange.basisDivisor (id i) (id j) =
          C (w.integer.subtype ⟨_, hinv⟩) * (X + C (w.integer.subtype ⟨_, hneg⟩)) := by
        simp [Lagrange.basisDivisor, sub_eq_add_neg]
      rw [e]
      exact Subsemiring.mul_mem _ (C_mem_lifts _ _) (Subsemiring.add_mem _ (X_mem_lifts _) (C_mem_lifts _ _))
    obtain ⟨r, hr⟩ := (lifts_iff_coeff_lifts _).1 hl n
    rw [← hr]; exact (Valuation.mem_integer_iff _ _).1 r.2
  have hdeg : p.degree < (s.card : WithBot ℕ) := by
    rw [hcard]; refine lt_of_le_of_lt degree_le_natDegree ?_; exact_mod_cast Nat.lt_succ_self _
  have hpq := Lagrange.eq_interpolate (f := p) hinj hdeg
  have hc : p.coeff i₀ = ∑ i ∈ s, p.eval i * (Lagrange.basis s id i).coeff i₀ := by
    conv_lhs => rw [hpq]
    show (∑ i ∈ s, C (p.eval (id i)) * Lagrange.basis s id i).coeff i₀ = _
    rw [finsetSum_coeff]; simp only [coeff_C_mul, id]
  have hlt : w (p.coeff i₀) < M := by
    rw [hc]
    refine Valuation.map_sum_lt _ hM0 fun i hi => ?_
    rw [map_mul]
    calc w (p.eval i) * w ((Lagrange.basis s id i).coeff i₀) ≤ w (p.eval i) * 1 :=
          mul_le_mul_of_nonneg_left (hint i hi i₀) bot_le
      _ = w (p.eval i) := mul_one _
      _ < M := (hs hi).2
  exact absurd hi₀ hlt.ne

theorem range_aeval_infinite_and_pairwise_sub_eq_one {ω : Ω} (hω : ∀ g : Polynomial k, g ≠ 0 → w (aeval ω g) = 1) :
    (Set.range fun g : Polynomial k => aeval ω g).Infinite ∧
    (∀ s ∈ Set.range (fun g : Polynomial k => aeval ω g), w s ≤ 1) ∧
    ∀ s ∈ Set.range (fun g : Polynomial k => aeval ω g), ∀ s' ∈ Set.range (fun g : Polynomial k => aeval ω g),
      s ≠ s' → w (s - s') = 1 := by
  refine ⟨Set.infinite_range_of_injective fun g g' h => ?_, ?_, ?_⟩
  · by_contra hne
    have h1 := hω (g - g') (sub_ne_zero.2 hne)
    rw [map_sub, h, sub_self, map_zero] at h1; exact zero_ne_one h1
  · rintro _ ⟨g, rfl⟩
    by_cases hg : g = 0
    · simp [hg]
    · exact (hω g hg).le
  · rintro _ ⟨g, rfl⟩ _ ⟨g', rfl⟩ hne
    rw [← map_sub]
    exact hω _ (sub_ne_zero.2 fun h => hne (by rw [h]))

theorem valuation_aeval_eq_one_of_isGaussVariable (hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1) {F : IntermediateField k Ω}
    {x : Ω} (hG : IsGaussVariable w F x) (hx : w x = 1) (g : Polynomial k) (hg : g ≠ 0) : w (aeval x g) = 1 := by
  rw [← eval_map_algebraMap]
  apply le_antisymm
  · rw [eval_eq_sum_range]
    refine Valuation.map_sum_le _ fun i _ => ?_
    rw [map_mul, map_pow, hx, one_pow, mul_one, coeff_map]; exact valuation_algebraMap_le_one hw _
  · have h := hG.2 (g.map (algebraMap k Ω)) (fun i => by rw [coeff_map]; exact F.algebraMap_mem _) g.natDegree
    rw [hx, one_pow, mul_one, coeff_map] at h
    rw [show g.coeff g.natDegree = g.leadingCoeff from rfl, hw _ (leadingCoeff_ne_zero.2 hg)] at h
    exact h

theorem mem_localHenselization_of_isApproximable_of_infinite {S : Set Ω} (hSinf : S.Infinite) (hS1 : ∀ s ∈ S, w s ≤ 1)
    (hS2 : ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → w (s - s') = 1) (hP : PrimitiveHenselRootExists k Ω w)
    {L L' : IntermediateField k Ω} {B : Subalgebra k Ω} (hSB : S ⊆ B) (hBL : B ≤ L.toSubalgebra) {t : Ω}
    (ht : IsGaussVariable w L t) (ht1 : w t = 1) (D' : MonomialChart w L') (hD' : D'.R = localizationAtCenterSubalgebra w (B ⊔ Algebra.adjoin k {t}))
    (hL' : L' ≤ L ⊔ k⟮t⟯) {z : Ω} (hz : z ∈ localHenselization w (B ⊔ Algebra.adjoin k {t})) (hza : IsApproximable w L z) :
    z ∈ localHenselization w B := by
  classical
  set F : IntermediateField k Ω := L ⊔ k⟮z⟯ with hF
  have hFA : F ≤ limitField w L := sup_le le_limitField (adjoin_simple_le_iff.2 hza)
  have hG : IsGaussVariable w F t := isGaussVariable_of_le_limitField hFA ht ht1
  have hLF : L ≤ F := le_sup_left
  have hzF : z ∈ F := (le_sup_right : k⟮z⟯ ≤ F) (mem_adjoin_simple_self k z)
  have hBLeF : B ≤ F.toSubalgebra := fun b hb => hLF (hBL hb)
  set Fr := rationalFunctionField F t with hFr
  have hFFr : F ≤ Fr := le_rationalFunctionField F t
  have hR : ∀ r ∈ D'.R, ∃ P Q : Polynomial Ω, CoeffsMem B P ∧ CoeffsMem B Q ∧ w (Q.eval t) = 1 ∧
      r = P.eval t / Q.eval t := by
    intro r hr
    rw [hD'] at hr
    obtain ⟨p, hp, q, hq, hq1, rfl⟩ := hr
    obtain ⟨P, hP', rfl⟩ := exists_coeffsMem_eval_eq_of_mem_sup_adjoin hp
    obtain ⟨Q, hQ', rfl⟩ := exists_coeffsMem_eval_eq_of_mem_sup_adjoin hq
    exact ⟨P, Q, hP', hQ', hq1, rfl⟩
  have hQ0 : ∀ Q : Polynomial Ω, w (Q.eval t) = 1 → Q.eval t ≠ 0 := fun Q h h0 => by
    rw [h0, map_zero] at h; exact zero_ne_one h
  have hRFr : D'.R ≤ Fr.toSubalgebra := by
    intro r hr
    obtain ⟨P, Q, hP1, hQ1, hQt, rfl⟩ := hR r hr
    exact ⟨P, Q, coeffsMem_mono hBLeF hP1, coeffsMem_mono hBLeF hQ1, hQ0 Q hQt, rfl⟩
  have hzs : ((({z} : Finset Ω)) : Set Ω) ⊆ localHenselization w D'.R := by
    rw [Finset.coe_singleton, Set.singleton_subset_iff, hD', localHenselization_centerSubalgebra]; exact hz
  obtain ⟨G, θ₀, θ, hH, hsup, -, hcen⟩ := hP L' D' {z} hzs
  obtain ⟨hGm, hGc, hθ₀, hGθ, hGd, hθθ⟩ := hH
  rw [Finset.coe_singleton] at hsup
  have hzL : z ∈ L' ⊔ k⟮θ⟯ := by
    rw [← hsup]; exact (le_sup_right : adjoin k {z} ≤ _) (subset_adjoin k {z} rfl)
  have hzc := hcen z hzL (by rw [hD', localHenselization_centerSubalgebra]; exact hz)
  have hθFr : θ ∈ Fr := by
    have hle : L' ⊔ adjoin k {z} ≤ Fr :=
      sup_le (hL'.trans (sup_le (hLF.trans hFFr) (adjoin_simple_le_iff.2 (mem_rationalFunctionField_self F t))))
        (adjoin_simple_le_iff.2 (hFFr hzF))
    exact hle (by rw [hsup]; exact (le_sup_right : k⟮θ⟯ ≤ _) (mem_adjoin_simple_self k θ))
  have hsupFr : D'.R ⊔ Algebra.adjoin k {θ} ≤ Fr.toSubalgebra :=
    sup_le hRFr (Algebra.adjoin_le (Set.singleton_subset_iff.2 hθFr))
  obtain ⟨Pz, hPz, Qz, hQz, hQz1, hzPQ⟩ := hzc
  obtain ⟨RP, hRP, rfl⟩ := exists_coeffsMem_eval_eq_of_mem_sup_adjoin hPz
  obtain ⟨RQ, hRQ, rfl⟩ := exists_coeffsMem_eval_eq_of_mem_sup_adjoin hQz
  choose PG QG hPG hQG hQG1 hGeq using fun i => hR _ (hGc i)
  choose PP QP hPP hQP hQP1 hPeq using fun i => hR _ (hRP i)
  choose PQ QQ hPQ hQQ hQQ1 hQeq using fun i => hR _ (hRQ i)
  obtain ⟨P0, Q0, hP0, hQ0', hValOne, hθ₀eq⟩ := hR _ hθ₀
  obtain ⟨nθ, dθ, hnθ, hdθ, hdθt, hθeq⟩ := id hθFr
  have huFr : (derivative G).eval θ ∈ Fr := by
    refine eval_mem_of_coeffsMem (A := Fr.toSubalgebra) (fun i => ?_) hθFr
    rw [coeff_derivative]
    exact mul_mem (hRFr (hGc _)) (add_mem (_root_.natCast_mem Fr i) Fr.one_mem)
  obtain ⟨nu, du, hnu, hdu, hdut, hueq⟩ := huFr
  obtain ⟨nv, dv, hnv, hdv, hdvt, hveq⟩ := (sub_mem hθFr (hRFr hθ₀) : θ - θ₀ ∈ Fr)
  obtain ⟨nQ, dQ, hnQ, hdQ, hdQt, hQeq'⟩ := hsupFr hQz
  set nG := G.natDegree
  set Ps : Finset (Polynomial Ω) := (Finset.range (nG + 1)).image QG ∪
    (Finset.range (RP.natDegree + 1)).image QP ∪ (Finset.range (RQ.natDegree + 1)).image QQ ∪
    {Q0, dθ, nu, du, nv, dv, nQ, dQ} with hPs
  have hPsF : ∀ p ∈ Ps, CoeffsMem F.toSubalgebra p := by
    intro p hp
    simp only [hPs, Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with ((⟨i, -, rfl⟩ | ⟨i, -, rfl⟩) | ⟨i, -, rfl⟩) | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact coeffsMem_mono hBLeF (hQG i)
    · exact coeffsMem_mono hBLeF (hQP i)
    · exact coeffsMem_mono hBLeF (hQQ i)
    · exact coeffsMem_mono hBLeF hQ0'
    all_goals assumption
  have hfin : (⋃ p ∈ (Ps : Set (Polynomial Ω)), {s | s ∈ S ∧ w (p.eval s) ≠ w (p.eval t)}).Finite := by
    refine Set.Finite.biUnion Ps.finite_toSet fun p hp => ?_
    refine (finite_setOf_mem_valuation_eval_lt_coeff hS1 hS2 p _ (exists_valuation_coeff_eq_eval hG ht1 (hPsF p hp))).subset fun s hs => ?_
    exact ⟨hs.1, lt_of_le_of_ne (valuation_eval_le_eval_of_le_one hG ht1 (hPsF p hp) (hS1 s hs.1)) hs.2⟩
  obtain ⟨c, hcS, hc₀⟩ := (hSinf.sdiff hfin).nonempty
  have hgood : ∀ p ∈ Ps, w (p.eval c) = w (p.eval t) := fun p hp => by
    by_contra hne; exact hc₀ (Set.mem_biUnion hp ⟨hcS, hne⟩)
  have hcB : c ∈ B := hSB hcS
  have hspecR : ∀ (r : Ω) (P Q : Polynomial Ω), CoeffsMem B P → CoeffsMem B Q → w (Q.eval t) = 1 →
      r = P.eval t / Q.eval t → Q ∈ Ps → IsRationalSpecialization F t c r (specialize F t c r) ∧ specialize F t c r ∈ localizationSetAtCenter w B := by
    intro r P Q hP1 hQ1 hQt hr hQPs
    have hgQ := hgood Q hQPs
    have hrep : IsRationalSpecialization F t c r (P.eval c / Q.eval c) := by
      rw [hr]; exact isRationalSpecialization_eval_div_eval (coeffsMem_mono hBLeF hP1) (coeffsMem_mono hBLeF hQ1) (hQ0 Q hQt) hgQ
    rw [specialize_eq_of_isRationalSpecialization hG hrep]
    exact ⟨hrep, P.eval c, eval_mem_of_coeffsMem hP1 hcB, Q.eval c, eval_mem_of_coeffsMem hQ1 hcB, by rw [hgQ, hQt], rfl⟩
  have hcoef : ∀ (R : Polynomial Ω) (PR QR : ℕ → Polynomial Ω), (∀ i, CoeffsMem B (PR i)) → (∀ i, CoeffsMem B (QR i)) →
      (∀ i, w ((QR i).eval t) = 1) → (∀ i, R.coeff i = (PR i).eval t / (QR i).eval t) →
      (∀ i ∈ Finset.range (R.natDegree + 1), QR i ∈ Ps) →
      ∀ i, IsRationalSpecialization F t c (R.coeff i) (specialize F t c (R.coeff i)) ∧ specialize F t c (R.coeff i) ∈ localizationSetAtCenter w B := by
    intro R PR QR h1 h2 h3 h4 h5 i
    by_cases hi : i ≤ R.natDegree
    · exact hspecR _ _ _ (h1 i) (h2 i) (h3 i) (h4 i) (h5 i (Finset.mem_range.2 (by omega)))
    · rw [R.coeff_eq_zero_of_natDegree_lt (by omega)]
      have h0 : IsRationalSpecialization F t c (0 : Ω) 0 := isRationalSpecialization_of_mem F.zero_mem
      rw [specialize_eq_of_isRationalSpecialization hG h0]; exact ⟨h0, (localizationAtCenterSubalgebra w B).zero_mem⟩
  have hGc' := hcoef G PG QG hPG hQG hQG1 hGeq fun i hi =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem QG hi)))
  have hRPc := hcoef RP PP QP hPP hQP hQP1 hPeq fun i hi =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem QP hi)))
  have hRQc := hcoef RQ PQ QQ hPQ hQQ hQQ1 hQeq fun i hi =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem QQ hi))
  have hin : ∀ p ∈ ({Q0, dθ, nu, du, nv, dv, nQ, dQ} : Finset (Polynomial Ω)), p ∈ Ps :=
    fun p hp => Finset.mem_union_right _ hp
  obtain ⟨hθ₀r, hθ₀c⟩ := hspecR θ₀ P0 Q0 hP0 hQ0' hValOne hθ₀eq (hin _ (by simp))
  have hθr : IsRationalSpecialization F t c θ (nθ.eval c / dθ.eval c) := by
    rw [hθeq]; exact isRationalSpecialization_eval_div_eval hnθ hdθ hdθt (hgood _ (hin _ (by simp)))
  set θ' := nθ.eval c / dθ.eval c with hθ'
  set θ₀' := specialize F t c θ₀ with hθ₀'
  set G₀ := ∑ i ∈ Finset.range (nG + 1), monomial i (specialize F t c (G.coeff i)) with hG₀
  have hG₀c : ∀ i, G₀.coeff i = specialize F t c (G.coeff i) := coeff_sum_monomial_specialize_coeff hG G
  have hGr : ∀ i, IsRationalSpecialization F t c (G.coeff i) (G₀.coeff i) := fun i => by rw [hG₀c]; exact (hGc' i).1
  have hG0 : G₀.eval θ' = 0 := by
    have h1 := isRationalSpecialization_eval hGr hθr
    rw [hGθ] at h1
    exact isRationalSpecialization_unique hG h1 (isRationalSpecialization_of_mem F.zero_mem)
  have hGd' : w ((derivative G₀).eval θ') = 1 := by
    have h1 := isRationalSpecialization_eval (isRationalSpecialization_derivative_coeff hGr) hθr
    have h2 : IsRationalSpecialization F t c ((derivative G).eval θ) (nu.eval c / du.eval c) := by
      rw [hueq]; exact isRationalSpecialization_eval_div_eval hnu hdu hdut (hgood _ (hin _ (by simp)))
    rw [isRationalSpecialization_unique hG h1 h2, valuation_eval_div_eval_eq (hgood _ (hin _ (by simp))) (hgood _ (hin _ (by simp))), ← hueq, hGd]
  have hθθ' : w (θ' - θ₀') < 1 := by
    have h1 := isRationalSpecialization_sub hθr hθ₀r
    have h2 : IsRationalSpecialization F t c (θ - θ₀) (nv.eval c / dv.eval c) := by
      rw [hveq]; exact isRationalSpecialization_eval_div_eval hnv hdv hdvt (hgood _ (hin _ (by simp)))
    rw [isRationalSpecialization_unique hG h1 h2, valuation_eval_div_eval_eq (hgood _ (hin _ (by simp))) (hgood _ (hin _ (by simp))), ← hveq]
    exact hθθ
  have hmon : G₀.Monic := by
    refine monic_of_natDegree_le_of_coeff_eq_one nG (natDegree_sum_monomial_specialize_coeff_le G) ?_
    rw [hG₀c, hGm.coeff_natDegree]; exact specialize_eq_of_isRationalSpecialization hG (isRationalSpecialization_of_mem F.one_mem)
  set RP₀ := ∑ i ∈ Finset.range (RP.natDegree + 1), monomial i (specialize F t c (RP.coeff i)) with hRP₀
  set RQ₀ := ∑ i ∈ Finset.range (RQ.natDegree + 1), monomial i (specialize F t c (RQ.coeff i)) with hRQ₀
  have hRP₀c : ∀ i, RP₀.coeff i = specialize F t c (RP.coeff i) := coeff_sum_monomial_specialize_coeff hG RP
  have hRQ₀c : ∀ i, RQ₀.coeff i = specialize F t c (RQ.coeff i) := coeff_sum_monomial_specialize_coeff hG RQ
  have hPr := isRationalSpecialization_eval (R := RP) (S := RP₀) (fun i => by rw [hRP₀c]; exact (hRPc i).1) hθr
  have hQr := isRationalSpecialization_eval (R := RQ) (S := RQ₀) (fun i => by rw [hRQ₀c]; exact (hRQc i).1) hθr
  have hQ1 : w (RQ₀.eval θ') = 1 := by
    have h2 : IsRationalSpecialization F t c (RQ.eval θ) (nQ.eval c / dQ.eval c) := by
      rw [hQeq']; exact isRationalSpecialization_eval_div_eval hnQ hdQ hdQt (hgood _ (hin _ (by simp)))
    rw [isRationalSpecialization_unique hG hQr h2, valuation_eval_div_eval_eq (hgood _ (hin _ (by simp))) (hgood _ (hin _ (by simp))), ← hQeq', hQz1]
  have hzeq : z * RQ₀.eval θ' = RP₀.eval θ' := by
    have h1 := isRationalSpecialization_mul (isRationalSpecialization_of_mem (t := t) (c := c) hzF) hQr
    have hQne : RQ.eval θ ≠ 0 := fun h0 => by rw [h0, map_zero] at hQz1; exact zero_ne_one hQz1
    rw [show z * RQ.eval θ = RP.eval θ by rw [hzPQ]; field_simp] at h1
    exact isRationalSpecialization_unique hG h1 hPr
  set B₁ := B ⊔ Algebra.adjoin k {θ'} with hB₁
  have hcB1 : ∀ x ∈ localizationSetAtCenter w B, x ∈ localizationAtCenterSubalgebra w B₁ := fun x hx => localizationAtCenterSubalgebra_mono le_sup_left hx
  have hθ'B1 : θ' ∈ localizationAtCenterSubalgebra w B₁ :=
    le_localizationAtCenterSubalgebra B₁ ((le_sup_right : Algebra.adjoin k {θ'} ≤ B₁) (Algebra.subset_adjoin rfl))
  have hPc : RP₀.eval θ' ∈ localizationAtCenterSubalgebra w B₁ :=
    eval_mem_of_coeffsMem (A := localizationAtCenterSubalgebra w B₁) (fun i => by rw [hRP₀c]; exact hcB1 _ (hRPc i).2) hθ'B1
  have hQc : RQ₀.eval θ' ∈ localizationAtCenterSubalgebra w B₁ :=
    eval_mem_of_coeffsMem (A := localizationAtCenterSubalgebra w B₁) (fun i => by rw [hRQ₀c]; exact hcB1 _ (hRQc i).2) hθ'B1
  have hzc' : z ∈ localizationSetAtCenter w B₁ := by
    have hQ0' : RQ₀.eval θ' ≠ 0 := fun h0 => by rw [h0, map_zero] at hQ1; exact zero_ne_one hQ1
    rw [show z = RP₀.eval θ' / RQ₀.eval θ' by rw [← hzeq]; field_simp]
    exact div_mem_localizationAtCenter hPc hQc hQ1
  exact ⟨G₀, θ₀', θ', hmon, fun i => by rw [hG₀c]; exact (hGc' i).2, hθ₀c, hG0, hGd', hθθ', hzc'⟩

theorem mem_localHenselization_of_isApproximable_of_gauss_mem {ω : Ω} (hω : ∀ g : Polynomial k, g ≠ 0 → w (aeval ω g) = 1) (hP : PrimitiveHenselRootExists k Ω w)
    {L L' : IntermediateField k Ω} {B : Subalgebra k Ω} (hωB : ω ∈ B) (hBL : B ≤ L.toSubalgebra) {t : Ω}
    (ht : IsGaussVariable w L t) (ht1 : w t = 1) (D' : MonomialChart w L') (hD' : D'.R = localizationAtCenterSubalgebra w (B ⊔ Algebra.adjoin k {t}))
    (hL' : L' ≤ L ⊔ k⟮t⟯) {z : Ω} (hz : z ∈ localHenselization w (B ⊔ Algebra.adjoin k {t})) (hza : IsApproximable w L z) :
    z ∈ localHenselization w B := by
  obtain ⟨h1, h2, h3⟩ := range_aeval_infinite_and_pairwise_sub_eq_one hω
  refine mem_localHenselization_of_isApproximable_of_infinite h1 h2 h3 hP ?_ hBL ht ht1 D' hD' hL' hz hza
  rintro _ ⟨g, rfl⟩
  exact (Algebra.adjoin_le (Set.singleton_subset_iff.2 hωB)) (Polynomial.aeval_mem_adjoin_singleton k ω)

end ApproximableElements
end Desingularization.SemistableReduction.FormalFlows
