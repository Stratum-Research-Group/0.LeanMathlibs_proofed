import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.FiniteTypeCenterPBasis
import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.PointExtensionInCharP
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.ProductCharts
open IntermediateField
open scoped NNReal
universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts Desingularization.LogResolution.ThickLocalUniformization.henselValues Desingularization.LogResolution.FFiniteRings.SharpClosureProperties
open Desingularization.LogResolution.PushedBall (normValuation adjoinTuple IsGaussTuple)

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness Desingularization.LogResolution.ThickLocalUniformization.MonomialDenominators
variable {κ : Subfield Ω} {K K' : IntermediateField k Ω}

def regularParamIndices (r c s : ℕ) : Finset (Fin r ⊕ Fin c ⊕ Fin s) := Finset.univ.filter fun i => ∀ l, i ≠ .inr (.inr l)
def extendByZero {r c s p : ℕ} [NeZero p] (J : Fin s → Fin p) : Fin r ⊕ Fin c ⊕ Fin s → Fin p := Sum.elim 0 (Sum.elim 0 J)

omit [IsUltrametricDist Ω] in
theorem sum_pMonomial_filter_eq_sum_extendByZero {r c s p : ℕ} [NeZero p] (t : Fin r ⊕ Fin c ⊕ Fin s → Ω) (a : (Fin r ⊕ Fin c ⊕ Fin s → Fin p) → Ω) :
    ∑ I ∈ Finset.univ.filter (fun I : Fin r ⊕ Fin c ⊕ Fin s → Fin p => ∀ i ∈ regularParamIndices r c s, (I i : ℕ) = 0), pMonomial p t I * a I ^ p =
      ∑ J : Fin s → Fin p, (∏ l, t (.inr (.inr l)) ^ (J l : ℕ)) * a (extendByZero J) ^ p := by
  symm
  refine Finset.sum_bij' (fun J _ => extendByZero J) (fun I _ l => I (.inr (.inr l))) (fun J _ => ?_) (fun _ _ => Finset.mem_univ _)
    (fun J _ => rfl) (fun I hI => ?_) fun J _ => ?_
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rintro (i | j | l) h
    exacts [rfl, rfl, absurd rfl ((Finset.mem_filter.1 h).2 l)]
  · have := (Finset.mem_filter.1 hI).2
    funext i
    rcases i with i | j | l
    · exact Fin.ext (this _ (by simp [regularParamIndices])).symm
    · exact Fin.ext (this _ (by simp [regularParamIndices])).symm
    · rfl
  · simp [pMonomial, extendByZero, Fintype.prod_sum_type]

omit [IsUltrametricDist Ω] in
theorem sum_regularParamIndices {r c s : ℕ} (f : Fin r ⊕ Fin c ⊕ Fin s → Ω) : ∑ i ∈ regularParamIndices r c s, f i = ∑ i, f (.inl i) + ∑ j, f (.inr (.inl j)) := by
  simp [regularParamIndices, Finset.sum_filter, Fintype.sum_sum_type]

variable [CompleteSpace Ω]

omit [CompleteSpace Ω] in
theorem normValuation_lt_one_of_sum_residueCoords_lt_one (C : ValuationChart (normValuation Ω) K) (hd : IsNoetherianLocalClosure (ringExpChar Ω) C) (W : Fin C.s → Ω) (hW : ∀ l, W l ∈ centerRingClosure C)
    (hW' : ∀ l, ‖W l - C.W l‖ < 1) (g : (Fin C.s → Fin (ringExpChar Ω)) → Ω) (hg : ∀ J, g J ∈ centerRingClosure C)
    (h : normValuation Ω (∑ J, (∏ l, W l ^ (J l : ℕ)) * g J ^ ringExpChar Ω) < 1) (J) : normValuation Ω (g J) < 1 := by
  choose r hr using fun J => hd.res ⟨g J, hg J⟩
  have ms := fun a : centerRingClosure C => mem_normLtOneIdeal_iff hd.loc.le a
  have : Ideal.Quotient.mk (normLtOneIdeal (centerRingClosure C)) (∑ J, (∏ l, (⟨W l, hW l⟩ : centerRingClosure C) ^ (J l : ℕ)) * ⟨g J, hg J⟩ ^ ringExpChar Ω) =
      Ideal.Quotient.mk _ (∑ J, (∏ l, toCenterRingClosure C ⟨C.W l, C.W_mem l⟩ ^ (J l : ℕ)) * toCenterRingClosure C (r J) ^ ringExpChar Ω) := by
    simp only [map_sum, map_mul, map_prod, map_pow]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [Ideal.Quotient.eq.2 ((ms (⟨g J, hg J⟩ - toCenterRingClosure C (r J))).2 (hr J))]
    congr 1
    exact Finset.prod_congr rfl fun l _ => by rw [Ideal.Quotient.eq.2 ((ms (⟨W l, hW l⟩ - toCenterRingClosure C ⟨C.W l, C.W_mem l⟩)).2 (hW' l))]
  have h2 := (ms _).1 (Ideal.Quotient.eq.1 this)
  have e : ∀ x : C.R, ((toCenterRingClosure C x : centerRingClosure C) : Ω) = x := fun _ => rfl
  push_cast [e] at h2
  have h3 := C.res_pind (fun J => r J) (fun J => (r J).2) (by
    rw [← sub_sub_cancel (∑ J, (∏ l, W l ^ (J l : ℕ)) * g J ^ ringExpChar Ω) (∑ J, _)]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h (normValuation_lt_one_iff.2 h2))) J
  rw [show g J = (g J - r J) + r J by ring]
  exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (normValuation_lt_one_iff.2 (hr J)) h3)

omit [CompleteSpace Ω] in
theorem monomialCoords_dvd_or_dvd_of_dvd_mul (p : ℕ) [Fact p.Prime] [CharP Ω p] (C : ValuationChart (normValuation Ω) K) (hd : IsNoetherianLocalClosure p C) (i : Fin C.r) :
    ∀ a ∈ centerRingClosure C, ∀ b ∈ centerRingClosure C, (∃ y ∈ centerRingClosure C, a * b = C.x i * y) → (∃ y ∈ centerRingClosure C, a = C.x i * y) ∨ ∃ y ∈ centerRingClosure C, b = C.x i * y := by
  classical
  haveI := hd.noeth
  haveI := isLocalRing_of_isValuationLocal hd.loc
  haveI : CharP (centerRingClosure C) p := RingHom.charP (centerRingClosure C).subtype Subtype.val_injective p
  have hte : coordInClosure C ∘ (paramToIdx C ∘ finSumFinEquiv.symm) = toCenterRingClosure C ∘ paramInRing C := funext fun j => Subtype.ext (params_eq_coords_paramToIdx C _).symm
  have h := (Desingularization.LogResolution.ThickLocalUniformization.ChartPrimeIdeals.isPrime_span_image_and_not_mem (coordInClosure C) hd.pb (paramToIdx C ∘ finSumFinEquiv.symm) ((paramToIdx_injective C).comp finSumFinEquiv.symm.injective) (by
    rw [hte, maximalIdeal_eq_normLtOneIdeal hd.loc]
    refine le_antisymm (Ideal.span_le.2 ?_) fun s hs => hd.max s ((mem_normLtOneIdeal_iff hd.loc.le s).1 hs)
    rintro _ ⟨j, rfl⟩; exact (mem_normLtOneIdeal_iff hd.loc.le _).2 (normValuation_lt_one_iff.1 (C.params_mem_and_valuation_lt_one _).2)) (fun j => j = finSumFinEquiv (.inl i))).1
  have e : (coordInClosure C ∘ (paramToIdx C ∘ finSumFinEquiv.symm)) '' {j | j = finSumFinEquiv (.inl i)} = {coordInClosure C (.inl i)} := by
    rw [Set.setOf_eq_eq_singleton, Set.image_singleton]; simp [paramToIdx]
  rw [e] at h
  rintro a ha b hb ⟨y, hy, e⟩
  have := h.mem_or_mem (x := ⟨a, ha⟩) (y := ⟨b, hb⟩) (Ideal.mem_span_singleton'.2 ⟨⟨y, hy⟩, Subtype.ext (by
    change y * C.x i = a * b; rw [e, mul_comm])⟩)
  refine this.imp (fun h => ?_) fun h => ?_ <;>
  · obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 h
    exact ⟨z, z.2, by rw [mul_comm]; exact (congrArg Subtype.val hz).symm⟩

omit [CompleteSpace Ω] in
theorem eq_zero_of_sum_pMonomial_eq_zero_of_mem_closure (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (p : ℕ) [Fact p.Prime] [CharP Ω p]
    (C : ValuationChart (normValuation Ω) K) (hT : Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.IsThick (normValuation Ω) K) (a : (C.CoordinateIndex → Fin p) → Ω) (ha : ∀ I, a I ∈ closure (K : Set Ω))
    (h : ∑ I, pMonomial p C.coords I * a I ^ p = 0) (I) : a I = 0 := by
  classical
  obtain ⟨c, hc, hb⟩ := AdmissibleGaussIdeals.exists_pos_mul_valuation_pow_le_sum_pMonomial (isThickPBasisRing_comap_chartRing p hk C hT)
  let E := (finIdxEquiv C).arrowCongr (Equiv.refl (Fin p))
  have hcl : IsClosed {a : (C.CoordinateIndex → Fin p) → Ω | (c : ℝ) * ‖a I‖ ^ p ≤ ‖∑ I, pMonomial p C.coords I * a I ^ p‖} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have hsub : Set.pi Set.univ (fun _ => (K : Set Ω)) ⊆ {a : (C.CoordinateIndex → Fin p) → Ω | (c : ℝ) * ‖a I‖ ^ p ≤ ‖∑ I, pMonomial p C.coords I * a I ^ p‖} := by
    intro b hb'
    have := hb (fun J => ⟨b (E J), hb' _ trivial⟩) (E.symm I)
    have e : ((∑ J, pMonomial p (coordInField C ∘ finIdxEquiv C) J * (⟨b (E J), hb' _ trivial⟩ : K) ^ p : K) : Ω) = ∑ I, pMonomial p C.coords I * b I ^ p := by
      push_cast
      refine Fintype.sum_equiv E _ _ fun J => ?_
      congr 1
      simp only [pMonomial]; push_cast
      exact Fintype.prod_equiv (finIdxEquiv C) _ _ fun i => by simp [E, coordInField]
    have h2 : c * normValuation Ω (b (E (E.symm I))) ^ p ≤ normValuation Ω ((_ : K) : Ω) := this
    rw [e, Equiv.apply_symm_apply] at h2
    exact_mod_cast h2
  have := closure_minimal hsub hcl (by rw [closure_pi_set]; exact fun J _ => ha J)
  rw [Set.mem_setOf_eq, h, norm_zero] at this
  have hc' : (0 : ℝ) < c := hc
  have : ‖a I‖ ^ p ≤ 0 := by nlinarith [pow_nonneg (norm_nonneg (a I)) p]
  exact norm_eq_zero.1 (pow_eq_zero_iff (Fact.out : p.Prime).ne_zero |>.1 (le_antisymm this (by positivity)))

omit [CompleteSpace Ω] in
theorem centerRingClosure_le_topologicalClosure {p : ℕ} (C : ValuationChart (normValuation Ω) K) (hd : IsNoetherianLocalClosure p C) (R : Subring Ω) (hR : R ≤ centerRingClosure C)
    (h0 : ∀ f ∈ C.R, ∃ g ∈ R, ‖f - g‖ < 1)
    (h1 : ∀ j, ∃ g : centerRingClosure C, (g : Ω) ∈ R ∧ (toCenterRingClosure C ∘ paramInRing C) j - g ∈ Ideal.span (Set.range (toCenterRingClosure C ∘ paramInRing C)) ^ 2) :
    centerRingClosure C ≤ R.topologicalClosure := by
  set J := Ideal.span (Set.range (toCenterRingClosure C ∘ paramInRing C))
  have P0 : ∀ f : centerRingClosure C, ∃ g : centerRingClosure C, (g : Ω) ∈ R ∧ f - g ∈ J := fun f => by
    obtain ⟨r, hr⟩ := hd.res f
    obtain ⟨g, hg, h⟩ := h0 r r.2
    refine ⟨⟨g, hR hg⟩, hg, hd.max _ ?_⟩
    change ‖(f : Ω) - g‖ < 1
    rw [show (f : Ω) - g = (f - r) + (r - g) by ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hr h)
  have P1 : ∀ f ∈ J, ∃ g ∈ J, (g : Ω) ∈ R ∧ f - g ∈ J ^ 2 := fun f hf => by
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      obtain ⟨g, hg, h⟩ := h1 j
      refine ⟨g, ?_, hg, h⟩
      rw [← sub_sub_cancel ((toCenterRingClosure C ∘ paramInRing C) j) g]
      exact J.sub_mem (Ideal.subset_span ⟨j, rfl⟩) (Ideal.pow_le_self two_ne_zero h)
    | zero => exact ⟨0, J.zero_mem, R.zero_mem, by simp⟩
    | add x y _ _ ix iy =>
      obtain ⟨g, a1, a2, a3⟩ := ix; obtain ⟨g', b1, b2, b3⟩ := iy
      exact ⟨g + g', J.add_mem a1 b1, R.add_mem a2 b2, by rw [add_sub_add_comm]; exact Ideal.add_mem _ a3 b3⟩
    | smul a x _ ix =>
      obtain ⟨g, a1, a2, a3⟩ := ix; obtain ⟨g', b2, b3⟩ := P0 a
      refine ⟨g' * g, J.mul_mem_left _ a1, R.mul_mem b2 a2, ?_⟩
      rw [smul_eq_mul, show a * x - g' * g = a * (x - g) + (a - g') * g by ring]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ a3) (pow_two J ▸ Ideal.mul_mem_mul b3 a1)
  have PN : ∀ N : ℕ, ∀ f ∈ J ^ N, ∃ g ∈ J ^ N, (g : Ω) ∈ R ∧ f - g ∈ J ^ (N + 1) := fun N => by
    induction N with
    | zero => intro f _; obtain ⟨g, a, b⟩ := P0 f; exact ⟨g, by simp, a, by simpa using b⟩
    | succ N ih =>
      intro f hf
      rw [pow_succ] at hf
      refine Submodule.mul_induction_on hf (fun a ha b hb => ?_) ?_
      · obtain ⟨g, a1, a2, a3⟩ := ih a ha; obtain ⟨g', b1, b2, b3⟩ := P1 b hb
        refine ⟨g * g', pow_succ J N ▸ Ideal.mul_mem_mul a1 b1, R.mul_mem a2 b2, ?_⟩
        rw [show a * b - g * g' = (a - g) * b + g * (b - g') by ring]
        exact Ideal.add_mem _ (pow_succ J (N + 1) ▸ Ideal.mul_mem_mul a3 hb) (pow_add J N 2 ▸ Ideal.mul_mem_mul a1 b3)
      · rintro x y ⟨g, a1, a2, a3⟩ ⟨g', b1, b2, b3⟩
        exact ⟨g + g', Ideal.add_mem _ a1 b1, R.add_mem a2 b2, by rw [add_sub_add_comm]; exact Ideal.add_mem _ a3 b3⟩
  have Q : ∀ (N : ℕ) (f : centerRingClosure C), ∃ g : centerRingClosure C, (g : Ω) ∈ R ∧ f - g ∈ J ^ N := fun N f => by
    induction N with
    | zero => exact ⟨0, R.zero_mem, by simp⟩
    | succ N ih =>
      obtain ⟨g, a, b⟩ := ih; obtain ⟨g', -, a', b'⟩ := PN N _ b
      exact ⟨g + g', R.add_mem a a', by rw [← sub_sub]; exact b'⟩
  obtain ⟨δ, d0, d1, hδ⟩ := exists_norm_le_lt_one (F := Ω) (fun j => ((toCenterRingClosure C ∘ paramInRing C) j : Ω)) fun j => normValuation_lt_one_iff.1 (C.params_mem_and_valuation_lt_one _).2
  intro f hf
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε d1
  obtain ⟨g, a, b⟩ := Q N ⟨f, hf⟩
  exact ⟨g, a, by rw [dist_eq_norm]; exact (norm_le_pow_of_mem_span_pow (centerRingClosure C).subtype (fun x => hd.loc.le x x.2) _ d0 hδ N _ b).trans_lt hN⟩

omit [CompleteSpace Ω] in
theorem exists_eq_add_pow_mul_of_mem_centerRingClosure {p : ℕ} (C₂ : ValuationChart (normValuation Ω) K) (hd : IsNoetherianLocalClosure p C₂) (S : Subring Ω) (hS : centerRingClosure C₂ ≤ S) {μ : Ω}
    (hμ : ∀ f ∈ C₂.R, ‖f‖ < 1 → ∃ s ∈ S, f = μ * s) (N : ℕ) {z : Ω} (hz : z ∈ centerRingClosure C₂) :
    ∃ r ∈ C₂.R, ∃ s ∈ S, z = r + μ ^ N * s := by
  set J := Ideal.span (Set.range (toCenterRingClosure C₂ ∘ paramInRing C₂))
  have h1 : ∀ f ∈ J, ∃ s ∈ S, (f : Ω) = μ * s := fun f hf => by
    induction hf using Submodule.span_induction with
    | mem x hx => obtain ⟨j, rfl⟩ := hx; exact hμ _ (paramInRing C₂ j).2 (normValuation_lt_one_iff.1 (C₂.params_mem_and_valuation_lt_one _).2)
    | zero => exact ⟨0, S.zero_mem, by simp⟩
    | add x y _ _ ix iy =>
      obtain ⟨s, a, b⟩ := ix; obtain ⟨s', a', b'⟩ := iy
      exact ⟨s + s', S.add_mem a a', by rw [Subring.coe_add, b, b', mul_add]⟩
    | smul c x _ ix =>
      obtain ⟨s, a, b⟩ := ix
      exact ⟨c * s, S.mul_mem (hS c.2) a, by rw [smul_eq_mul, Subring.coe_mul, b]; ring⟩
  have h2 : ∀ N : ℕ, ∀ f ∈ J ^ N, ∃ s ∈ S, (f : Ω) = μ ^ N * s := fun N => by
    induction N with
    | zero => exact fun f _ => ⟨f, hS f.2, by simp⟩
    | succ N ih =>
      intro f hf
      rw [pow_succ] at hf
      refine Submodule.mul_induction_on hf (fun a ha b hb => ?_) ?_
      · obtain ⟨s, a1, a2⟩ := ih a ha; obtain ⟨s', b1, b2⟩ := h1 b hb
        exact ⟨s * s', S.mul_mem a1 b1, by rw [Subring.coe_mul, a2, b2]; ring⟩
      · rintro x y ⟨s, a, b⟩ ⟨s', a', b'⟩
        exact ⟨s + s', S.add_mem a a', by rw [Subring.coe_add, b, b', mul_add]⟩
  obtain ⟨r, hr⟩ := hd.dec N ⟨z, hz⟩
  obtain ⟨s, a, b⟩ := h2 N _ hr
  exact ⟨r, r.2, s, a, by rw [← b]; change z = r + (z - r); ring⟩

end Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
