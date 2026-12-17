import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.CompletionSetting
open scoped NNReal
open IsLocalRing

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.CompletionRegularity
open Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion

universe u

theorem mem_minimalPrimes_of_pow_le {A : Type*} [CommRing A] {I P : Ideal A} [hP : P.IsPrime]
    (hIP : I ≤ P) {c : ℕ} (hc : P ^ c ≤ I) : P ∈ I.minimalPrimes := by
  refine ⟨⟨hP, hIP⟩, fun Q hQ _ => ?_⟩
  intro x hx
  exact hQ.1.mem_of_pow_mem c (hQ.2 (hc (Ideal.pow_mem_pow hx c)))

section
variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0} {R S : Type u} [CommRing R] [IsLocalRing R] [CommRing S]
  {i : R →+* Ω} {j : S →+* Ω} {ι : R →+* S} {m : ℕ} {z : Fin m → R}

theorem map_span_eq_parameterIdeal : Ideal.map ι (Ideal.span (Set.range z)) = parameterIdeal ι z := by
  rw [Ideal.map_span, ← Set.range_comp]; rfl

theorem spanFinrank_parameterIdeal_le : (parameterIdeal ι z).spanFinrank ≤ m := by
  refine le_trans (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range (ι ∘ z))) ?_
  rw [← Set.image_univ]
  exact (Set.ncard_image_le Set.finite_univ).trans (by simp [Set.ncard_univ])

theorem CompletionSetting.exists_valuation_le_pow_of_mem_parameterIdeal_pow (h : CompletionSetting w i j ι z) :
    ∃ ρ : ℝ≥0, ρ < 1 ∧ ∀ (N : ℕ) (s : S), s ∈ parameterIdeal ι z ^ N → w (j s) ≤ ρ ^ N := by
  classical
  set ρ : ℝ≥0 := Finset.univ.sup (fun k => w (i (z k))) with hρ
  have hρ1 : ρ < 1 := by
    rw [hρ, Finset.sup_lt_iff (by simp)]
    exact fun k _ => h.valuation_param_lt_one k
  have h1 : ∀ s ∈ parameterIdeal ι z, w (j s) ≤ ρ := by
    intro s hs
    induction hs using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      simp only [Function.comp_apply, h.comp]
      exact Finset.le_sup (f := fun k => w (i (z k))) (Finset.mem_univ k)
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact le_trans (Valuation.map_add _ _ _) (max_le hx hy)
    | smul a x _ hx =>
      rw [smul_eq_mul, map_mul, Valuation.map_mul]
      calc w (j a) * w (j x) ≤ 1 * ρ := mul_le_mul' (h.valuation_image_le_one a) hx
        _ = ρ := one_mul _
  refine ⟨ρ, hρ1, fun N => ?_⟩
  induction N with
  | zero => intro s _; simpa using h.valuation_image_le_one s
  | succ N ih =>
    intro s hs
    rw [pow_succ] at hs
    refine Submodule.mul_induction_on hs ?_ ?_
    · intro a ha b hb
      rw [map_mul, Valuation.map_mul, pow_succ]
      exact mul_le_mul' (ih a ha) (h1 b hb)
    · intro x y hx hy
      rw [map_add]; exact le_trans (Valuation.map_add _ _ _) (max_le hx hy)

theorem CompletionSetting.mem_span_pow_of_map_mem_parameterIdeal_pow (h : CompletionSetting w i j ι z) (hdec : ∀ (N : ℕ) (s : S), ∃ r : R, s - ι r ∈ parameterIdeal ι z ^ N)
    (N : ℕ) (x : R) (hx : ι x ∈ parameterIdeal ι z ^ N) : x ∈ Ideal.span (Set.range z) ^ N := by
  obtain ⟨ρ, hρ1, hρ⟩ := h.exists_valuation_le_pow_of_mem_parameterIdeal_pow
  obtain ⟨ε, hε, hεN⟩ := h.chart N
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hε hρ1
  rw [← map_span_eq_parameterIdeal, ← Ideal.map_pow] at hx
  have hx' : ι x ∈ Submodule.span S (ι '' ((Ideal.span (Set.range z) ^ N : Ideal R) : Set R)) := hx
  obtain ⟨n, f, g, hfg⟩ := Submodule.mem_span_set'.1 hx'
  choose a ha haeq using fun k => (g k).2
  choose b hb using fun k => hdec M (f k)
  set y := ∑ k, b k * a k with hy_def
  have hy : y ∈ Ideal.span (Set.range z) ^ N :=
    Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (ha k)
  have hxy : ι (x - y) ∈ parameterIdeal ι z ^ M := by
    have e : ι (x - y) = ∑ k, (f k - ι (b k)) * ι (a k) := by
      rw [map_sub, ← hfg, hy_def, map_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, haeq, smul_eq_mul, sub_mul]
    rw [e]
    exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_right _ _ (hb k)
  have hw : w (i (x - y)) < ε := by
    rw [← h.comp]; exact lt_of_le_of_lt (hρ M _ hxy) hM
  have e2 : x = (x - y) + y := by ring
  rw [e2]
  exact Ideal.add_mem _ (hεN _ hw) hy

theorem CompletionSetting.ringKrullDim_eq (h : CompletionSetting w i j ι z) [IsNoetherianRing R] [IsLocalRing S] [IsNoetherianRing S]
    (hdim : ringKrullDim R = m) (hjz : parameterIdeal ι z = maximalIdeal S)
    (_hsmall : ∀ N : ℕ, ∃ ε : ℝ≥0, 0 < ε ∧ ∀ s : S, w (j s) < ε → s ∈ parameterIdeal ι z ^ N)
    (hdec : ∀ (N : ℕ) (s : S), ∃ r : R, s - ι r ∈ parameterIdeal ι z ^ N) : ringKrullDim S = m := by
  classical
  apply le_antisymm
  · calc ringKrullDim S ≤ (maximalIdeal S).spanFinrank := ringKrullDim_le_spanFinrank_maximalIdeal S
      _ ≤ m := by
        rw [← hjz]
        exact_mod_cast (spanFinrank_parameterIdeal_le (ι := ι) (z := z))
  · obtain ⟨s, hsmin, hscard⟩ := Ideal.exists_finset_card_eq_height_of_isNoetherianRing (maximalIdeal S)
    rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, ← hscard]
    have hsle : Ideal.span (s : Set S) ≤ maximalIdeal S := hsmin.1.2
    obtain ⟨c, hc⟩ : ∃ c, maximalIdeal S ^ c ≤ Ideal.span (s : Set S) := by
      apply Ideal.exists_pow_le_of_le_radical_of_fg _ (IsNoetherian.noetherian _)
      rw [Ideal.radical_eq_sInf]
      exact le_sInf fun Q ⟨hsQ, hQ⟩ => hsmin.2 ⟨hQ, hsQ⟩ (le_maximalIdeal hQ.ne_top)
    choose rr hrr using hdec (c + 1)
    set T : Finset R := s.image rr with hT_def
    have hTmax : Ideal.span (T : Set R) ≤ maximalIdeal R := by
      rw [Ideal.span_le]
      intro x hx
      rw [hT_def, Finset.coe_image] at hx
      obtain ⟨g, hg, rfl⟩ := hx
      have hgS : g ∈ maximalIdeal S := hsle (Ideal.subset_span hg)
      have h1 : ι (rr g) ∈ maximalIdeal S := by
        have e : ι (rr g) = g - (g - ι (rr g)) := by ring
        rw [e]; refine Ideal.sub_mem _ hgS ?_
        rw [← hjz]; exact Ideal.pow_le_self (Nat.succ_ne_zero c) (hrr g)
      rw [h.mem_maximalIdeal_iff_valuation_lt_one, h.comp] at h1
      exact (h.max _).2 h1
    have hpow : maximalIdeal R ^ c ≤ Ideal.span (T : Set R) := by
      apply Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
        (maximalIdeal_le_jacobson ⊥)
      intro x hx
      have hxS : ι x ∈ Ideal.span (s : Set S) := by
        apply hc
        rw [← hjz, ← map_span_eq_parameterIdeal, ← Ideal.map_pow, h.span]
        exact Ideal.mem_map_of_mem _ hx
      obtain ⟨n, f, g, hfg⟩ := Submodule.mem_span_set'.1 hxS
      choose b hb using fun k => hdec (c + 1) (f k)
      set y := ∑ k, b k * rr (g k) with hy_def
      have hy : y ∈ Ideal.span (T : Set R) := Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _
        (Ideal.subset_span (by rw [hT_def, Finset.coe_image]; exact ⟨_, (g k).2, rfl⟩))
      have hxy : ι (x - y) ∈ parameterIdeal ι z ^ (c + 1) := by
        have e : ι (x - y) = ∑ k, (f k * ((g k : S) - ι (rr (g k))) + (f k - ι (b k)) * ι (rr (g k))) := by
          rw [map_sub, ← hfg, hy_def, map_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [map_mul, smul_eq_mul]; ring
        rw [e]
        exact Ideal.sum_mem _ fun k _ =>
          Ideal.add_mem _ (Ideal.mul_mem_left _ _ (hrr _)) (Ideal.mul_mem_right _ _ (hb k))
      have hxy' := h.mem_span_pow_of_map_mem_parameterIdeal_pow hdec (c + 1) _ hxy
      rw [h.span] at hxy'
      have e2 : x = y + (x - y) := by ring
      rw [e2]
      refine Submodule.add_mem_sup hy ?_
      rw [Ideal.smul_eq_mul, ← pow_succ']
      exact hxy'
    have hmin : maximalIdeal R ∈ (Ideal.span (T : Set R)).minimalPrimes :=
      mem_minimalPrimes_of_pow_le hTmax hpow
    have hh := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmin
    have hT : T.card ≤ s.card := Finset.card_image_le
    rw [← hdim, ← IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
    exact WithBot.coe_le_coe.2 (hh.trans (by exact_mod_cast hT))

theorem CompletionSetting.isRegularLocalRing (h : CompletionSetting w i j ι z) [IsNoetherianRing R] [IsLocalRing S] [IsNoetherianRing S]
    (hdim : ringKrullDim R = m) (hjz : parameterIdeal ι z = maximalIdeal S)
    (hsmall : ∀ N : ℕ, ∃ ε : ℝ≥0, 0 < ε ∧ ∀ s : S, w (j s) < ε → s ∈ parameterIdeal ι z ^ N)
    (hdec : ∀ (N : ℕ) (s : S), ∃ r : R, s - ι r ∈ parameterIdeal ι z ^ N) : IsRegularLocalRing S := by
  have hd := h.ringKrullDim_eq hdim hjz hsmall hdec
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [hd, ← hjz]
  exact_mod_cast (spanFinrank_parameterIdeal_le (ι := ι) (z := z))

end

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.CompletionRegularity
