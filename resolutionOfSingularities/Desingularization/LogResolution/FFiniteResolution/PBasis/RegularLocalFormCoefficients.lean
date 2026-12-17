import Desingularization.LogResolution.FFiniteResolution.PBasis.RegularLocalizationPSpan
open IsLocalRing MvPolynomial

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents

universe u

def RegularLocalFormCoeffMemMaximalIdeal : Prop :=
  ∀ (S : Type u) [CommRing S] [IsRegularLocalRing S] {d : ℕ} (u : Fin d → S),
    Ideal.span (Set.range u) = maximalIdeal S → ringKrullDim S = d →
    ∀ (j : ℕ) (G : MvPolynomial (Fin d) S), G.IsHomogeneous j →
      eval u G ∈ maximalIdeal S ^ (j + 1) → ∀ α, G.coeff α ∈ maximalIdeal S

section
variable {A : Type*} [CommRing A] {d : ℕ}

theorem exists_isHomogeneous_eval_eq_of_mem_span_pow (u : Fin d → A) (j : ℕ) (r : A)
    (hr : r ∈ Ideal.span (Set.range u) ^ j) :
    ∃ G : MvPolynomial (Fin d) A, G.IsHomogeneous j ∧ eval u G = r := by
  induction j generalizing r with
  | zero => exact ⟨C r, isHomogeneous_C _ _, by simp⟩
  | succ j ih =>
    rw [pow_succ'] at hr
    refine Submodule.mul_induction_on hr ?_ ?_
    · intro y hy z hz
      obtain ⟨G, hG, rfl⟩ := ih z hz
      rw [Ideal.span, Submodule.mem_span_range_iff_exists_fun] at hy
      obtain ⟨c, rfl⟩ := hy
      refine ⟨(∑ i, C (c i) * X i) * G, ?_, by simp [Finset.sum_mul]⟩
      have h1 : (∑ i, C (c i) * X i : MvPolynomial (Fin d) A).IsHomogeneous 1 :=
        IsHomogeneous.sum _ _ _ fun i _ => by
          simpa using (isHomogeneous_C (Fin d) (c i)).mul (isHomogeneous_X A i)
      simpa [add_comm] using h1.mul hG
    · rintro x y ⟨F, hF, rfl⟩ ⟨G, hG, rfl⟩
      exact ⟨F + G, hF.add hG, by simp⟩

theorem eval_mem_mul_span_pow_of_isHomogeneous (u : Fin d → A) (I : Ideal A) (j : ℕ)
    (G : MvPolynomial (Fin d) A) (hG : G.IsHomogeneous j) (hc : ∀ α, G.coeff α ∈ I) :
    eval u G ∈ I * Ideal.span (Set.range u) ^ j := by
  classical
  rw [eval_eq]
  refine Ideal.sum_mem _ fun α hα => Ideal.mul_mem_mul (hc α) ?_
  have hdeg : ∑ i ∈ α.support, α i = j := by
    have := hG (mem_support_iff.1 hα)
    rw [← this, Finsupp.weight_apply, Finsupp.sum]
    simp
  rw [← hdeg, ← Finset.prod_pow_eq_pow_sum]
  exact Ideal.prod_mem_prod fun i _ =>
    Ideal.pow_mem_pow (I := Ideal.span (Set.range u)) (Ideal.subset_span (Set.mem_range_self i)) (α i)

theorem mem_span_singleton_of_forall_sub_mul_mem_maximalIdeal_pow {T : Type*} [CommRing T] [IsNoetherianRing T] [IsLocalRing T] (a b : T)
    (h : ∀ N : ℕ, ∃ r, a - b * r ∈ maximalIdeal T ^ N) : a ∈ Ideal.span {b} := by
  by_cases hJ : Ideal.span {b} = ⊤
  · rw [hJ]; exact Submodule.mem_top
  have hK := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (R := T) (M := T ⧸ Ideal.span {b})
    (I := maximalIdeal T) Ideal.IsPrime.ne_top'
  have hin : Ideal.Quotient.mk (Ideal.span {b}) a ∈
      (⨅ i : ℕ, maximalIdeal T ^ i • ⊤ : Submodule T (T ⧸ Ideal.span {b})) := by
    refine Submodule.mem_iInf _ |>.2 fun N => ?_
    obtain ⟨r, hr⟩ := h N
    have : Ideal.Quotient.mk (Ideal.span {b}) a = (a - b * r) • (1 : T ⧸ Ideal.span {b}) := by
      rw [Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq, map_sub, map_mul,
        Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self b), zero_mul, sub_zero]
    rw [this]
    exact Submodule.smul_mem_smul hr Submodule.mem_top
  rw [hK, Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at hin
  exact hin

end

theorem localization_mem_iff_mem_adjoin_and_mem {p : ℕ} [hp : Fact p.Prime] (hgr : RegularLocalFormCoeffMemMaximalIdeal.{u}) (k F : Type u) [Field k] [Field F]
    [Algebra k F] {d m : ℕ}
    (A' S R : Subalgebra k F) (u : Fin d → S) (W : Fin m → S) (hfg : A'.FG)
    (hmem : ∀ i, ((Fin.append u W i : S) : F) ∈ A')
    (hsp : PSpansWithin p (A' : Set F) (fun i => ((Fin.append u W i : S) : F))) (hAS : A' ≤ S)
    [hS : IsRegularLocalRing S] (hu : Ideal.span (Set.range u) = maximalIdeal S)
    (hdim : ringKrullDim S = d) (hW : IsPIndependent p (residue S ∘ W))
    (hR : ∀ x : F, x ∈ R ↔ ∃ a ∈ A', ∃ b : S, (b : F) ∈ A' ∧ IsUnit b ∧ x = a / b)
    (hsurj : ∀ s : S, ∃ r : S, (r : F) ∈ R ∧ s - r ∈ maximalIdeal S) :
    ∀ x : F, x ∈ R ↔ x ∈ IntermediateField.adjoin k (A' : Set F) ∧ x ∈ S := by
  classical
  obtain ⟨hRS, hreg, -, hmR, hspan, -, -⟩ :=
    exists_le_isRegularLocalRing_localization_maximalIdeal_iff (p := p) k F A' S R u W hfg hmem hsp hAS hu hdim hW hR
  let φ : R →+* S := (Subalgebra.inclusion hRS).toRingHom
  have hAR : A' ≤ R := fun a ha => (hR a).2 ⟨a, ha, 1, by simp [A'.one_mem], isUnit_one, by simp⟩
  let uR : Fin d → R := fun i => ⟨(u i : F), hAR (by simpa using hmem (Fin.castAdd m i))⟩
  have hmeq : maximalIdeal R = Ideal.span (Set.range uR) := by
    ext x
    rw [hspan, Ideal.span, Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨c, Subtype.ext ?_⟩
      simp only [AddSubmonoidClass.coe_finsetSum, smul_eq_mul, MulMemClass.coe_mul, hc]
      rfl
    · rintro ⟨c, hc⟩
      refine ⟨c, ?_⟩
      rw [← hc]
      simp only [AddSubmonoidClass.coe_finsetSum, smul_eq_mul, MulMemClass.coe_mul]
      rfl
  have hφu : φ ∘ uR = u := funext fun i => Subtype.ext rfl
  have hpow : ∀ N, ∀ r : R, φ r ∈ maximalIdeal S ^ N → r ∈ maximalIdeal R ^ N := by
    intro N
    induction N with
    | zero => intro r _; simp
    | succ j ih =>
      intro r hr
      have hrj : r ∈ maximalIdeal R ^ j := ih r (Ideal.pow_le_pow_right (Nat.le_succ j) hr)
      rw [hmeq] at hrj
      obtain ⟨G, hG, rfl⟩ := exists_isHomogeneous_eval_eq_of_mem_span_pow uR j r hrj
      have hev : φ (eval uR G) = eval u (G.map φ) := by
        rw [eval_map, ← hφu, eval, coe_eval₂Hom, eval₂_comp_left, RingHom.comp_id]
      have hc := hgr S u hu hdim j (G.map φ) (hG.map φ) (hev ▸ hr)
      have hcR : ∀ α, G.coeff α ∈ maximalIdeal R := fun α => by
        rw [hmR]; have := hc α; rwa [coeff_map] at this
      have := eval_mem_mul_span_pow_of_isHomogeneous uR (maximalIdeal R) j G hG hcR
      rwa [← hmeq, ← pow_succ'] at this
  have hmap : (maximalIdeal R).map φ = maximalIdeal S := by
    rw [hmeq, Ideal.map_span, ← Set.range_comp, hφu, hu]
  have h1 : ∀ s : S, ∃ r : R, s - φ r ∈ maximalIdeal S := fun s => by
    obtain ⟨r, hr, hsr⟩ := hsurj s
    exact ⟨⟨r, hr⟩, by convert hsr using 2; exact Subtype.ext rfl⟩
  have hsurjN : ∀ N, ∀ s : S, ∃ r : R, s - φ r ∈ maximalIdeal S ^ N := by
    intro N
    induction N with
    | zero => intro s; exact ⟨0, by simp⟩
    | succ N ih =>
      intro s
      obtain ⟨r, hr⟩ := ih s
      have hmem2 : s - φ r ∈ (maximalIdeal R ^ N).map φ := by rwa [Ideal.map_pow, hmap]
      have claim : ∀ e ∈ (maximalIdeal R ^ N).map φ,
          ∃ y ∈ maximalIdeal R ^ N, e - φ y ∈ maximalIdeal S ^ (N + 1) := by
        intro e he
        refine Submodule.span_induction
          (p := fun e _ => ∃ y ∈ maximalIdeal R ^ N, e - φ y ∈ maximalIdeal S ^ (N + 1)) ?_ ?_ ?_ ?_ he
        · rintro _ ⟨y, hy, rfl⟩; exact ⟨y, hy, by simp⟩
        · exact ⟨0, zero_mem _, by simp⟩
        · rintro a b _ _ ⟨y, hy, h⟩ ⟨z, hz, h'⟩
          refine ⟨y + z, add_mem hy hz, ?_⟩
          rw [map_add]; convert add_mem h h' using 1; ring
        · rintro c a _ ⟨y, hy, h⟩
          obtain ⟨c0, hc0⟩ := h1 c
          refine ⟨c0 * y, Ideal.mul_mem_left _ _ hy, ?_⟩
          have : c • a - φ (c0 * y) = c * (a - φ y) + (c - φ c0) * φ y := by
            rw [smul_eq_mul, map_mul]; ring
          rw [this]
          refine add_mem (Ideal.mul_mem_left _ _ h) ?_
          rw [pow_succ']
          exact Ideal.mul_mem_mul hc0 (by rw [← hmap, ← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ hy)
      obtain ⟨y, -, hy⟩ := claim _ hmem2
      exact ⟨r + y, by rw [map_add]; convert hy using 1; ring⟩
  intro x
  constructor
  · intro hx
    obtain ⟨a, ha, b, hbA, -, rfl⟩ := (hR x).1 hx
    exact ⟨div_mem (IntermediateField.subset_adjoin _ _ ha) (IntermediateField.subset_adjoin _ _ hbA),
      hRS hx⟩
  · rintro ⟨hxL, hxS⟩
    rw [IntermediateField.mem_adjoin_iff_div] at hxL
    obtain ⟨a, ha, b, hb, rfl⟩ := hxL
    rw [Algebra.adjoin_eq] at ha hb
    by_cases hb0 : b = 0
    · rw [hb0, div_zero]; exact R.zero_mem
    let aR : R := ⟨a, hAR ha⟩
    let bR : R := ⟨b, hAR hb⟩
    let xS : S := ⟨a / b, hxS⟩
    have hab : φ aR = φ bR * xS := Subtype.ext (by
      change a = b * (a / b); rw [mul_div_cancel₀ _ hb0])
    have hmemJ : aR ∈ Ideal.span {bR} := by
      refine mem_span_singleton_of_forall_sub_mul_mem_maximalIdeal_pow aR bR fun N => ?_
      obtain ⟨r, hr⟩ := hsurjN N xS
      refine ⟨r, hpow N _ ?_⟩
      rw [map_sub, map_mul, hab, ← mul_sub]
      exact Ideal.mul_mem_left _ _ hr
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hmemJ
    have hc' : (c : F) * b = a := by simpa [aR, bR] using congrArg Subtype.val hc
    rw [← hc', mul_div_cancel_right₀ _ hb0]
    exact c.2

theorem regularLocalizationOfPBasisSubalgebra_of_regularLocalFormCoeff {p : ℕ} [Fact p.Prime] (hgr : RegularLocalFormCoeffMemMaximalIdeal.{u}) : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.RegularLocalizationOfPBasisSubalgebra.{u} p := by
  intro k F _ _ _ _ _ d m A' S R u W _ hfg _ hmem hsp hAS hS hu hdim hW hR
  exact ⟨isRegularLocalRing_localization_and_pSpansWithin k F A' S R u W hfg hmem hsp hAS hu hdim hW hR,
    fun hsurj _ => localization_mem_iff_mem_adjoin_and_mem hgr k F A' S R u W hfg hmem hsp hAS hu hdim hW hR hsurj⟩

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents
