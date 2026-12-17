import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisPropositions
open IsLocalRing

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents

universe u

section
variable {p : ℕ} {R : Type*} [CommRing R]

theorem pMonomial_append {d m : ℕ} (u : Fin d → R) (W : Fin m → R) (A : Fin d → Fin p) (B : Fin m → Fin p) :
    pMonomial p (Fin.append u W) (Fin.append A B) = pMonomial p u A * pMonomial p W B := by
  simp [pMonomial, Fin.prod_univ_add]

theorem pMonomial_mem_span_range_of_exists_ne_zero {d : ℕ} (u : Fin d → R) (A : Fin d → Fin p) (hA : ∃ i, (A i : ℕ) ≠ 0) :
    pMonomial p u A ∈ Ideal.span (Set.range u) := by
  obtain ⟨i, hi⟩ := hA
  unfold pMonomial
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  exact Ideal.mul_mem_right _ _
    (Ideal.pow_mem_of_mem _ (Ideal.subset_span (Set.mem_range_self i)) _ (Nat.pos_of_ne_zero hi))

end

theorem exists_le_isRegularLocalRing_localization_maximalIdeal_iff {p : ℕ} [hp : Fact p.Prime] (k F : Type u) [Field k] [Field F] [Algebra k F] {d m : ℕ}
    (A' S R : Subalgebra k F) (u : Fin d → S) (W : Fin m → S) (hfg : A'.FG)
    (hmem : ∀ i, ((Fin.append u W i : S) : F) ∈ A')
    (hsp : PSpansWithin p (A' : Set F) (fun i => ((Fin.append u W i : S) : F))) (hAS : A' ≤ S)
    [hS : IsRegularLocalRing S] (hu : Ideal.span (Set.range u) = maximalIdeal S)
    (hdim : ringKrullDim S = d) (hW : IsPIndependent p (residue S ∘ W))
    (hR : ∀ x : F, x ∈ R ↔ ∃ a ∈ A', ∃ b : S, (b : F) ∈ A' ∧ IsUnit b ∧ x = a / b) :
    ∃ (hRS : R ≤ S) (_ : IsRegularLocalRing R), ringKrullDim R = d ∧
      (∀ x : R, x ∈ maximalIdeal R ↔ Subalgebra.inclusion hRS x ∈ maximalIdeal S) ∧
      (∀ x : R, x ∈ maximalIdeal R ↔ ∃ c : Fin d → R, (x : F) = ∑ i, (c i : F) * (u i : F)) ∧
      (∀ x ∈ R, (x = 0 ∨ x⁻¹ ∉ R) ↔ ∃ c : Fin d → F, (∀ i, c i ∈ R) ∧ x = ∑ i, c i * (u i : F)) ∧
      PSpansWithin p (R : Set F) (fun i => ((Fin.append u W i : S) : F)) := by
  classical
  have hunit_ne : ∀ b : S, IsUnit b → (b : F) ≠ 0 := by
    intro b hb h0
    exact hb.ne_zero (Subtype.ext h0)
  have hinv : ∀ b : S, IsUnit b → ((b : F))⁻¹ ∈ S := by
    intro b hb
    obtain ⟨c, hc⟩ := hb.exists_right_inv
    have : (b : F) * (c : F) = 1 := by simpa using congrArg Subtype.val hc
    rw [inv_eq_of_mul_eq_one_right this]; exact c.2
  have hRS : R ≤ S := by
    intro x hx
    obtain ⟨a, ha, b, -, hb, rfl⟩ := (hR x).1 hx
    rw [div_eq_mul_inv]; exact S.mul_mem (hAS ha) (hinv b hb)
  have hAR : A' ≤ R := fun a ha => (hR a).2 ⟨a, ha, 1, by simp [A'.one_mem], isUnit_one, by simp⟩
  have hRinv : ∀ x ∈ R, ∀ hxS : x ∈ S, IsUnit (⟨x, hxS⟩ : S) → x⁻¹ ∈ R := by
    intro x hx hxS hu'
    obtain ⟨a, ha, b, hbA, hb, rfl⟩ := (hR x).1 hx
    have haS : IsUnit (⟨a, hAS ha⟩ : S) := by
      have : (⟨a, hAS ha⟩ : S) = ⟨a / b, hxS⟩ * b :=
        Subtype.ext (by simp [div_mul_cancel₀ _ (hunit_ne b hb)])
      rw [this]; exact hu'.mul hb
    rw [inv_div]
    exact (hR _).2 ⟨b, hbA, ⟨a, hAS ha⟩, ha, haS, rfl⟩
  have hunitR : ∀ x : R, IsUnit x ↔ IsUnit (Subalgebra.inclusion hRS x) := by
    intro x
    refine ⟨fun h => h.map _, fun h => ?_⟩
    have hxi := hRinv x.1 x.2 (hRS x.2) h
    have hx0 : (x : F) ≠ 0 := by
      intro h0; apply h.ne_zero; exact Subtype.ext (by simpa using h0)
    exact IsUnit.of_mul_eq_one (a := x) ⟨_, hxi⟩ (Subtype.ext (by simp [mul_inv_cancel₀ hx0]))
  haveI hRloc : IsLocalRing R := IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x => by
    rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (Subalgebra.inclusion hRS x) with h | h
    · exact Or.inl ((hunitR x).2 h)
    · exact Or.inr ((hunitR _).2 (by simpa using h))
  have hmR : ∀ x : R, x ∈ maximalIdeal R ↔ Subalgebra.inclusion hRS x ∈ maximalIdeal S := by
    intro x; simp only [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, hunitR]
  haveI : IsNoetherianRing A' := by
    haveI := (Subalgebra.fg_iff_finiteType A').1 hfg
    exact Algebra.FiniteType.isNoetherianRing k A'
  letI : Algebra A' R := (Subalgebra.inclusion hAR).toRingHom.toAlgebra
  let q : Ideal A' := (maximalIdeal S).comap (Subalgebra.inclusion hAS).toRingHom
  haveI : q.IsPrime := Ideal.comap_isPrime _ _
  haveI : IsLocalization q.primeCompl R := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨y, hy⟩
      apply (hunitR _).2
      have : Subalgebra.inclusion hRS (algebraMap A' R y) = Subalgebra.inclusion hAS y := Subtype.ext rfl
      rw [this]
      by_contra h
      exact hy ((IsLocalRing.mem_maximalIdeal _).2 h)
    · intro z
      obtain ⟨a, ha, b, hbA, hb, hz⟩ := (hR z.1).1 z.2
      refine ⟨⟨⟨a, ha⟩, ⟨⟨b, hbA⟩, ?_⟩⟩, ?_⟩
      · intro hq
        exact (IsLocalRing.mem_maximalIdeal _).1 hq (by convert hb using 1; exact Subtype.ext rfl)
      · apply Subtype.ext
        change (z : F) * b = a
        rw [hz, div_mul_cancel₀ _ (hunit_ne b hb)]
    · intro x y h
      refine ⟨1, ?_⟩
      simp only [OneMemClass.coe_one, one_mul]
      exact Subtype.ext (congrArg (fun z : R => (z : F)) h)
  haveI : IsNoetherianRing R := IsLocalization.isNoetherianRing q.primeCompl R inferInstance
  have hspR : PSpansWithin p (R : Set F) (fun i => ((Fin.append u W i : S) : F)) := by
    intro x hx
    obtain ⟨a, ha, b, hbA, hb, rfl⟩ := (hR x).1 hx
    obtain ⟨c, hcA, hc⟩ := hsp (a * (b : F) ^ (p - 1)) (A'.mul_mem ha (A'.pow_mem hbA _))
    refine ⟨fun I => c I / b, fun I => (hR _).2 ⟨c I, hcA I, b, hbA, hb, rfl⟩, ?_⟩
    have hb0 := hunit_ne b hb
    have h1 : ∑ I, pMonomial p (fun i => ((Fin.append u W i : S) : F)) I * (c I / b) ^ p
        = (a * (b : F) ^ (p - 1)) / (b : F) ^ p := by
      rw [hc, Finset.sum_div]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [div_pow, mul_div_assoc]
    have hpow : (b : F) ^ p = (b : F) ^ (p - 1) * b := by
      rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le]
    rw [h1, hpow]
    field_simp
  let uR : Fin d → R := fun i => ⟨(u i : F), hAR (by simpa using hmem (Fin.castAdd m i))⟩
  let WR : Fin m → R := fun j => ⟨(W j : F), hAR (by simpa using hmem (Fin.natAdd d j))⟩
  have huS : ∀ i, Subalgebra.inclusion hRS (uR i) = u i := fun i => Subtype.ext rfl
  have hInclusionW : ∀ j, Subalgebra.inclusion hRS (WR j) = W j := fun j => Subtype.ext rfl
  have htR : ∀ i, ((Fin.append uR WR i : R) : F) = ((Fin.append u W i : S) : F) := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [uR, WR]
  have huM : Ideal.span (Set.range uR) ≤ maximalIdeal R := by
    rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, hmR, huS, ← hu]; exact Ideal.subset_span ⟨i, rfl⟩
  have key : maximalIdeal R ≤ Ideal.span (Set.range uR) ⊔ maximalIdeal R • maximalIdeal R := by
    intro x hx
    obtain ⟨a, haR, hxa⟩ := hspR x.1 x.2
    let aR : (Fin (d + m) → Fin p) → R := fun I => ⟨a I, haR I⟩
    have hx1 : x = ∑ I, pMonomial p (Fin.append uR WR) I * aR I ^ p := by
      apply Subtype.ext
      simp only [hxa, aR, pMonomial, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul,
        SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow, htR]
    let g : (Fin d → Fin p) → R := fun A => ∑ B, pMonomial p uR A * pMonomial p WR B * aR (Fin.append A B) ^ p
    have hx2 : x = ∑ A, g A := by
      rw [hx1, ← (Fin.appendEquiv d m).sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun B _ => ?_
      simp [Fin.appendEquiv, pMonomial_append, g]
    let zeroIndex : Fin d → Fin p := fun _ => ⟨0, hp.out.pos⟩
    have hrest : ∑ A ∈ Finset.univ.erase zeroIndex, g A ∈ Ideal.span (Set.range uR) := by
      refine Ideal.sum_mem _ fun A hA => Ideal.sum_mem _ fun B _ => ?_
      rw [mul_assoc]; apply Ideal.mul_mem_right
      apply pMonomial_mem_span_range_of_exists_ne_zero
      obtain ⟨i, hi⟩ : ∃ i, A i ≠ zeroIndex i := by
        by_contra h; push_neg at h; exact (Finset.mem_erase.1 hA).1 (funext h)
      exact ⟨i, fun h => hi (Fin.ext h)⟩
    have hsplit : x = g zeroIndex + ∑ A ∈ Finset.univ.erase zeroIndex, g A := by
      rw [hx2, Finset.add_sum_erase _ _ (Finset.mem_univ zeroIndex)]
    have hpu : pMonomial p uR zeroIndex = 1 := by simp [pMonomial, zeroIndex]
    have hg0 : g zeroIndex ∈ maximalIdeal R := by
      have : g zeroIndex = x - ∑ A ∈ Finset.univ.erase zeroIndex, g A := eq_sub_of_add_eq hsplit.symm
      rw [this]; exact Ideal.sub_mem _ hx (huM hrest)
    have hcomp : ∀ B, aR (Fin.append zeroIndex B) ∈ maximalIdeal R := by
      have h0 : residue S (Subalgebra.inclusion hRS (g zeroIndex)) = 0 :=
        (residue_eq_zero_iff _).2 ((hmR _).1 hg0)
      have h1 : ∑ B, pMonomial p (residue S ∘ W) B *
          (residue S (Subalgebra.inclusion hRS (aR (Fin.append zeroIndex B)))) ^ p = 0 := by
        rw [← h0]
        simp only [g, hpu, one_mul, map_sum, map_mul, map_pow]
        refine Finset.sum_congr rfl fun B _ => ?_
        congr 1
        simp [pMonomial, map_prod, map_pow, hInclusionW]
      intro B
      have := hW _ h1 B
      rw [hmR, ← residue_eq_zero_iff]; exact this
    have hg0' : g zeroIndex ∈ maximalIdeal R • maximalIdeal R := by
      rw [Ideal.smul_eq_mul]
      simp only [g, hpu, one_mul]
      refine Ideal.sum_mem _ fun B _ => Ideal.mul_mem_left _ _ ?_
      have hpw : ∀ z : R, z ^ p = z ^ (p - 1) * z := fun z => by
        rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le]
      rw [hpw]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_of_mem _ (hcomp B) _
        (by have := hp.out.two_le; omega)) (hcomp B)
    rw [hsplit]
    exact Submodule.add_mem _ (Submodule.mem_sup_right hg0') (Submodule.mem_sup_left hrest)
  have hmeq : maximalIdeal R = Ideal.span (Set.range uR) :=
    le_antisymm (Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
      (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge key) huM
  have hsf : (maximalIdeal R).spanFinrank ≤ d := by
    rw [hmeq]
    refine (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range uR)).trans ?_
    have hr : Set.range uR = ↑(Finset.univ.image uR) := by simp
    rw [hr, Set.ncard_coe_finset]
    exact Finset.card_image_le.trans (by simp)
  letI : Algebra R S := (Subalgebra.inclusion hRS).toRingHom.toAlgebra
  haveI : (maximalIdeal S).LiesOver (maximalIdeal R) := ⟨by ext x; exact hmR x⟩
  have hmap : (maximalIdeal R).map (algebraMap R S) = maximalIdeal S := by
    rw [hmeq, Ideal.map_span, ← Set.range_comp, ← hu]
    rfl
  have hh := Ideal.height_le_height_add_of_liesOver (maximalIdeal R) (maximalIdeal S)
  have hbot : (maximalIdeal S).map (Ideal.Quotient.mk ((maximalIdeal R).map (algebraMap R S))) = ⊥ := by
    rw [Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker, hmap]
  rw [hbot] at hh
  haveI : Nontrivial (S ⧸ (maximalIdeal R).map (algebraMap R S)) :=
    Ideal.Quotient.nontrivial_iff.2 (by rw [hmap]; exact Ideal.IsPrime.ne_top')
  have h0 : (⊥ : Ideal (S ⧸ (maximalIdeal R).map (algebraMap R S))).height = 0 :=
    le_antisymm (by simpa [Submodule.spanFinrank_bot] using
      Ideal.height_le_spanFinrank (⊥ : Ideal (S ⧸ (maximalIdeal R).map (algebraMap R S))) bot_ne_top)
      bot_le
  rw [h0, add_zero] at hh
  have hdR : (d : WithBot ℕ∞) ≤ ringKrullDim R := by
    rw [← hdim, ← IsLocalRing.maximalIdeal_height_eq_ringKrullDim,
      ← IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
    exact WithBot.coe_le_coe.2 hh
  have hRd : ringKrullDim R ≤ d :=
    (ringKrullDim_le_spanFinrank_maximalIdeal R).trans (by exact_mod_cast hsf)
  have hdimR : ringKrullDim R = d := le_antisymm hRd hdR
  have hspan : ∀ x : R, x ∈ maximalIdeal R ↔ ∃ c : Fin d → R, (x : F) = ∑ i, (c i : F) * (u i : F) := by
    intro x
    rw [hmeq, Ideal.span, Submodule.mem_span_range_iff_exists_fun]
    constructor
    · rintro ⟨c, hc⟩
      refine ⟨c, ?_⟩
      rw [← hc]
      simp only [AddSubmonoidClass.coe_finsetSum, smul_eq_mul, MulMemClass.coe_mul]
      rfl
    · rintro ⟨c, hc⟩
      refine ⟨c, Subtype.ext ?_⟩
      simp only [AddSubmonoidClass.coe_finsetSum, smul_eq_mul, MulMemClass.coe_mul, hc]
      rfl
  refine ⟨hRS, IsRegularLocalRing.of_spanFinrank_maximalIdeal_le R (by rw [hdimR]; exact_mod_cast hsf),
    hdimR, hmR, hspan, ?_, hspR⟩
  intro x hx
  have hmemM : (x = 0 ∨ x⁻¹ ∉ R) ↔ (⟨x, hx⟩ : R) ∈ maximalIdeal R := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    constructor
    · rintro (h0 | hi) hu'
      · subst h0; exact hu'.ne_zero (Subtype.ext rfl)
      · obtain ⟨y, hy⟩ := hu'.exists_right_inv
        have hxy : x * (y : F) = 1 := by simpa using congrArg Subtype.val hy
        exact hi (eq_inv_of_mul_eq_one_right hxy ▸ y.2)
    · intro hnu
      by_contra h; push_neg at h
      exact hnu (IsUnit.of_mul_eq_one (a := (⟨x, hx⟩ : R)) ⟨x⁻¹, h.2⟩ (Subtype.ext (by simp [mul_inv_cancel₀ h.1])))
  rw [hmemM, hmeq, Ideal.span, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun i => c i, fun i => (c i).2, ?_⟩
    have := congrArg Subtype.val hc
    simp only [AddSubmonoidClass.coe_finsetSum, smul_eq_mul, MulMemClass.coe_mul] at this
    rw [← this]
  · rintro ⟨c, hcR, hcx⟩
    refine ⟨fun i => ⟨c i, hcR i⟩, Subtype.ext ?_⟩
    simp only [AddSubmonoidClass.coe_finsetSum, smul_eq_mul, MulMemClass.coe_mul, hcx]
    rfl

theorem isRegularLocalRing_localization_and_pSpansWithin {p : ℕ} [hp : Fact p.Prime] (k F : Type u) [Field k] [Field F] [Algebra k F] {d m : ℕ}
    (A' S R : Subalgebra k F) (u : Fin d → S) (W : Fin m → S) (hfg : A'.FG)
    (hmem : ∀ i, ((Fin.append u W i : S) : F) ∈ A')
    (hsp : PSpansWithin p (A' : Set F) (fun i => ((Fin.append u W i : S) : F))) (hAS : A' ≤ S)
    [hS : IsRegularLocalRing S] (hu : Ideal.span (Set.range u) = maximalIdeal S)
    (hdim : ringKrullDim S = d) (hW : IsPIndependent p (residue S ∘ W))
    (hR : ∀ x : F, x ∈ R ↔ ∃ a ∈ A', ∃ b : S, (b : F) ∈ A' ∧ IsUnit b ∧ x = a / b) :
    IsRegularLocalRing R ∧ ringKrullDim R = d ∧
      (∀ x ∈ R, (x = 0 ∨ x⁻¹ ∉ R) ↔ ∃ c : Fin d → F, (∀ i, c i ∈ R) ∧ x = ∑ i, c i * (u i : F)) ∧
      PSpansWithin p (R : Set F) (fun i => ((Fin.append u W i : S) : F)) := by
  obtain ⟨-, hreg, h1, -, -, h4, h5⟩ := exists_le_isRegularLocalRing_localization_maximalIdeal_iff k F A' S R u W hfg hmem hsp hAS hu hdim hW hR
  exact ⟨hreg, h1, h4, h5⟩

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents
