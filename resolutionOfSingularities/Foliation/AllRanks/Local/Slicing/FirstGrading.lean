import Foliation.AllRanks.Local.Slicing.Statements

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Statement.RationalCharts

section Gen

variable {E : Type*} [Field E]

theorem laurentMonomial_zero' {ι : Type*} [Fintype ι] (z : ι → E) : laurentMonomial z 0 = 1 := by
  simp [laurentMonomial]

theorem laurentMonomial_ne_zero {ι : Type*} [Fintype ι] {z : ι → E} (hz : ∀ b, z b ≠ 0) (c : ι → ℤ) : laurentMonomial z c ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun b _ => zpow_ne_zero _ (hz b)

theorem laurentMonomial_add {ι : Type*} [Fintype ι] {z : ι → E} (hz : ∀ b, z b ≠ 0) (c d : ι → ℤ) :
    laurentMonomial z (c + d) = laurentMonomial z c * laurentMonomial z d := by
  simp only [laurentMonomial, Pi.add_apply, zpow_add₀ (hz _), Finset.prod_mul_distrib]

theorem laurentMonomial_neg {ι : Type*} [Fintype ι] (z : ι → E) (c : ι → ℤ) : laurentMonomial z (-c) = (laurentMonomial z c)⁻¹ := by
  simp only [laurentMonomial, Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib]

theorem laurentMonomial_sub {ι : Type*} [Fintype ι] {z : ι → E} (hz : ∀ b, z b ≠ 0) (c d : ι → ℤ) :
    laurentMonomial z (c - d) = laurentMonomial z c / laurentMonomial z d := by
  rw [sub_eq_add_neg, laurentMonomial_add hz, laurentMonomial_neg, div_eq_mul_inv]

theorem laurentMonomial_zsmul {ι : Type*} [Fintype ι] (z : ι → E) (a : ℤ) (c : ι → ℤ) :
    laurentMonomial z (a • c) = laurentMonomial z c ^ a := by
  unfold laurentMonomial
  rw [← Finset.prod_zpow]
  refine Finset.prod_congr rfl fun b _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [mul_comm, zpow_mul]

theorem laurentMonomial_sum {ι κ : Type*} [Fintype ι] {z : ι → E} (hz : ∀ b, z b ≠ 0) (s : Finset κ) (c : κ → ι → ℤ) :
    laurentMonomial z (∑ j ∈ s, c j) = ∏ j ∈ s, laurentMonomial z (c j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [laurentMonomial_zero']
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, laurentMonomial_add hz, ih]

theorem laurentMonomial_mul {ι : Type*} [Fintype ι] (z w : ι → E) (c : ι → ℤ) :
    laurentMonomial (fun b => z b * w b) c = laurentMonomial z c * laurentMonomial w c := by
  simp only [laurentMonomial, mul_zpow, Finset.prod_mul_distrib]

end Gen

theorem ncard_range_le_card {α ι : Type*} [Fintype ι] (f : ι → α) : (Set.range f).ncard ≤ Fintype.card ι := by
  rw [← Set.image_univ]
  refine (Set.ncard_image_le Set.finite_univ).trans ?_
  rw [Set.ncard_univ, Nat.card_eq_fintype_card]

theorem isPartOfRegularSystem_apply_ne_zero {O : Type*} [CommRing O] [IsNoetherianRing O] [IsLocalRing O] {ι : Type*} [Fintype ι]
    (nb : ι → O) (h : CodimOne.Local.Statement.IsPartOfRegularSystem nb) (i : ι) : nb i ≠ 0 := by
  classical
  obtain ⟨e, nl, hspan, hdim⟩ := h
  intro h0
  have hle := ringKrullDim_le_spanFinrank_maximalIdeal O
  set s : Set O := (Set.range nb ∪ Set.range nl) \ {0} with hs
  have hspan' : maximalIdeal O = Submodule.span O s := by
    rw [← hspan, hs]; exact (Submodule.span_sdiff_singleton_zero).symm
  have hfin : s.Finite := ((Set.finite_range nb).union (Set.finite_range nl)).sdiff
  have hcard : s.ncard ≤ (Fintype.card ι - 1) + e := by
    have h1 : s ⊆ (Set.range nb \ {0}) ∪ Set.range nl := by
      intro x hx; rcases hx with ⟨hx | hx, hx0⟩
      · exact Or.inl ⟨hx, hx0⟩
      · exact Or.inr hx
    refine (Set.ncard_le_ncard h1 (((Set.finite_range nb).sdiff).union (Set.finite_range nl))).trans ?_
    refine (Set.ncard_union_le _ _).trans (add_le_add ?_ ?_)
    · have h0mem : (0 : O) ∈ Set.range nb := ⟨i, h0⟩
      rw [Set.ncard_sdiff_singleton_of_mem h0mem]
      exact Nat.sub_le_sub_right (ncard_range_le_card nb) 1
    · simpa using ncard_range_le_card nl
  have hsr : (maximalIdeal O).spanFinrank ≤ (Fintype.card ι - 1) + e := by
    rw [hspan']; exact (Submodule.spanFinrank_span_le_ncard_of_finite hfin).trans hcard
  have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨i⟩
  rw [← hdim] at hle
  have : ((Fintype.card ι + e : ℕ) : WithBot ℕ∞) ≤ (((Fintype.card ι - 1) + e : ℕ) : WithBot ℕ∞) :=
    hle.trans (by exact_mod_cast hsr)
  have := (by exact_mod_cast this : Fintype.card ι + e ≤ (Fintype.card ι - 1) + e)
  omega

variable (k Ω : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem boundary_ne_zero_of_satisfiesConditionsWithoutDensity {n ρ : ℕ} {E : Type u} [Field E] [Algebra k E] {D : UniformizationData k Ω E} (hD : D.IsValidWithoutDensity n ρ)
    (i : Fin D.numBoundary) : D.n i ≠ 0 := by
  obtain ⟨_, _, _, hM⟩ := hD.isWeakKummerData
  obtain ⟨M, hM'⟩ := Ideal.exists_maximal (Statement.RationalCharts.kummerNormalization D.K D.localRing D.n D.rootOrder)
  obtain ⟨hreg, nb, hnb, hb⟩ := hM M hM'
  have := isPartOfRegularSystem_apply_ne_zero nb hb i
  intro h0; apply this
  apply Subtype.ext; simp [hnb i, h0]

theorem homogeneousDerivation_eq_laurentMonomial_smul : HomogeneousDerivationMonomialFactor k Ω := by
  intro n ρ E _ _ D hD al X hX
  have hn : ∀ i, D.n i ≠ 0 := boundary_ne_zero_of_satisfiesConditionsWithoutDensity k Ω hD
  have hw : laurentMonomial D.n al ≠ 0 := laurentMonomial_ne_zero hn al
  refine ⟨(laurentMonomial D.n al)⁻¹ • X, ?_, ?_, ?_⟩
  · rw [smul_smul, mul_inv_cancel₀ hw, one_smul]
  · intro f hf
    obtain ⟨k₀, hk₀, hk⟩ := hX 0 f ⟨f, hf, by simp [laurentMonomial_zero']⟩
    rw [Derivation.smul_apply, smul_eq_mul, hk, zero_add]
    have : (laurentMonomial D.n al)⁻¹ * (k₀ * laurentMonomial D.n al) = k₀ := by field_simp
    rw [this]; exact hk₀
  · intro β
    obtain ⟨k₀, hk₀, hk⟩ := hX β (laurentMonomial D.n β) ⟨1, D.K.one_mem, by simp⟩
    have hb : laurentMonomial D.n β ≠ 0 := laurentMonomial_ne_zero hn β
    rw [Derivation.smul_apply, smul_eq_mul, hk, laurentMonomial_add hn]
    have : (laurentMonomial D.n al)⁻¹ * (k₀ * (laurentMonomial D.n β * laurentMonomial D.n al)) / laurentMonomial D.n β = k₀ := by
      field_simp
    rw [this]; exact hk₀

end Foliation.AllRanks.Local.Slicing
