import Mathlib

open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
namespace TeichmullerSeries

theorem exists_addMonoidHom_extension_of_divisible {U : Type u} [CommGroup U] (hdiv : ∀ (x : U) (n : ℕ), 0 < n → ∃ y, y ^ n = x)
    {A' : Type*} [AddCommGroup A'] (A : AddSubgroup A') (c : A →+ Additive U) :
    ∃ c' : A' →+ Additive U, ∀ a : A, c' a = c a := by
  classical
  let _ : DivisibleBy (Additive U) ℕ := divisibleByOfSMulRightSurj (Additive U) ℕ (fun {n} hn x => by
    obtain ⟨y, hy⟩ := hdiv x.toMul n (Nat.pos_of_ne_zero hn)
    exact ⟨Additive.ofMul y, by change Additive.ofMul (y ^ n) = x; rw [hy]; rfl⟩)
  let _ : DivisibleBy (Additive U) ℤ := AddGroup.divisibleByIntOfDivisibleByNat (Additive U)
  obtain ⟨c', hc'⟩ := (Module.Baer.of_divisible (Additive U)).extension_property_addMonoidHom A.subtype
    Subtype.val_injective c
  exact ⟨c', fun a => DFunLike.congr_fun hc' a⟩

theorem nonempty_algHom_of_isAlgebraic_adjoin_finset {k k' κ : Type u} [Field k] [Field k'] [Field κ] [Algebra k k'] [Algebra k κ] [IsAlgClosed κ]
    (T : Finset k') (hT : Algebra.IsAlgebraic (Algebra.adjoin k (T : Set k')) k')
    (hκ : ∀ n : ℕ, ∃ a : Fin n → κ, AlgebraicIndependent k a) : Nonempty (k' →ₐ[k] κ) := by
  classical
  obtain ⟨u, huT, hu⟩ := exists_isTranscendenceBasis_subset (R := k) (T : Set k')
  have hfin : u.Finite := T.finite_toSet.subset huT
  have : Fintype u := hfin.fintype
  obtain ⟨a, ha⟩ := hκ (Fintype.card u)
  have ha' : AlgebraicIndependent k (a ∘ Fintype.equivFin u) := ha.comp _ (Fintype.equivFin u).injective
  let f : IntermediateField.adjoin k (Set.range ((↑) : u → k')) →ₐ[k] κ :=
    (IntermediateField.val _).comp ((ha'.aevalEquivField).toAlgHom.comp (hu.1.aevalEquivField.symm).toAlgHom)
  have := hu.isAlgebraic_field
  obtain ⟨φ, -⟩ := IsAlgClosed.surjective_domRestrict_of_isAlgebraic (K := k)
    (L := IntermediateField.adjoin k (Set.range ((↑) : u → k'))) (M := κ) (E := k') f
  exact ⟨φ⟩

theorem isAlgebraic_residue_adjoin_of_polynomial {F L k k' : Type u} [Field F] [Field L] [Algebra F L] [Field k] [Field k'] [Algebra k k']
    (w : Valuation L ℝ≥0) (res : w.integer →+* k') (hker : ∀ x : w.integer, res x = 0 ↔ w (x : L) < 1)
    (hF : ∀ (γ : F) (h : w (algebraMap F L γ) ≤ 1), ∃ a : k, algebraMap k k' a = res ⟨algebraMap F L γ, h⟩)
    (T : Finset L) (hT1 : ∀ τ ∈ T, w τ ≤ 1) (T' : Finset k') (hT' : ∀ (τ : L) (h : τ ∈ T), res ⟨τ, hT1 τ h⟩ ∈ T')
    (u : w.integer) (Q : Polynomial L)
    (hQc : ∀ i, Q.coeff i ∈ Subring.closure ({x : L | (∃ γ : F, algebraMap F L γ = x) ∧ w x ≤ 1} ∪ (T : Set L)))
    (hQ1 : ∃ i, w (Q.coeff i) = 1) (hQu : w (Q.eval (u : L)) < 1) :
    IsAlgebraic (Algebra.adjoin k (T' : Set k')) (res u) := by
  classical
  set K₂ := Algebra.adjoin k (T' : Set k') with hK₂
  let B : Subring L := ((K₂.toSubring).comap res).map w.integer.subtype
  have hB : Subring.closure ({x : L | (∃ γ : F, algebraMap F L γ = x) ∧ w x ≤ 1} ∪ (T : Set L)) ≤ B := by
    refine Subring.closure_le.2 ?_
    rintro x (⟨⟨γ, rfl⟩, hx⟩ | hx)
    · obtain ⟨a, ha⟩ := hF γ hx
      refine Subring.mem_map.2 ⟨⟨_, hx⟩, ?_, rfl⟩
      change res _ ∈ K₂
      rw [← ha]; exact K₂.algebraMap_mem a
    · exact Subring.mem_map.2 ⟨⟨x, hT1 x hx⟩, Algebra.subset_adjoin (Finset.mem_coe.2 (hT' x hx)), rfl⟩
  obtain ⟨i, hi⟩ := hQ1
  have hQO : (↑Q.coeffs : Set L) ⊆ w.integer := by
    intro c hc
    obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 hc
    obtain ⟨c', -, hc'⟩ := Subring.mem_map.1 (hB (hQc n))
    rw [← hc']; exact c'.2
  have hQ' : (Q.toSubring w.integer hQO).map w.integer.subtype = Q := Polynomial.map_toSubring _ _ _
  have hcf : ∀ n, (((Q.toSubring w.integer hQO).coeff n : w.integer) : L) = Q.coeff n := fun n =>
    Polynomial.coeff_toSubring _ _ _
  have hcoef : ∀ n, ((Q.toSubring w.integer hQO).map res).coeff n ∈ K₂ := by
    intro n
    obtain ⟨c', hc1, hc'⟩ := Subring.mem_map.1 (hB (hQc n))
    have : (Q.toSubring w.integer hQO).coeff n = c' := Subtype.ext (by rw [hcf]; exact hc'.symm)
    rw [Polynomial.coeff_map, this]; exact hc1
  have hne0 : (Q.toSubring w.integer hQO).map res ≠ 0 := by
    intro h
    have h1 : res ((Q.toSubring w.integer hQO).coeff i) = 0 := by
      rw [← Polynomial.coeff_map, h, Polynomial.coeff_zero]
    have h2 := (hker _).1 h1
    rw [hcf, hi] at h2
    exact lt_irrefl _ h2
  have hev : ((Q.toSubring w.integer hQO).map res).eval (res u) = 0 := by
    rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
    refine (hker _).2 ?_
    have h5 : ((((Q.toSubring w.integer hQO).eval u : w.integer)) : L) = Q.eval (u : L) := by
      conv_rhs => rw [← hQ', Polynomial.eval_map]
      exact (Polynomial.eval₂_at_apply w.integer.subtype u).symm
    rw [h5]; exact hQu
  have hl : (Q.toSubring w.integer hQO).map res ∈ Polynomial.lifts (algebraMap K₂ k') :=
    (Polynomial.lifts_iff_coeff_lifts _).2 fun n => ⟨⟨_, hcoef n⟩, rfl⟩
  obtain ⟨R, hRR⟩ := (Polynomial.mem_lifts _).1 hl
  exact ⟨R, fun h => hne0 (by rw [← hRR, h, Polynomial.map_zero]),
    by rw [Polynomial.aeval_def, ← Polynomial.eval_map, hRR]; exact hev⟩

def valuationMaximalIdeal {L : Type u} [Field L] (w : Valuation L ℝ≥0) : Ideal w.integer where
  carrier := {x | w (x : L) < 1}
  add_mem' := fun {a b} ha hb => w.map_add_lt ha hb
  zero_mem' := by change w ((0 : L)) < 1; rw [map_zero]; exact zero_lt_one
  smul_mem' := fun c x hx => by
    change w ((c : L) * (x : L)) < 1
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' c.2) hx

theorem valuationMaximalIdeal_isMaximal {L : Type u} [Field L] (w : Valuation L ℝ≥0) : (valuationMaximalIdeal w).IsMaximal := by
  refine Ideal.isMaximal_iff.2 ⟨fun h => ?_, fun J x _ hx hxJ => ?_⟩
  · have h1 : w ((1 : L)) < 1 := h
    rw [map_one] at h1; exact lt_irrefl _ h1
  · have h1 : w (x : L) = 1 := le_antisymm x.2 (not_lt.1 hx)
    have hx0 : (x : L) ≠ 0 := fun h => by rw [h, map_zero] at h1; exact zero_ne_one h1
    have h2 : w ((x : L)⁻¹) ≤ 1 := by rw [map_inv₀, h1, inv_one]
    have h3 : (⟨(x : L)⁻¹, h2⟩ : w.integer) * x = 1 := Subtype.ext (inv_mul_cancel₀ hx0)
    rw [← h3]; exact J.mul_mem_left _ hxJ

end TeichmullerSeries
end Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
