import Desingularization.SemistableReduction.GoodModels.LogSmoothCoordinates.LogCoordinateUnits

open scoped NNReal

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.ToricMonomials

universe u

section
variable {k : Type u} [Field k] {vk : Valuation k ℝ≥0} {O' : Type u} [CommRing O'] [IsDomain O']
  [IsDiscreteValuationRing O'] {Ks : Type u} [Field Ks] [Algebra k Ks]
  {A : Subalgebra vk.integer Ks} {n k' s : ℕ} {nr : Fin k' → (Fin n → ℤ) →+ ℤ} {q₀ : Fin n → ℤ}
  (hq : ∀ i, nr i q₀ = 1) {ϖ : O'} {κ' : O' ≃+* vk.integer}
  {φ : Desingularization.SemistableModelConstruction.ToricModels.ToricModel O' (Desingularization.SemistableModelConstruction.ToricModels.monomialCone nr) ⟨q₀, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one hq⟩ s ϖ →+* A} {p : Ideal A}
  (hc : ∀ y : O', ((φ (algebraMap O' _ y) : A) : Ks) = algebraMap k Ks (κ' y : k)) (hϖ : Irreducible ϖ)
  (hp : p.IsPrime) {ℓ : ℕ} (l : Fin ℓ → (Fin n → ℤ)) (hlL : ∀ i ∈ faceIndices hq φ p, ∀ j, nr i (l j) = 0)

noncomputable def monomialIdeal : Submodule (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) Ks :=
  Submodule.span (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) (eps hq κ' φ '' {w | (∀ i ∈ faceIndices hq φ p, 0 ≤ nr i w) ∧
    ∃ i ∈ faceIndices hq φ p, nr i w ≠ 0})

noncomputable def jS (A : Subalgebra vk.integer Ks) (p : Ideal A) (κ' : O' ≃+* vk.integer) :
    O' →+* Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p :=
  (algebraMap vk.integer (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)).comp κ'.toRingHom

theorem coe_localizationBaseMap (y : O') : ((jS A p κ' y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) : Ks) = algebraMap k Ks (κ' y : k) := rfl

include hc hϖ hp hlL

noncomputable def chartGenerators : Fin ℓ ⊕ Fin s → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p :=
  Sum.elim (fun i => ⟨eps hq κ' φ (l i), latticeMonomial_mem_localizationAt hq hc hϖ hp _ fun j hj => (hlL j hj i).ge⟩)
    (fun j => ⟨((φ (MvPolynomial.X j) : A) : Ks), Desingularization.SemistableReduction.LevelIdeals.RestrictedLocalization.mem_localizationAt_of_mem p (φ (MvPolynomial.X j)).2⟩)

noncomputable def chartMap : MvPolynomial (Fin ℓ ⊕ Fin s) O' →+* Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p :=
  MvPolynomial.eval₂Hom (jS A p κ') (chartGenerators hq hc hϖ hp l hlL)

theorem chartMap_X_inl (i : Fin ℓ) :
    ((chartMap hq hc hϖ hp l hlL (MvPolynomial.X (Sum.inl i)) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) : Ks) = eps hq κ' φ (l i) := by
  simp [chartMap, chartGenerators]

theorem chartMap_X_inr (j : Fin s) :
    ((chartMap hq hc hϖ hp l hlL (MvPolynomial.X (Sum.inr j)) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) : Ks) =
      ((φ (MvPolynomial.X j) : A) : Ks) := by
  simp [chartMap, chartGenerators]

theorem chartMap_C (y : O') :
    ((chartMap hq hc hϖ hp l hlL (MvPolynomial.C y) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) : Ks) = algebraMap k Ks (κ' y : k) := by
  simp [chartMap, coe_localizationBaseMap]

theorem chartMap_prod_X_inl : ((chartMap hq hc hϖ hp l hlL (∏ i, MvPolynomial.X (Sum.inl i)) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) : Ks) =
    ∏ i, eps hq κ' φ (l i) := by
  rw [map_prod, SubmonoidClass.coe_finsetProd]
  exact Finset.prod_congr rfl fun i _ => chartMap_X_inl hq hc hϖ hp l hlL i

theorem exists_chartMap_sub_mem_monomialIdeal (hLspan : ∀ a, (∀ i ∈ faceIndices hq φ p, nr i a = 0) → ∃ α : Fin ℓ → ℤ, a = ∑ j, α j • l j)
    (t : Desingularization.SemistableModelConstruction.ToricModels.ToricModel O' (Desingularization.SemistableModelConstruction.ToricModels.monomialCone nr) ⟨q₀, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one hq⟩ s ϖ) :
    ∃ (G : MvPolynomial (Fin ℓ ⊕ Fin s) O') (N : ℕ),
      ((φ t : A) : Ks) * (∏ i, eps hq κ' φ (l i)) ^ N -
        ((chartMap hq hc hϖ hp l hlL G : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) : Ks) ∈ monomialIdeal hq (κ' := κ') (φ := φ) (p := p) := by
  classical
  set S := Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p
  set Θ := chartMap hq hc hϖ hp l hlL
  set U := ∏ i, eps hq κ' φ (l i) with hU
  set 𝔞 := monomialIdeal hq (κ' := κ') (φ := φ) (p := p)
  set Uθ : MvPolynomial (Fin ℓ ⊕ Fin s) O' := ∏ i, MvPolynomial.X (Sum.inl i)
  have hUθ : ((Θ Uθ : S) : Ks) = U := chartMap_prod_X_inl hq hc hϖ hp l hlL
  have hsmul : ∀ (x : S) (y : Ks), y ∈ 𝔞 → (x : Ks) * y ∈ 𝔞 := fun x y hy => 𝔞.smul_mem x hy

  have hadd : ∀ t₁ t₂ : Desingularization.SemistableModelConstruction.ToricModels.ToricModel O' (Desingularization.SemistableModelConstruction.ToricModels.monomialCone nr) ⟨q₀, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one hq⟩ s ϖ,
      (∃ G N, ((φ t₁ : A) : Ks) * U ^ N - ((Θ G : S) : Ks) ∈ 𝔞) →
      (∃ G N, ((φ t₂ : A) : Ks) * U ^ N - ((Θ G : S) : Ks) ∈ 𝔞) →
      (∃ G N, ((φ (t₁ + t₂) : A) : Ks) * U ^ N - ((Θ G : S) : Ks) ∈ 𝔞) := by
    rintro t₁ t₂ ⟨G₁, N₁, h₁⟩ ⟨G₂, N₂, h₂⟩
    refine ⟨G₁ * Uθ ^ N₂ + G₂ * Uθ ^ N₁, N₁ + N₂, ?_⟩
    have e : ((φ (t₁ + t₂) : A) : Ks) * U ^ (N₁ + N₂) - ((Θ (G₁ * Uθ ^ N₂ + G₂ * Uθ ^ N₁) : S) : Ks) =
        ((Θ Uθ ^ N₂ : S) : Ks) * (((φ t₁ : A) : Ks) * U ^ N₁ - ((Θ G₁ : S) : Ks)) +
          ((Θ Uθ ^ N₁ : S) : Ks) * (((φ t₂ : A) : Ks) * U ^ N₂ - ((Θ G₂ : S) : Ks)) := by
      simp only [RingHom.map_add, map_mul, map_pow, Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_pow, hUθ]
      ring
    rw [e]
    exact 𝔞.add_mem (hsmul _ _ h₁) (hsmul _ _ h₂)
  induction t using MvPolynomial.induction_on with
  | C b =>
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective b
    induction g using AddMonoidAlgebra.induction_on with
    | of a =>
      have hΦ : ((φ (MvPolynomial.C (Ideal.Quotient.mk _ (AddMonoidAlgebra.of O' _ (Multiplicative.ofAdd a)))) :
          A) : Ks) = eps hq κ' φ a := by
        rw [latticeMonomial_of_mem hq hc hϖ _ a.2, AddMonoidAlgebra.of_apply]
        rfl
      by_cases hL : ∀ i ∈ faceIndices hq φ p, nr i a = 0
      · obtain ⟨α, hα⟩ := hLspan a hL
        set N := ∑ j, (α j).natAbs with hN
        have hαN : ∀ j, 0 ≤ α j + N := fun j => by
          have h1 : (α j).natAbs ≤ N :=
            Finset.single_le_sum (f := fun j => (α j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
          have h2 : -(α j) ≤ ((α j).natAbs : ℤ) := by
            rw [← Int.abs_eq_natAbs]; exact neg_le_abs _
          have h3 : ((α j).natAbs : ℤ) ≤ N := by exact_mod_cast h1
          linarith
        refine ⟨∏ j, MvPolynomial.X (Sum.inl j) ^ (α j + N).toNat, N, ?_⟩
        have : ((φ (MvPolynomial.C (Ideal.Quotient.mk _ (AddMonoidAlgebra.of O' _ (Multiplicative.ofAdd a)))) :
            A) : Ks) * U ^ N = ((Θ (∏ j, MvPolynomial.X (Sum.inl j) ^ (α j + N).toNat) : S) : Ks) := by
          rw [map_prod, SubmonoidClass.coe_finsetProd, hΦ, hα, latticeMonomial_sum hq hc hϖ, hU, ← Finset.prod_pow,
            ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [map_pow, SubmonoidClass.coe_pow, chartMap_X_inl hq hc hϖ hp l hlL, latticeMonomial_zsmul hq hc hϖ, ← zpow_natCast,
            ← zpow_natCast, Int.toNat_of_nonneg (hαN j), zpow_add₀ (latticeMonomial_ne_zero hq hc hϖ _)]
        rw [this, sub_self]; exact 𝔞.zero_mem
      · push_neg at hL
        refine ⟨0, 0, ?_⟩
        rw [pow_zero, mul_one, map_zero, ZeroMemClass.coe_zero, sub_zero, hΦ]
        exact Submodule.subset_span ⟨a, ⟨fun i _ => a.2 i, hL⟩, rfl⟩
    | add f g hf hg =>
      rw [RingHom.map_add, RingHom.map_add]
      exact hadd _ _ hf hg
    | smul r f hf =>
      obtain ⟨G, N, h⟩ := hf
      refine ⟨MvPolynomial.C r * G, N, ?_⟩
      have hsplit : (MvPolynomial.C (Ideal.Quotient.mk _ (r • f)) :
          Desingularization.SemistableModelConstruction.ToricModels.ToricModel O' (Desingularization.SemistableModelConstruction.ToricModels.monomialCone nr) ⟨q₀, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one hq⟩ s ϖ) =
          algebraMap O' _ r * MvPolynomial.C (Ideal.Quotient.mk _ f) := by
        rw [Algebra.smul_def, map_mul, map_mul, Ideal.Quotient.mk_algebraMap, MvPolynomial.algebraMap_apply]
      have e : ((φ (MvPolynomial.C (Ideal.Quotient.mk _ (r • f))) : A) : Ks) * U ^ N -
          ((Θ (MvPolynomial.C r * G) : S) : Ks) =
          ((jS A p κ' r : S) : Ks) * (((φ (MvPolynomial.C (Ideal.Quotient.mk _ f)) : A) : Ks) * U ^ N -
            ((Θ G : S) : Ks)) := by
        rw [hsplit, map_mul, Subalgebra.coe_mul, hc, map_mul, Subalgebra.coe_mul, chartMap_C hq hc hϖ hp l hlL,
          coe_localizationBaseMap]
        ring
      rw [e]; exact hsmul _ _ h
  | add t₁ t₂ h₁ h₂ => exact hadd _ _ h₁ h₂
  | mul_X t j ht =>
    obtain ⟨G, N, h⟩ := ht
    refine ⟨G * MvPolynomial.X (Sum.inr j), N, ?_⟩
    have e : ((φ (t * MvPolynomial.X j) : A) : Ks) * U ^ N - ((Θ (G * MvPolynomial.X (Sum.inr j)) : S) : Ks) =
        ((chartGenerators hq hc hϖ hp l hlL (Sum.inr j) : S) : Ks) * (((φ t : A) : Ks) * U ^ N - ((Θ G : S) : Ks)) := by
      rw [map_mul, map_mul, Subalgebra.coe_mul, Subalgebra.coe_mul, chartMap_X_inr hq hc hϖ hp l hlL]
      simp only [chartGenerators, Sum.elim_inr]
      ring
    rw [e]; exact hsmul _ _ h

omit hlL in
theorem mem_nonUnits_of_mem_span {X : Set Ks} (hX : X ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) :
    ∀ x ∈ Submodule.span (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) X, x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact hX hx
  | zero => exact ⟨Subalgebra.zero_mem _, fun h => h.2.1 rfl⟩
  | add x y _ _ hx hy => exact Desingularization.SemistableReduction.LevelIdeals.RestrictedLocalization.add_mem_nonunitsIn_localizationAt hp hx hy
  | smul a x _ hx => exact mul_mem_nonUnits a.2 hx

omit hlL in
theorem mem_nonUnits_of_mem_monomialIdeal : ∀ x ∈ monomialIdeal hq (κ' := κ') (φ := φ) (p := p), x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) :=
  mem_nonUnits_of_mem_span hq hc hϖ hp (by rintro _ ⟨w, ⟨hw1, hw2⟩, rfl⟩; exact latticeMonomial_mem_nonUnits hq hc hϖ hp w hw1 hw2)

theorem chartMap_mem_monomialIdeal_of_mem_ker_residue (hI : (faceIndices hq φ p).Nonempty) (E : MvPolynomial (Fin ℓ ⊕ Fin s) O')
    (hE : E ∈ RingHom.ker (MvPolynomial.map (IsLocalRing.residue O'))) :
    ((chartMap hq hc hϖ hp l hlL E : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) : Ks) ∈ monomialIdeal hq (κ' := κ') (φ := φ) (p := p) := by
  set 𝔞 := monomialIdeal hq (κ' := κ') (φ := φ) (p := p)
  have hq₀ : eps hq κ' φ q₀ ∈ 𝔞 := by
    obtain ⟨i, hi⟩ := hI
    exact Submodule.subset_span ⟨q₀, ⟨fun j _ => by rw [hq j]; exact zero_le_one, ⟨i, hi, by rw [hq i]; exact one_ne_zero⟩⟩, rfl⟩
  rw [MvPolynomial.ker_map, IsLocalRing.ker_residue,
    (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ] at hE
  induction hE using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, hm, rfl⟩ := hx
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton'.1 hm
    rw [chartMap_C hq hc hϖ hp l hlL, map_mul, Subring.coe_mul, map_mul, ← latticeMonomial_basePoint hq hc hϖ]
    exact 𝔞.smul_mem (jS A p κ' z) hq₀
  | zero => rw [map_zero]; exact 𝔞.zero_mem
  | add x y _ _ hx hy => rw [map_add, Subalgebra.coe_add]; exact 𝔞.add_mem hx hy
  | smul a x _ hx =>
    rw [smul_eq_mul, map_mul, Subalgebra.coe_mul]
    exact 𝔞.smul_mem (chartMap hq hc hϖ hp l hlL a) hx

end

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.ToricMonomials
