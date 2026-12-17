import Desingularization.SemistableReduction.GoodModels.LogSmoothCoordinates.MonomialIdealLocalization
import Desingularization.SemistableReduction.GoodModels.LogSmoothCoordinates.ResidueMap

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

include hc hϖ hp hlL

theorem isUnitIn_prod_latticeMonomial : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) (∏ i, eps hq κ' φ (l i)) := by
  refine ⟨?_, Finset.prod_ne_zero_iff.2 fun i _ => latticeMonomial_ne_zero hq hc hϖ _, ?_⟩
  · exact Subalgebra.prod_mem _ fun i _ => latticeMonomial_mem_localizationAt hq hc hϖ hp _ fun j hj => (hlL j hj i).ge
  · rw [← Finset.prod_inv_distrib]
    exact Subalgebra.prod_mem _ fun i _ => by
      rw [← latticeMonomial_neg hq hc hϖ]
      exact latticeMonomial_mem_localizationAt hq hc hϖ hp _ fun j hj => by rw [map_neg, hlL j hj i, neg_zero]

theorem mem_idealSpan_of_mem_nonUnits [IsLocalRing (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)] (het : φ.Etale) (hI : (faceIndices hq φ p).Nonempty)
    (hLspan : ∀ a, (∀ i ∈ faceIndices hq φ p, nr i a = 0) → ∃ α : Fin ℓ → ℤ, a = ∑ j, α j • l j)
    {r : ℕ} (b : Fin r → (Fin n → ℤ))
    (hdec : ∀ a, ∃ (α : Fin ℓ → ℤ) (β : ℤ) (γ : Fin r → ℤ), a = ∑ j, α j • l j + β • q₀ + ∑ j, γ j • b j)
    {c₀ : ℕ} (Gt : Fin c₀ → MvPolynomial (Fin ℓ ⊕ Fin s) O')
    (hgen : ∀ F : MvPolynomial (Fin ℓ ⊕ Fin s) O',
      IsLocalRing.residue _ (chartMap hq hc hϖ hp l hlL F) = 0 →
      ∃ h : MvPolynomial (Fin ℓ ⊕ Fin s) O', IsLocalRing.residue _ (chartMap hq hc hϖ hp l hlL h) ≠ 0 ∧
        ∃ cf : Fin c₀ → MvPolynomial (Fin ℓ ⊕ Fin s) O',
          h * F - ∑ i, cf i * Gt i ∈ RingHom.ker (MvPolynomial.map (IsLocalRing.residue O')))
    (Y : Set Ks) (hY : ∀ i, ((chartMap hq hc hϖ hp l hlL (Gt i) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) : Ks) ∈ Y) :
    ∀ x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p), x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)
      ({f | ∃ q ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk (uniformizerPowerUnits nr (faceIndices hq φ p) b (ϖu κ' hϖ)), q.1 ≠ 0 ∧
        (q.1⁻¹, -q.2) ∉ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk (uniformizerPowerUnits nr (faceIndices hq φ p) b (ϖu κ' hϖ)) ∧
        f = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm (latticeMonomialUnit hq hc hϖ b) q} ∪ Y) := by
  classical
  set S := Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p
  set Θ := chartMap hq hc hϖ hp l hlL
  set T₀ := {f | ∃ q ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk (uniformizerPowerUnits nr (faceIndices hq φ p) b (ϖu κ' hϖ)), q.1 ≠ 0 ∧
        (q.1⁻¹, -q.2) ∉ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk (uniformizerPowerUnits nr (faceIndices hq φ p) b (ϖu κ' hϖ)) ∧
        f = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm (latticeMonomialUnit hq hc hϖ b) q}
  set M : Submodule S Ks := Submodule.span S (T₀ ∪ Y)
  set 𝔞 := monomialIdeal hq (κ' := κ') (φ := φ) (p := p)
  set U := ∏ i, eps hq κ' φ (l i)
  have h𝔞M : ∀ z ∈ 𝔞, z ∈ M := by
    intro z hz
    refine (Submodule.span_le.2 ?_) hz
    rintro _ ⟨w, ⟨hw1, hw2⟩, rfl⟩
    exact (Submodule.span_mono Set.subset_union_left) (latticeMonomial_mem_span_monomialTerm hq hc hϖ b hp l hlL hdec w hw1 hw2)
  have hU := isUnitIn_prod_latticeMonomial hq hc hϖ hp l hlL
  have hsmul : ∀ (a z : Ks), a ∈ S → z ∈ M → a * z ∈ M := fun a z ha hz => M.smul_mem (⟨a, ha⟩ : S) hz
  intro x hx
  have hx' := (maximalIdeal_span_residueField_isAlgebraic_of_etale hp φ het).1 x hx
  refine (Submodule.span_le.2 ?_) hx'
  rintro _ ⟨t, ht, rfl⟩
  show ((φ t : A) : Ks) ∈ M
  obtain ⟨G, N, hGN⟩ := exists_chartMap_sub_mem_monomialIdeal hq hc hϖ hp l hlL hLspan t
  set dif := ((φ t : A) : Ks) * U ^ N - ((Θ G : S) : Ks) with hdif
  have hΦt : ((φ t : A) : Ks) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S :=
    Desingularization.SemistableReduction.LevelIdeals.RestrictedLocalization.mem_nonunitsIn_localizationAt_of_mul_eq hp (Desingularization.SemistableReduction.LevelIdeals.RestrictedLocalization.mem_localizationAt_of_mem p (φ t).2) (b := 1)
      ((Ideal.ne_top_iff_one p).1 hp.ne_top) ht (by simp)
  have hGnon : ((Θ G : S) : Ks) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S := by
    have e : ((Θ G : S) : Ks) = U ^ N * ((φ t : A) : Ks) + (-1) * dif := by rw [hdif]; ring
    rw [e]
    refine Desingularization.SemistableReduction.LevelIdeals.RestrictedLocalization.add_mem_nonunitsIn_localizationAt hp (mul_mem_nonUnits (Subalgebra.pow_mem _ hU.1 N) hΦt)
      (mul_mem_nonUnits (Subalgebra.neg_mem _ (Subalgebra.one_mem _)) (mem_nonUnits_of_mem_monomialIdeal hq hc hϖ hp dif hGN))
  obtain ⟨h, hh, cf, hE⟩ := hgen G ((mem_nonUnits_iff_residue_eq_zero S (Θ G)).1 hGnon)
  have hΘE := chartMap_mem_monomialIdeal_of_mem_ker_residue hq hc hϖ hp l hlL hI _ hE
  have hhU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S ((Θ h : S) : Ks) := (isUnitIn_iff_residue_ne_zero S (Θ h)).2 hh
  have e : ((φ t : A) : Ks) = (U⁻¹) ^ N * (((Θ h : S) : Ks)⁻¹ *
      (∑ i, ((Θ (cf i) : S) : Ks) * ((Θ (Gt i) : S) : Ks) + ((Θ (h * G - ∑ i, cf i * Gt i) : S) : Ks)) + dif) := by
    have hU0 : U ≠ 0 := hU.2.1
    have hh0 : ((Θ h : S) : Ks) ≠ 0 := hhU.2.1
    have : ((Θ (h * G - ∑ i, cf i * Gt i) : S) : Ks) =
        ((Θ h : S) : Ks) * ((Θ G : S) : Ks) - ∑ i, ((Θ (cf i) : S) : Ks) * ((Θ (Gt i) : S) : Ks) := by
      simp only [map_sub, map_mul, map_sum, Subalgebra.coe_sub, Subalgebra.coe_mul, AddSubmonoidClass.coe_finsetSum]
    rw [this, hdif, inv_pow]
    field_simp
    ring
  rw [e]
  refine hsmul _ _ (Subalgebra.pow_mem _ hU.2.2 N) (M.add_mem (hsmul _ _ hhU.2.2 (M.add_mem ?_ (h𝔞M _ hΘE)))
    (h𝔞M _ hGN))
  exact M.sum_mem fun i _ => hsmul _ _ (Θ (cf i)).2 (Submodule.subset_span (Or.inr (hY i)))

end

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.ToricMonomials
