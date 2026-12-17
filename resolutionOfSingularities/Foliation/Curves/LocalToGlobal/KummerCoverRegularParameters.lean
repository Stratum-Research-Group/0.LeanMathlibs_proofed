import Foliation.Curves.LocalToGlobal.KummerCoverCoordinates

universe u

namespace Foliation.Curves.LocalToGlobal

open LocalToGlobal StrictHenselianSetting

open Local.Derivations Local.ThickTowers Local.BoundedCase IsLocalRing

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

section

variable {S : StrictHenselianSetting k Ω E}

theorem exists_div_Stil_of_mem_kummerExtension {c : TowerChart S.frame S.extendedTower} {M : Fin S.dim → ℝ} [IsDomain (S.chartPolynomialLocalization c M)]
    (hPS : S.chartPolynomialLocalization c M ≤ S.chartInterKummer c M)
    (hIC : ∀ h ∈ S.kummerExtension c, IsIntegral (S.chartPolynomialLocalization c M) h → h ∈ S.chartInterKummer c M)
    (hFK : (IntermediateField.adjoin k (S.chartPolynomialLocalization c M : Set E) : Set E) ⊆ S.kummerExtension c)
    (halg : ∀ z ∈ S.kummerExtension c, IsAlgebraic (IntermediateField.adjoin k (S.chartPolynomialLocalization c M : Set E)) z) :
    ∀ x ∈ S.kummerExtension c, ∃ a ∈ S.chartInterKummer c M, ∃ b ∈ S.chartInterKummer c M, b ≠ 0 ∧ x = a / b := by
  intro x hx
  letI := algebraToFractionField (S.chartPolynomialLocalization c M)
  haveI : IsScalarTower (S.chartPolynomialLocalization c M) (IntermediateField.adjoin k (S.chartPolynomialLocalization c M : Set E)) E :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI := isFractionRing_adjoin (S.chartPolynomialLocalization c M)
  have hA : IsAlgebraic (S.chartPolynomialLocalization c M) x :=
    (IsFractionRing.isAlgebraic_iff (S.chartPolynomialLocalization c M) (IntermediateField.adjoin k (S.chartPolynomialLocalization c M : Set E)) E).2 (halg x hx)
  obtain ⟨y, hy0, hyi⟩ := hA.exists_integral_multiple
  have hyK : (y : E) ∈ S.kummerExtension c := hFK (IntermediateField.subset_adjoin _ _ y.2)
  have hy0' : (y : E) ≠ 0 := fun h => hy0 (Subtype.ext h)
  refine ⟨y * x, hIC _ (mul_mem hyK hx) hyi, y, hPS y.2, hy0', ?_⟩
  field_simp

noncomputable def stilRegularParams (hS : S.IsStandard) (h1 : CoefficientFieldLifts S) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart)
    {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ c.lattice) : Fin S.frame.valueRank ⊕ S.extendedTower.Index ⊕ Fin S.dim → S.chartInterKummer c M :=
  Sum.elim (fun i => ⟨S.chartMonomialCoord c i, mem_Stil_of_mem_Co hS h1 h7 hc hM (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))⟩)
    (Sum.elim (fun p => ⟨S.residueEvalInv (c.normalizedCoord p), mem_Stil_of_mem_Co hS h1 h7 hc hM (Or.inl (Or.inr ⟨p, rfl⟩))⟩)
      (fun i => ⟨S.scaledParam M i, mem_Stil_of_mem_Co hS h1 h7 hc hM (Or.inr ⟨i, rfl⟩)⟩))

theorem stilRegularParams_range_eq (hS : S.IsStandard) (h1 : CoefficientFieldLifts S) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart)
    {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ c.lattice) :
    {a : S.chartInterKummer c M | (∃ i, (a : E) = S.chartMonomialCoord c i) ∨ (∃ p, (a : E) = S.residueEvalInv (c.normalizedCoord p)) ∨ ∃ i, (a : E) = S.scaledParam M i} =
      Set.range (stilRegularParams hS h1 h7 hc hM) := by
  ext a; constructor
  · rintro (⟨i, h⟩ | ⟨p, h⟩ | ⟨i, h⟩)
    · exact ⟨Sum.inl i, Subtype.ext h.symm⟩
    · exact ⟨Sum.inr (Sum.inl p), Subtype.ext h.symm⟩
    · exact ⟨Sum.inr (Sum.inr i), Subtype.ext h.symm⟩
  · rintro ⟨(i | p | i), rfl⟩
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr (Or.inl ⟨p, rfl⟩)
    · exact Or.inr (Or.inr ⟨i, rfl⟩)

theorem chartMonomialCoord_prime_and_not_dvd_in_Stil (hS : S.IsStandard) (h1 : CoefficientFieldLifts S) (h7 : ChartRingsRegularHenselisation S.residueField S.frame) {c : TowerChart S.frame S.extendedTower} (hc : c.IsTowerChart)
    {M : Fin S.dim → ℝ} (hM : ∀ i, M i ∈ c.lattice) [hreg : IsRegularLocalRing (S.chartInterKummer c M)]
    (hspan : Ideal.span {a : S.chartInterKummer c M | (∃ i, (a : E) = S.chartMonomialCoord c i) ∨ (∃ p, (a : E) = S.residueEvalInv (c.normalizedCoord p)) ∨
      ∃ i, (a : E) = S.scaledParam M i} = maximalIdeal (S.chartInterKummer c M))
    (hdim : ringKrullDim (S.chartInterKummer c M) = ((S.frame.valueRank + Fintype.card S.extendedTower.Index + S.dim : ℕ) : WithBot ℕ∞)) :
    (∀ i, Prime (stilRegularParams hS h1 h7 hc hM (Sum.inl i))) ∧
      ∀ i j, i ≠ j → ¬ stilRegularParams hS h1 h7 hc hM (Sum.inl i) ∣ stilRegularParams hS h1 h7 hc hM (Sum.inl j) := by
  classical
  rw [stilRegularParams_range_eq hS h1 h7 hc hM] at hspan
  have hdim' : ringKrullDim (S.chartInterKummer c M) = (Fintype.card (Fin S.frame.valueRank ⊕ S.extendedTower.Index ⊕ Fin S.dim) : WithBot ℕ∞) := by
    rw [hdim, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.add_assoc]
  have hy : ∀ l, stilRegularParams hS h1 h7 hc hM l ∈ maximalIdeal (S.chartInterKummer c M) := fun l => hspan ▸ Ideal.subset_span ⟨l, rfl⟩
  have hli := linearIndependent_cotangent_of_regularParams (stilRegularParams hS h1 h7 hc hM) hspan hdim' hy
  have hne : ∀ l, stilRegularParams hS h1 h7 hc hM l ≠ 0 := by
    intro l h
    have := IsRegularLocalRing.notMem_maximalIdeal_sq (stilRegularParams hS h1 h7 hc hM) hy hli l
    rw [h] at this; exact this (Ideal.zero_mem _)
  refine ⟨fun i => ?_, fun i j hij hd => ?_⟩
  · exact (Ideal.span_singleton_prime (hne _)).1
      (IsRegularLocalRing.isPrime_span_singleton (stilRegularParams hS h1 h7 hc hM) hy hli (Sum.inl i))
  · exact IsRegularLocalRing.notMem_span_singleton (stilRegularParams hS h1 h7 hc hM) hy hli
      (i := Sum.inl i) (j := Sum.inl j) (by simpa using hij) (Ideal.mem_span_singleton.2 hd)

end

end Foliation.Curves.LocalToGlobal
