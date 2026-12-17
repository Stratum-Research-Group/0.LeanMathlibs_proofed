import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.EtaleConstantsOverAffineLine
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.HorizontalChart
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]
variable (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) {c d : ℕ} (ys : Fin c → L.formField) (Ws : Fin d → L.formField) (C₁ : Subalgebra kk L.formField)

noncomputable def coordinateEval : MvPolynomial (Fin c ⊕ Fin d) C₁ →+* K :=
  MvPolynomial.eval₂Hom (L.incl.comp C₁.val.toRingHom) (fun j => L.incl (Sum.elim ys Ws j))

@[simp] theorem coordinateEval_C (a : C₁) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coordinateEval L ys Ws C₁ (MvPolynomial.C a) = L.incl a := by
  simp [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coordinateEval]

@[simp] theorem coordinateEval_X (j : Fin c ⊕ Fin d) : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coordinateEval L ys Ws C₁ (MvPolynomial.X j) = L.incl (Sum.elim ys Ws j) := by
  simp [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coordinateEval]

theorem sum_elim_embedding_comp (j : Fin c ⊕ Fin d) : Sum.elim (L.incl ∘ ys) (L.incl ∘ Ws) j = L.incl (Sum.elim ys Ws j) := by
  cases j <;> rfl

theorem coordinateEval_injective (hC : ∀ z ∈ C₁, z ∈ L.familyConstants)
    (hind : LinearIndependent g.Eb (fun μ : (Fin c ⊕ Fin d) →₀ ℕ => μ.prod fun i n => Sum.elim (L.incl ∘ ys) (L.incl ∘ Ws) i ^ n)) :
    Function.Injective (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coordinateEval L ys Ws C₁) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  have h1 : ∀ μ : (Fin c ⊕ Fin d) →₀ ℕ, ∃ e : g.Eb, algebraMap g.Eb K e = L.incl ((p.coeff μ : C₁) : L.formField) := by
    intro μ
    obtain ⟨e, -, he⟩ := hC _ (p.coeff μ).2
    exact ⟨e, he.symm⟩
  choose e he using h1
  have hsum : ∑ μ ∈ p.support, e μ • (μ.prod fun i n => Sum.elim (L.incl ∘ ys) (L.incl ∘ Ws) i ^ n) = 0 := by
    rw [← hp]
    show _ = MvPolynomial.eval₂ _ _ p
    rw [MvPolynomial.eval₂_eq]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Algebra.smul_def, he]
    simp only [Finsupp.prod, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.sum_elim_embedding_comp]
    rfl
  have h0 := linearIndependent_iff'.1 hind p.support e hsum
  by_contra hne
  obtain ⟨μ, hμ⟩ := Finset.nonempty_iff_ne_empty.2 (fun hs => hne (MvPolynomial.support_eq_empty.1 hs))
  have h2 := he μ
  rw [h0 μ hμ, map_zero] at h2
  have h3 : ((p.coeff μ : C₁) : L.formField) = 0 := (map_eq_zero L.incl).1 h2.symm
  exact (MvPolynomial.mem_support_iff.1 hμ) (Subtype.ext h3)

theorem coordinateEval_mem_coordinateSubalgebra (hC : ∀ z ∈ C₁, z ∈ L.familyConstants) (p : MvPolynomial (Fin c ⊕ Fin d) C₁) :
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coordinateEval L ys Ws C₁ p ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coordinateSubalgebra g (L.incl ∘ ys) (L.incl ∘ Ws) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coordinateEval_C]
    obtain ⟨e, -, he⟩ := hC _ a.2
    rw [he]
    exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨e, rfl⟩))
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p j hp =>
    rw [map_mul, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coordinateEval_X]
    refine mul_mem hp (Algebra.subset_adjoin ?_)
    cases j with
    | inl i => exact Or.inl (Or.inr ⟨i, rfl⟩)
    | inr i => exact Or.inr ⟨i, rfl⟩

noncomputable def coordinateEvalCodRestrict (hC : ∀ z ∈ C₁, z ∈ L.familyConstants) :
    MvPolynomial (Fin c ⊕ Fin d) C₁ →+* Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coordinateSubalgebra g (L.incl ∘ ys) (L.incl ∘ Ws) :=
  (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coordinateEval L ys Ws C₁).codRestrict _ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coordinateEval_mem_coordinateSubalgebra L ys Ws C₁ hC)

theorem coe_coordinateEvalCodRestrict_apply (hC : ∀ z ∈ C₁, z ∈ L.familyConstants) (p : MvPolynomial (Fin c ⊕ Fin d) C₁) :
    ((Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coordinateEvalCodRestrict L ys Ws C₁ hC p : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coordinateSubalgebra g (L.incl ∘ ys) (L.incl ∘ Ws)) : K) = Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coordinateEval L ys Ws C₁ p := rfl

theorem mem_range_coordinateEval_iff (z : K) : z ∈ Set.range (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coordinateEval L ys Ws C₁) ↔
    ∃ a ∈ Algebra.adjoin kk ((C₁ : Set L.formField) ∪ Set.range ys ∪ Set.range Ws), L.incl a = z := by
  constructor
  · rintro ⟨p, rfl⟩
    induction p using MvPolynomial.induction_on with
    | C a => exact ⟨a, Algebra.subset_adjoin (Or.inl (Or.inl a.2)), (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coordinateEval_C L ys Ws C₁ a).symm⟩
    | add p q hp hq =>
      obtain ⟨a, ha, ha'⟩ := hp
      obtain ⟨b, hb, hb'⟩ := hq
      exact ⟨a + b, add_mem ha hb, by rw [map_add, map_add, ha', hb']⟩
    | mul_X p j hp =>
      obtain ⟨a, ha, ha'⟩ := hp
      refine ⟨a * Sum.elim ys Ws j, mul_mem ha (Algebra.subset_adjoin ?_), by rw [map_mul, map_mul, ha', Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coordinateEval_X]⟩
      cases j with
      | inl i => exact Or.inl (Or.inr ⟨i, rfl⟩)
      | inr i => exact Or.inr ⟨i, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with (hx | ⟨i, rfl⟩) | ⟨i, rfl⟩
      · exact ⟨MvPolynomial.C ⟨x, hx⟩, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coordinateEval_C L ys Ws C₁ _⟩
      · exact ⟨MvPolynomial.X (Sum.inl i), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coordinateEval_X L ys Ws C₁ _⟩
      · exact ⟨MvPolynomial.X (Sum.inr i), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coordinateEval_X L ys Ws C₁ _⟩
    | algebraMap r => exact ⟨MvPolynomial.C (algebraMap kk C₁ r), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.coordinateEval_C L ys Ws C₁ _⟩
    | add x y _ _ hx hy =>
      obtain ⟨p, hp⟩ := hx
      obtain ⟨q, hq⟩ := hy
      exact ⟨p + q, by rw [map_add, map_add, hp, hq]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨p, hp⟩ := hx
      obtain ⟨q, hq⟩ := hy
      exact ⟨p * q, by rw [map_mul, map_mul, hp, hq]⟩

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
