import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.SmallConstants
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.RationalCones.CellChart
open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.PolyhedralStrata
universe u

section
variable {kk : Type u} [Field kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem isUnitIn_of_sub_mem_nonunitsIn (R : Subalgebra g.vE.integer K) (hI : ∃ M : Submodule R K, (M : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R) {a b : K}
    (ha : a ∈ R) (hb : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R b) (hab : a - b ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R a := by
  obtain ⟨M, hM⟩ := hI
  by_contra hna
  have h1 : a ∈ M := by
    have : a ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R := ⟨ha, hna⟩
    rw [← hM] at this; exact this
  have h2 : a - b ∈ M := by rw [← hM] at hab; exact hab
  have h3 : b ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R := by
    rw [← hM]
    have := M.sub_mem h1 h2
    rwa [sub_sub_cancel] at this
  exact h3.2 hb

theorem mem_nonunitsIn_of_sub_mem_nonunitsIn (R : Subalgebra g.vE.integer K) (hI : ∃ M : Submodule R K, (M : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R) {a b : K}
    (hb : b ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R) (hab : a - b ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R) : a ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R := by
  obtain ⟨M, hM⟩ := hI
  rw [← hM] at hb hab ⊢
  have := M.add_mem hab hb
  rwa [sub_add_cancel] at this

theorem prod_sub_prod_mem (R : Subalgebra g.vE.integer K) (M : Submodule R K) {ι : Type*} (s : Finset ι) (a b : ι → K)
    (ha : ∀ i, a i ∈ R) (hb : ∀ i, b i ∈ R) (hab : ∀ i, a i - b i ∈ M) : ∏ i ∈ s, a i - ∏ i ∈ s, b i ∈ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    have : a j * ∏ i ∈ s, a i - b j * ∏ i ∈ s, b i =
        (⟨a j, ha j⟩ : R) • (∏ i ∈ s, a i - ∏ i ∈ s, b i) + (⟨∏ i ∈ s, b i, R.prod_mem fun i _ => hb i⟩ : R) • (a j - b j) := by
      simp only [Subalgebra.smul_def, smul_eq_mul]; ring
    rw [this]
    exact M.add_mem (M.smul_mem _ ih) (M.smul_mem _ (hab j))

theorem pow_sub_pow_mem (R : Subalgebra g.vE.integer K) (M : Submodule R K) {a b : K} (ha : a ∈ R) (hb : b ∈ R) (hab : a - b ∈ M)
    (n : ℕ) : a ^ n - b ^ n ∈ M := by
  have := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.prod_sub_prod_mem R M (Finset.range n) (fun _ => a) (fun _ => b) (fun _ => ha) (fun _ => hb) (fun _ => hab)
  simpa using this

theorem aeval_sub_aeval_mem (R : Subalgebra g.vE.integer K) (M : Submodule R K) {σ : Type} (x x' : σ → K) (hx : ∀ i, x i ∈ R)
    (hx' : ∀ i, x' i ∈ R) (hd : ∀ i, x i - x' i ∈ M) (q : MvPolynomial σ g.Eb) (hq : ∀ m, g.vE (q.coeff m) ≤ 1) :
    MvPolynomial.aeval x q - MvPolynomial.aeval x' q ∈ M := by
  classical
  have h0 : MvPolynomial.aeval x q - MvPolynomial.aeval x' q = ∑ m ∈ q.support,
      algebraMap g.Eb K (q.coeff m) * ((m.prod fun i k => x i ^ k) - (m.prod fun i k => x' i ^ k)) := by
    conv_lhs => rw [q.as_sum]
    rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial, ← mul_sub]
  rw [h0]
  refine M.sum_mem fun m _ => ?_
  have h1 : (m.prod fun i k => x i ^ k) - (m.prod fun i k => x' i ^ k) ∈ M :=
    Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.prod_sub_prod_mem R M m.support (fun i => x i ^ m i) (fun i => x' i ^ m i) (fun i => R.pow_mem (hx i) _)
      (fun i => R.pow_mem (hx' i) _) (fun i => Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.pow_sub_pow_mem R M (hx i) (hx' i) (hd i) _)
  have := M.smul_mem (⟨algebraMap g.Eb K (q.coeff m), Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.algebraMap_mem_subalgebra g R _ (hq m)⟩ : R) h1
  rwa [Subalgebra.smul_def, smul_eq_mul] at this

theorem valuation_coeff_map_le_one {σ : Type} (q : MvPolynomial σ kk) (m : σ →₀ ℕ) :
    g.vE ((MvPolynomial.map (algebraMap kk g.Eb) q).coeff m) ≤ 1 := by
  rw [MvPolynomial.coeff_map]; exact g.valuation_algebraMap_le_one _

theorem aeval_elim_sub_embedding_aeval_mem (L : Desingularization.SemistableReduction.LevelSubrings.FunctionFieldForm g K) (R : Subalgebra g.vE.integer K) (M : Submodule R K) {d : ℕ} (W₁ : Fin d → L.formField)
    (hW : ∀ i, W₁ i ∈ L.comapSubalgebra R) {f : K} {f₀ : L.formField} (hf : f ∈ R) (hf₀ : f₀ ∈ L.comapSubalgebra R) (hd : f - L.incl f₀ ∈ M)
    (q : MvPolynomial (Option (Fin d)) kk) :
    MvPolynomial.aeval (fun o => Option.elim o f (fun i => L.incl (W₁ i))) (MvPolynomial.map (algebraMap kk g.Eb) q) -
      L.incl (MvPolynomial.aeval (fun o => Option.elim o f₀ W₁) q) ∈ M := by
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.embedding_aeval]
  refine Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.aeval_sub_aeval_mem R M _ _ ?_ ?_ ?_ _ (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.valuation_coeff_map_le_one q)
  · rintro (_ | i)
    · exact hf
    · exact hW i
  · rintro (_ | i)
    · exact hf₀
    · exact hW i
  · rintro (_ | i)
    · exact hd
    · simp
end

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
