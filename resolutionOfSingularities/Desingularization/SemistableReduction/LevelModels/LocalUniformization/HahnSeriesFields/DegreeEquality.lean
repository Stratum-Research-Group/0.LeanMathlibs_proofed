import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ThetaProductParametrization
open Set Polynomial Pointwise

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
namespace AdditivePolynomialFamily
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AlgebraicMatroid Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ConnectedSubgroup
universe u v w

variable {L : Type u} {κ : Type v} [Field L] [Field κ] [Algebra L κ] [IsAlgClosed κ]
  {p : ℕ} [hp : Fact p.Prime] [CharP κ p]
variable {G : Type w} [Group G] [MulDistribMulAction (κ ≃ₐ[L] κ) G] {N : ℕ}
variable {h : (Fin N → κ) → κ → G} {u : MvPolynomial (Fin N) L}

omit [IsAlgClosed κ] in
lemma additivePolyComp_map [IsAlgClosed κ] (σ : κ ≃ₐ[L] κ) (a b : κ[X]) :
    (additivePolyComp p a b).map (σ : κ →+* κ) = additivePolyComp p (a.map (σ : κ →+* κ)) (b.map (σ : κ →+* κ)) := by
  refine evalAdditive_ext p fun x => ?_
  obtain ⟨x₀, rfl⟩ := σ.surjective x
  have e1 := evalAdditive_map p (σ : κ →+* κ) (additivePolyComp p a b) x₀
  have e2 := evalAdditive_map p (σ : κ →+* κ) b x₀
  have e3 := evalAdditive_map p (σ : κ →+* κ) a (evalAdditive p b x₀)
  simp only [RingHom.coe_coe] at e1 e2 e3
  rw [e1, evalAdditive_additivePolyComp, evalAdditive_additivePolyComp, e2, e3]

lemma sumSkewComp_map (σ : κ ≃ₐ[L] κ) {e : ℕ} {B : Set κ} {χ : Fin e → κ[X]} (hχ : ∀ i, CoeffsMem B (χ i))
    (hσ : ∀ x ∈ B, σ x = x) (Q : Fin e → κ[X]) :
    sumSkewComp p χ (fun l => (Q l).map (σ : κ →+* κ)) = (sumSkewComp p χ Q).map (σ : κ →+* κ) := by
  simp only [sumSkewComp, Polynomial.map_sum, additivePolyComp_map]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [(hχ l).map_eq (f := (σ : κ →+* κ)) hσ]

variable (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ) (H : IsEquivariantAdditiveFamily h u) {e : ℕ}
  {Θ : (Fin e → κ) → G} (hadd : IsAdditive Θ)
  (heqv : ∀ (σ : κ ≃ₐ[L] κ) z, σ • Θ z = Θ fun i => σ (z i))
  (hker : ∀ z, Θ z = 1 → ∀ i, z i ∈ (AlgebraicIndependent.matroid L κ).closure ∅)
  (hr : ∀ γ, IsAlgebraicallyGenericOver L ∅ γ → ∀ s, ∃ z, Θ z = h γ s)
include hinf H hadd heqv hker hr

theorem hasDegreeEquality_of_det_ne_zero {α : Fin e → Fin N → κ} (hα : IsJointlyGeneric L ∅ α) {P : Fin e → κ[X]}
    {Q : Fin e → Fin e → κ[X]} (hpar : ∀ i, IsPolynomialParametrization p (h (α i)) Θ (P i) (Q i))
    (hdeg : ∀ i l, (Q i l).natDegree ≤ (P i).natDegree)
    (hdet : (Matrix.of fun i l => (Q i l).coeff (P i).natDegree).det ≠ 0) : HasDegreeEquality p L h Θ := by
  intro B hB χ hχ0 hχB α₀ hα₀ B' hB' s z hs hz a b ha hb hb0 hmem
  have hG := algebraicMatroidIsHomogeneous L κ hinf
  have hα₀e : IsAlgebraicallyGenericOver L ∅ α₀ := TwistedCombination.isAlgebraicallyGenericOver_empty hB.isRkFinite hα₀
  have hU₀ := aeval_ne_zero_of_isAlgebraicallyGenericOver H hα₀e
  have hN : NoPolynomialLineInKernel p Θ := noPolynomialLineInKernel_of_forall_mem_closure hinf p isRkFinite_empty hker
  set S₀ := range α₀
  have fS₀ : (AlgebraicIndependent.matroid L κ).IsRkFinite S₀ := isRkFinite_range_of_finite α₀
  obtain ⟨P₀, Q₀, hpar₀, hP₀, hQ₀⟩ := exists_isPolynomialParametrization_coeffsMem p hinf hadd fS₀
    (fun σ _ z => heqv σ z)
    (fun z hz i => (AlgebraicIndependent.matroid L κ).closure_subset_closure
      (empty_subset _) (hker z hz i))
    (isAdditive_of_aeval_ne_zero hinf H hU₀) (fun σ hσ s => by
      rw [H.eqv σ α₀ s hU₀]; congr 1; funext i; exact mem_fixingSubgroup_iff.1 hσ _ ⟨i, rfl⟩)
    (fun s => hr α₀ hα₀e s)
  have hdegχ : sumSkewComp p χ Q₀ ≠ 0 ∧ (sumSkewComp p χ Q₀).natDegree = characterDegree χ + P₀.natDegree := by
    obtain ⟨y, hy⟩ := exists_isGenericOver hinf hB.isRkFinite (Fin e × Fin N)
    set γ : Fin e → Fin N → κ := fun j i => y (j, i)
    have hγB : IsJointlyGeneric L B γ := hy
    have hγ : IsJointlyGeneric L ∅ γ := isGenericOver_mono isRkFinite_empty hB.isRkFinite (empty_subset _) hγB
    obtain ⟨σ₀, -, hσ₀⟩ := exists_mem_fixingSubgroup_apply_eq_of_isGenericOver isRkFinite_empty hα hγ
    have hUα := hα.aeval_ne_zero H isRkFinite_empty
    have hparσ : ∀ i, IsPolynomialParametrization p (h (γ i)) Θ ((P i).map (σ₀ : κ →+* κ))
        (fun l => (Q i l).map (σ₀ : κ →+* κ)) := fun i =>
      isPolynomialParametrization_map σ₀ (fun s => by
        rw [H.eqv σ₀ (α i) s (hUα i)]; congr 1; funext n; exact hσ₀ (i, n))
        (heqv σ₀) (hpar i)
    have iσ : Function.Injective (σ₀ : κ →+* κ) := σ₀.injective
    have hdegσ : ∀ i l, ((Q i l).map (σ₀ : κ →+* κ)).natDegree ≤
        ((P i).map (σ₀ : κ →+* κ)).natDegree := fun i l => by
      rw [natDegree_map_eq_of_injective iσ, natDegree_map_eq_of_injective iσ]
      exact hdeg i l
    have hdetσ : (Matrix.of fun i l => ((Q i l).map (σ₀ : κ →+* κ)).coeff
        ((P i).map (σ₀ : κ →+* κ)).natDegree).det ≠ 0 := by
      have : (Matrix.of fun i l => ((Q i l).map (σ₀ : κ →+* κ)).coeff
          ((P i).map (σ₀ : κ →+* κ)).natDegree) =
          (σ₀ : κ →+* κ).mapMatrix (Matrix.of fun i l => (Q i l).coeff (P i).natDegree) := by
        ext i l
        simp [natDegree_map_eq_of_injective iσ, coeff_map]
      rw [this, ← RingHom.map_det]
      exact (_root_.map_ne_zero _).2 hdet
    obtain ⟨i, hi0, hid⟩ := exists_natDegree_sumSkewComp_eq_of_det_ne_zero p _ _ hdegσ hdetσ hχ0
    have hγi : IsGenericOver L B (γ i) := IsGenericOver.comp hB.isRkFinite hγB (f := fun n : Fin N => (i, n))
      fun a b hab => (Prod.ext_iff.1 hab).2
    obtain ⟨τ, hτ, hτγ⟩ := exists_mem_fixingSubgroup_apply_eq_of_isGenericOver hB.isRkFinite hγi (isGenericOver_iff_isAlgebraicallyGenericOver.2 hα₀)
    rw [hB.closure_eq] at hτ
    have iτ : Function.Injective (τ : κ →+* κ) := τ.injective
    have hτB : ∀ x ∈ B, τ x = x := fun x hx => mem_fixingSubgroup_iff.1 hτ x hx
    have hUγ := hγ.aeval_ne_zero H isRkFinite_empty
    have hparτ := isPolynomialParametrization_map τ (f' := h α₀) (fun s => by
        rw [H.eqv τ (γ i) s (hUγ i)]; congr 1; funext n; exact hτγ n)
        (heqv τ) (hparσ i)
    obtain ⟨c1, c2⟩ := sumSkewComp_natDegree_add_eq_of_isPolynomialParametrization hadd hN hpar₀ hparτ χ
    rw [sumSkewComp_map τ hχB hτB] at c1 c2
    have hv0 : sumSkewComp p χ Q₀ ≠ 0 := fun h0 =>
      hi0 (by
        have := c1.1 h0
        exact (Polynomial.map_eq_zero_iff τ.injective).1 this)
    refine ⟨hv0, ?_⟩
    have := c2 hv0
    simp only [natDegree_map_eq_of_injective iτ] at this
    rw [hid] at this
    omega
  set E := matroidClosureField L (B ∪ S₀)
  have hEB' : (E : Set κ) = B' := by rw [coe_matroidClosureField, hB']
  have hS₀E : (stabilizerInvariantField L S₀ : Set κ) ⊆ E := by
    rw [hEB', hB']
    exact (stabilizerInvariantField_subset_closure).trans
      ((AlgebraicIndependent.matroid L κ).closure_subset_closure subset_union_right)
  have hBE : B ⊆ E := by rw [hEB', hB']; exact subset_closure_of_subset rfl subset_union_left
  have hP₀E : CoeffsMem (E : Set κ) P₀ := hP₀.mono hS₀E
  have hQ₀E : ∀ l, CoeffsMem (E : Set κ) (Q₀ l) := fun l => (hQ₀ l).mono hS₀E
  have hχE : ∀ l, CoeffsMem (E : Set κ) (χ l) := fun l => (hχB l).mono hBE
  rw [← hEB'] at hs hmem ha hb
  obtain ⟨t, rfl⟩ := evalAdditive_surjective p hpar₀.1 s
  have ht : t ∉ (E : Set κ) := fun ht => hs (hP₀E.evalAdditive_mem p ht)
  have hzQ : ∀ i, (z - fun l => evalAdditive p (Q₀ l) t) i ∈ (E : Set κ) := by
    intro i
    have := hker _ (hadd.map_sub_eq_one_of_eq (hz.trans (hpar₀.2 t))) i
    rw [hEB', hB']
    exact (AlgebraicIndependent.matroid L κ).closure_subset_closure (empty_subset _) this
  have hw : evalCharacter p χ (z - fun l => evalAdditive p (Q₀ l) t) ∈ (E : Set κ) :=
    sum_mem fun i _ => (hχE i).evalAdditive_mem p (hzQ i)
  have hsplit : evalCharacter p χ z = evalAdditive p (sumSkewComp p χ Q₀) t + evalCharacter p χ (z - fun l => evalAdditive p (Q₀ l) t) := by
    rw [evalAdditive_sumSkewComp, ← evalCharacter_add_right, add_sub_cancel]
  have hmem' : evalAdditive p (additivePolyComp p a P₀ + additivePolyComp p b (sumSkewComp p χ Q₀)) t ∈ (E : Set κ) := by
    rw [hsplit, evalAdditive_add_right] at hmem
    have := sub_mem hmem (hb.evalAdditive_mem p hw)
    rw [evalAdditive_add_left, evalAdditive_additivePolyComp, evalAdditive_additivePolyComp]
    rwa [add_sub_assoc, add_sub_cancel_right] at this
  have hcoef : CoeffsMem (E : Set κ) (additivePolyComp p a P₀ + additivePolyComp p b (sumSkewComp p χ Q₀)) :=
    (ha.additivePolyComp p hP₀E).add (hb.additivePolyComp p (by
      unfold sumSkewComp; exact CoeffsMem.sum fun l _ => (hχE l).additivePolyComp p (hQ₀E l)))
  rw [hEB', hB'] at hcoef hmem' ht
  have h0 := eq_zero_of_evalAdditive_mem_closure p hcoef ht hmem'
  obtain ⟨hv0, hvd⟩ := hdegχ
  have hbv : additivePolyComp p b (sumSkewComp p χ Q₀) ≠ 0 := additivePolyComp_ne_zero p hb0 hv0
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [additivePolyComp_zero_left, zero_add] at h0
    exact hbv h0
  refine ⟨ha0, ?_⟩
  have e1 : additivePolyComp p a P₀ = -additivePolyComp p b (sumSkewComp p χ Q₀) := eq_neg_of_add_eq_zero_left h0
  have e2 := congrArg natDegree e1
  rw [natDegree_neg, natDegree_additivePolyComp p ha0 hpar₀.1, natDegree_additivePolyComp p hb0 hv0, hvd] at e2
  omega

end AdditivePolynomialFamily
end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
