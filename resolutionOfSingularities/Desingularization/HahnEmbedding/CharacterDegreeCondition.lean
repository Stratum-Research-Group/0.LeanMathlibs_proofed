import Desingularization.HahnEmbedding.WordProductParametrization
open Set Polynomial Pointwise

namespace Desingularization.AbsorbingWords
namespace AdditivePolynomialParametrization
open Desingularization.AbsorbingWords.AlgebraicClosureMatroid Desingularization.AbsorbingWords.ConnectedSubgroups
universe u v w

variable {L : Type u} {κ : Type v} [Field L] [Field κ] [Algebra L κ] [IsAlgClosed κ]
  {p : ℕ} [hp : Fact p.Prime] [CharP κ p]
variable {G : Type w} [Group G] [MulDistribMulAction (κ ≃ₐ[L] κ) G] {N : ℕ}
variable {h : (Fin N → κ) → κ → G} {u : MvPolynomial (Fin N) L}

omit [IsAlgClosed κ] in
lemma additiveComp_map [IsAlgClosed κ] (σ : κ ≃ₐ[L] κ) (a b : κ[X]) :
    (additiveComp p a b).map (σ : κ →+* κ) = additiveComp p (a.map (σ : κ →+* κ)) (b.map (σ : κ →+* κ)) := by
  refine additivePolyEval_ext p fun x => ?_
  obtain ⟨x₀, rfl⟩ := σ.surjective x
  have e1 := additivePolyEval_map p (σ : κ →+* κ) (additiveComp p a b) x₀
  have e2 := additivePolyEval_map p (σ : κ →+* κ) b x₀
  have e3 := additivePolyEval_map p (σ : κ →+* κ) a (additivePolyEval p b x₀)
  simp only [RingHom.coe_coe] at e1 e2 e3
  rw [e1, additivePolyEval_additiveComp, additivePolyEval_additiveComp, e2, e3]

lemma sumSkewComp_map (σ : κ ≃ₐ[L] κ) {e : ℕ} {B : Set κ} {χ : Fin e → κ[X]} (hχ : ∀ i, CoeffsMem B (χ i))
    (hσ : ∀ x ∈ B, σ x = x) (Q : Fin e → κ[X]) :
    sumSkewComp p χ (fun l => (Q l).map (σ : κ →+* κ)) = (sumSkewComp p χ Q).map (σ : κ →+* κ) := by
  simp only [sumSkewComp, Polynomial.map_sum, additiveComp_map]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [(hχ l).map_eq (f := (σ : κ →+* κ)) hσ]

variable (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ) (H : GenericAdditiveFamily h u) {e : ℕ}
  {Θ : (Fin e → κ) → G} (hadd : IsAdditiveToMul Θ)
  (heqv : ∀ (σ : κ ≃ₐ[L] κ) z, σ • Θ z = Θ fun i => σ (z i))
  (hker : ∀ z, Θ z = 1 → ∀ i, z i ∈ (AlgebraicIndependent.matroid L κ).closure ∅)
  (hr : ∀ γ, IsGenericTupleOver L ∅ γ → ∀ s, ∃ z, Θ z = h γ s)
include hinf H hadd heqv hker hr

theorem characterDegreeCondition_of_det_ne_zero {α : Fin e → Fin N → κ} (hα : IsJointlyGeneric L ∅ α) {P : Fin e → κ[X]}
    {Q : Fin e → Fin e → κ[X]} (hpar : ∀ i, IsPolynomialParametrization p (h (α i)) Θ (P i) (Q i))
    (hdeg : ∀ i l, (Q i l).natDegree ≤ (P i).natDegree)
    (hdet : (Matrix.of fun i l => (Q i l).coeff (P i).natDegree).det ≠ 0) : CharacterDegreeCondition p L h Θ := by
  intro B hB χ hχ0 hχB α₀ hα₀ B' hB' s z hs hz a b ha hb hb0 hmem
  have hG := algebraicMatroidGeometry L κ hinf
  have hα₀e : IsGenericTupleOver L ∅ α₀ := TwistedCharacterCombination.isGenericTupleOver_empty hB.isRkFinite hα₀
  have hU₀ := aeval_ne_zero_of_isGenericTupleOver H hα₀e
  have hN : NoPolynomialLineInKer p Θ := noPolynomialLineInKer_of_ker_subset_closure hinf p isRkFinite_empty hker
  set S₀ := range α₀
  have fS₀ : (AlgebraicIndependent.matroid L κ).IsRkFinite S₀ := isRkFinite_range_of_finite α₀
  obtain ⟨P₀, Q₀, hpar₀, hP₀, hQ₀⟩ := exists_isPolynomialParametrization_coeffsMem p hinf hadd fS₀
    (fun σ _ z => heqv σ z)
    (fun z hz i => (AlgebraicIndependent.matroid L κ).closure_subset_closure
      (empty_subset _) (hker z hz i))
    (isAdditiveToMul_of_aeval_ne_zero hinf H hU₀) (fun σ hσ s => by
      rw [H.eqv σ α₀ s hU₀]; congr 1; funext i; exact mem_fixingSubgroup_iff.1 hσ _ ⟨i, rfl⟩)
    (fun s => hr α₀ hα₀e s)
  have hdegχ : sumSkewComp p χ Q₀ ≠ 0 ∧ (sumSkewComp p χ Q₀).natDegree = characterDegree χ + P₀.natDegree := by
    obtain ⟨y, hy⟩ := exists_isGenericTuple hinf hB.isRkFinite (Fin e × Fin N)
    set γ : Fin e → Fin N → κ := fun j i => y (j, i)
    have hγB : IsJointlyGeneric L B γ := hy
    have hγ : IsJointlyGeneric L ∅ γ := isGenericTuple_of_subset isRkFinite_empty hB.isRkFinite (empty_subset _) hγB
    obtain ⟨σ₀, -, hσ₀⟩ := exists_mem_fixingSubgroup_map_eq_of_isGenericTuple isRkFinite_empty hα hγ
    have hUα := hα.aeval_ne_zero H isRkFinite_empty
    have hparσ : ∀ i, IsPolynomialParametrization p (h (γ i)) Θ ((P i).map (σ₀ : κ →+* κ))
        (fun l => (Q i l).map (σ₀ : κ →+* κ)) := fun i =>
      isPolynomialParametrization_map_of_smul σ₀ (fun s => by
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
    obtain ⟨i, hi0, hid⟩ := exists_sumSkewComp_natDegree_eq_of_det_ne_zero p _ _ hdegσ hdetσ hχ0
    have hγi : IsGenericTuple L B (γ i) := IsGenericTuple.comp hB.isRkFinite hγB (f := fun n : Fin N => (i, n))
      fun a b hab => (Prod.ext_iff.1 hab).2
    obtain ⟨τ, hτ, hτγ⟩ := exists_mem_fixingSubgroup_map_eq_of_isGenericTuple hB.isRkFinite hγi (isGenericTuple_iff_isGenericTupleOver.2 hα₀)
    rw [hB.closure_eq] at hτ
    have iτ : Function.Injective (τ : κ →+* κ) := τ.injective
    have hτB : ∀ x ∈ B, τ x = x := fun x hx => mem_fixingSubgroup_iff.1 hτ x hx
    have hUγ := hγ.aeval_ne_zero H isRkFinite_empty
    have hparτ := isPolynomialParametrization_map_of_smul τ (f' := h α₀) (fun s => by
        rw [H.eqv τ (γ i) s (hUγ i)]; congr 1; funext n; exact hτγ n)
        (heqv τ) (hparσ i)
    obtain ⟨c1, c2⟩ := sumSkewComp_eq_zero_iff_and_natDegree_add_eq hadd hN hpar₀ hparτ χ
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
  set E := closureField L (B ∪ S₀)
  have hEB' : (E : Set κ) = B' := by rw [coe_closureField, hB']
  have hS₀E : (autClosure L S₀ : Set κ) ⊆ E := by
    rw [hEB', hB']
    exact (autClosure_subset_closure).trans
      ((AlgebraicIndependent.matroid L κ).closure_subset_closure subset_union_right)
  have hBE : B ⊆ E := by rw [hEB', hB']; exact subset_closure_of_subset rfl subset_union_left
  have hP₀E : CoeffsMem (E : Set κ) P₀ := hP₀.mono hS₀E
  have hQ₀E : ∀ l, CoeffsMem (E : Set κ) (Q₀ l) := fun l => (hQ₀ l).mono hS₀E
  have hχE : ∀ l, CoeffsMem (E : Set κ) (χ l) := fun l => (hχB l).mono hBE
  rw [← hEB'] at hs hmem ha hb
  obtain ⟨t, rfl⟩ := additivePolyEval_surjective p hpar₀.1 s
  have ht : t ∉ (E : Set κ) := fun ht => hs (hP₀E.additivePolyEval_mem p ht)
  have hzQ : ∀ i, (z - fun l => additivePolyEval p (Q₀ l) t) i ∈ (E : Set κ) := by
    intro i
    have := hker _ (hadd.map_sub_eq_one_of_eq (hz.trans (hpar₀.2 t))) i
    rw [hEB', hB']
    exact (AlgebraicIndependent.matroid L κ).closure_subset_closure (empty_subset _) this
  have hw : characterEval p χ (z - fun l => additivePolyEval p (Q₀ l) t) ∈ (E : Set κ) :=
    sum_mem fun i _ => (hχE i).additivePolyEval_mem p (hzQ i)
  have hsplit : characterEval p χ z = additivePolyEval p (sumSkewComp p χ Q₀) t + characterEval p χ (z - fun l => additivePolyEval p (Q₀ l) t) := by
    rw [additivePolyEval_sumSkewComp, ← characterEval_add_right, add_sub_cancel]
  have hmem' : additivePolyEval p (additiveComp p a P₀ + additiveComp p b (sumSkewComp p χ Q₀)) t ∈ (E : Set κ) := by
    rw [hsplit, additivePolyEval_add_right] at hmem
    have := sub_mem hmem (hb.additivePolyEval_mem p hw)
    rw [additivePolyEval_add_left, additivePolyEval_additiveComp, additivePolyEval_additiveComp]
    rwa [add_sub_assoc, add_sub_cancel_right] at this
  have hcoef : CoeffsMem (E : Set κ) (additiveComp p a P₀ + additiveComp p b (sumSkewComp p χ Q₀)) :=
    (ha.additiveComp p hP₀E).add (hb.additiveComp p (by
      unfold sumSkewComp; exact CoeffsMem.sum fun l _ => (hχE l).additiveComp p (hQ₀E l)))
  rw [hEB', hB'] at hcoef hmem' ht
  have h0 := eq_zero_of_additivePolyEval_mem_closure p hcoef ht hmem'
  obtain ⟨hv0, hvd⟩ := hdegχ
  have hbv : additiveComp p b (sumSkewComp p χ Q₀) ≠ 0 := additiveComp_ne_zero p hb0 hv0
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [additiveComp_zero_left, zero_add] at h0
    exact hbv h0
  refine ⟨ha0, ?_⟩
  have e1 : additiveComp p a P₀ = -additiveComp p b (sumSkewComp p χ Q₀) := eq_neg_of_add_eq_zero_left h0
  have e2 := congrArg natDegree e1
  rw [natDegree_neg, natDegree_additiveComp p ha0 hpar₀.1, natDegree_additiveComp p hb0 hv0, hvd] at e2
  omega

end AdditivePolynomialParametrization
end Desingularization.AbsorbingWords
