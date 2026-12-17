import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.AdditivePolynomials.SubfieldReduction
open Cardinal
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.AnalyticFrames.BoundedSeriesSubring

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma exists_coeff_ne_zero_forall_norm_coeff_le {r : ℕ} (G : MvPolynomial (Fin r) P) (hG : G ≠ 0) :
    ∃ I0, G.coeff I0 ≠ 0 ∧ ∀ I, ‖G.coeff I‖ ≤ ‖G.coeff I0‖ := by
  classical
  have hne : G.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.2 fun h => hG (MvPolynomial.support_eq_empty.1 h)
  obtain ⟨I0, hI0, hmax⟩ := G.support.exists_max_image (fun I => ‖G.coeff I‖) hne
  refine ⟨I0, MvPolynomial.mem_support_iff.1 hI0, fun I => ?_⟩
  by_cases hI : I ∈ G.support
  · exact hmax I hI
  · rw [MvPolynomial.notMem_support_iff.1 hI, norm_zero]
    exact norm_nonneg _

lemma exists_map_subtype_eq_of_coeff_mem {R : Type u} [CommRing R] {r : ℕ} (A : Subring R)
    (G : MvPolynomial (Fin r) R)
    (h : ∀ I, G.coeff I ∈ A) :
    ∃ G2 : MvPolynomial (Fin r) A, MvPolynomial.map A.subtype G2 = G := by
  classical
  refine ⟨∑ I ∈ G.support, MvPolynomial.monomial I ⟨G.coeff I, h I⟩, ?_⟩
  ext I
  rw [MvPolynomial.coeff_map, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hI
  · rfl
  · rw [map_zero, MvPolynomial.notMem_support_iff.1 hI]

theorem exists_uncountable_set_norm_coeff_le_norm_eval (F : Subfield P) (hF : #F < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P)) (h0 : ℵ₀ < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P)) :
    ∃ S' : Set P, ¬ S'.Countable ∧ (∀ z ∈ S', ‖z‖ = 1) ∧ ∀ (r : ℕ) (z : Fin r → P),
      Function.Injective z → (∀ s, z s ∈ S') → ∀ G : MvPolynomial (Fin r) P, (∀ I, G.coeff I ∈ F) →
        ∀ I, ‖G.coeff I‖ ≤ ‖MvPolynomial.eval z G‖ := by
  classical
  set A : Subring P := F.toSubring ⊓ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P).toSubring with hA
  have hAO : ∀ y : A, (A.subtype y : P) ∈ Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P := fun y => (Subring.mem_inf.1 y.2).2
  let ι' : A →+* Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P := A.subtype.codRestrict (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) hAO
  let res : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P →+* Desingularization.NonarchimedeanAnalysis.NormResidueField P := IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)
  let R0 : Subring (Desingularization.NonarchimedeanAnalysis.NormResidueField P) := (res.comp ι').range
  let ρ0 : A →+* R0 := (res.comp ι').rangeRestrict
  have hAF : #A ≤ #F :=
    mk_le_of_injective (f := fun y : A => (⟨y.1, (Subring.mem_inf.1 y.2).1⟩ : F))
      fun y y' h => by
        apply Subtype.ext
        have := congrArg Subtype.val h
        exact this
  have hR0 : #R0 < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P) :=
    ((mk_le_of_surjective (RingHom.rangeRestrict_surjective (res.comp ι'))).trans hAF).trans_lt hF
  have : FaithfulSMul R0 (Desingularization.NonarchimedeanAnalysis.NormResidueField P) :=
    (faithfulSMul_iff_algebraMap_injective R0 (Desingularization.NonarchimedeanAnalysis.NormResidueField P)).2 Subtype.val_injective
  obtain ⟨B, hB⟩ := exists_isTranscendenceBasis R0 (Desingularization.NonarchimedeanAnalysis.NormResidueField P)
  have hBunc : ¬ B.Countable := by
    intro hc
    have := hB.isAlgebraic
    have h1 := Algebra.IsAlgebraic.cardinalMk_le_max
      (Algebra.adjoin R0 (Set.range ((↑) : B → Desingularization.NonarchimedeanAnalysis.NormResidueField P))) (Desingularization.NonarchimedeanAnalysis.NormResidueField P)
    have h2 := Algebra.cardinalMk_adjoin_le R0 (Set.range ((↑) : B → Desingularization.NonarchimedeanAnalysis.NormResidueField P))
    have h3 : #(Set.range ((↑) : B → Desingularization.NonarchimedeanAnalysis.NormResidueField P)) ≤ ℵ₀ := by
      rw [Subtype.range_coe]
      exact hc.le_aleph0
    have : #(Desingularization.NonarchimedeanAnalysis.NormResidueField P) < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P) := by
      refine h1.trans_lt (max_lt (h2.trans_lt ?_) h0)
      exact sup_lt_iff.2 ⟨sup_lt_iff.2 ⟨hR0, h3.trans_lt h0⟩, h0⟩
    exact lt_irrefl _ this
  have hsurj : Function.Surjective res := IsLocalRing.residue_surjective
  let a : Desingularization.NonarchimedeanAnalysis.NormResidueField P → Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P := Function.surjInv hsurj
  have ha : ∀ y, res (a y) = y := Function.surjInv_eq hsurj
  have hBne : ∀ b : B, (b : Desingularization.NonarchimedeanAnalysis.NormResidueField P) ≠ 0 := fun b hb => by
    have h := hB.1
    unfold AlgebraicIndependent at h
    exact MvPolynomial.X_ne_zero b (h (by rw [MvPolynomial.aeval_X, map_zero]; exact hb))
  have hnorm : ∀ w : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P, res w ≠ 0 → ‖(w : P)‖ = 1 := fun w hw =>
    (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isUnit_ringOfIntegers_iff w).1 ((IsLocalRing.residue_ne_zero_iff_isUnit w).1 hw)
  let f : B → P := fun b => ((a b : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) : P)
  have hfinj : Function.Injective f := fun b b' h => by
    have h1 : a b = a b' := Subtype.ext h
    apply Subtype.ext
    rw [← ha b, ← ha b', h1]
  refine ⟨Set.range f, fun hc => hBunc ?_, ?_, ?_⟩
  · have : Countable (Set.range f) := hc.to_subtype
    have h2 : Countable B :=
      Function.Injective.countable (f := Set.rangeFactorization f)
        (fun x y h => hfinj (congrArg (fun t : Set.range f => (t : P)) h))
    exact Set.countable_coe_iff.1 h2
  · rintro _ ⟨b, rfl⟩
    exact hnorm _ (by rw [ha]; exact hBne b)
  · intro r z hz hzS G hCoeffMem I
    choose bs hbs using hzS
    have hbsinj : Function.Injective bs := fun s s' h => hz (by rw [← hbs s, ← hbs s', h])
    by_cases hG0 : G = 0
    · simp [hG0]
    obtain ⟨I0, hI0, hmax⟩ := exists_coeff_ne_zero_forall_norm_coeff_le G hG0
    set c := G.coeff I0
    set G' := MvPolynomial.C c⁻¹ * G with hG'
    have hG'c : ∀ J, G'.coeff J = c⁻¹ * G.coeff J := fun J => MvPolynomial.coeff_C_mul _ _ _
    have hG'A : ∀ J, G'.coeff J ∈ A := fun J => by
      rw [hG'c]
      refine Subring.mem_inf.2 ⟨F.mul_mem (F.inv_mem (hCoeffMem I0)) (hCoeffMem J), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 ?_⟩
      rw [norm_mul, norm_inv]
      exact inv_mul_le_one_of_le₀ (hmax J) (norm_nonneg _)
    obtain ⟨G2, hG2⟩ := exists_map_subtype_eq_of_coeff_mem A G' hG'A
    let w : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P := MvPolynomial.eval₂ ι' (fun s => a (bs s)) G2
    have hw : (w : P) = MvPolynomial.eval z G' := by
      rw [← hG2, MvPolynomial.eval_map]
      have := MvPolynomial.eval₂_comp_left (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P).subtype ι' (fun s => a (bs s)) G2
      refine this.trans ?_
      congr 1
      funext s
      exact hbs s
    have hres : res w =
        MvPolynomial.aeval (fun s => ((bs s : B) : Desingularization.NonarchimedeanAnalysis.NormResidueField P)) (MvPolynomial.map ρ0 G2) := by
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
      have := MvPolynomial.eval₂_comp_left res ι' (fun s => a (bs s)) G2
      refine this.trans ?_
      congr 1
      funext s
      exact ha _
    have hc1 : G2.coeff I0 = 1 := by
      apply Subtype.ext
      have := congrArg (MvPolynomial.coeff I0) hG2
      rw [MvPolynomial.coeff_map, hG'c] at this
      rw [show ((G2.coeff I0 : A) : P) = A.subtype (G2.coeff I0) from rfl, this,
        inv_mul_cancel₀ hI0]
      rfl
    have hne : MvPolynomial.map ρ0 G2 ≠ 0 := fun h => by
      have := congrArg (MvPolynomial.coeff I0) h
      rw [MvPolynomial.coeff_map, hc1, map_one, MvPolynomial.coeff_zero_apply] at this
      exact one_ne_zero this
    have hind : AlgebraicIndependent R0 (fun s => ((bs s : B) : Desingularization.NonarchimedeanAnalysis.NormResidueField P)) := hB.1.comp bs hbsinj
    unfold AlgebraicIndependent at hind
    have hw0 : res w ≠ 0 := fun h => hne (hind (by rw [← hres, h, map_zero]))
    have hw1 : ‖MvPolynomial.eval z G'‖ = 1 := by
      rw [← hw]
      exact hnorm w hw0
    have hev : MvPolynomial.eval z G' = c⁻¹ * MvPolynomial.eval z G := by
      rw [hG', map_mul, MvPolynomial.eval_C]
    have hc0 : c ≠ 0 := hI0
    have key : ‖MvPolynomial.eval z G‖ = ‖c‖ := by
      have h2 : MvPolynomial.eval z G = c * MvPolynomial.eval z G' := by
        rw [hev, ← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
      rw [h2, norm_mul, hw1, mul_one]
    rw [key]
    exact hmax I

end
end Desingularization.LogResolution.AnalyticFrames.BoundedSeriesSubring
