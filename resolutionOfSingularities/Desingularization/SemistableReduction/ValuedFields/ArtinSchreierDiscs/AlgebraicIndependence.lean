import Mathlib
open MvPowerSeries

namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting.IntegralLift

theorem map_aeval {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) {σ ι : Type*}
    (f : ι → MvPowerSeries σ A) (G : MvPolynomial ι A) :
    map φ (MvPolynomial.aeval f G) = MvPolynomial.aeval (fun a => map φ (f a)) (MvPolynomial.map φ G) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp; exact MvPowerSeries.map_C φ a
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp => simp [hp]

theorem aeval_algHom {κ L L' : Type*} [Field κ] [CommRing L] [CommRing L'] [Algebra κ L]
    [Algebra κ L'] (φ : L →ₐ[κ] L') {ι : Type*} (Y : ι → L) (G : MvPolynomial ι κ) :
    φ (MvPolynomial.aeval Y G) = MvPolynomial.aeval (fun l => φ (Y l)) G := by
  rw [← MvPolynomial.comp_aeval]; rfl

theorem algebraicIndependent_cons {κ L L' : Type*} [Field κ] [CommRing L] [IsDomain L] [CommRing L'] [Algebra κ L]
    [Algebra κ L'] (τb : L →ₐ[κ] L') {n : ℕ} (Y : Fin n → L) (β : L) (b : κ)
    (hβ : τb β = algebraMap κ L' b) (hne : β ≠ algebraMap κ L b)
    (hY : AlgebraicIndependent κ (fun l => τb (Y l))) :
    AlgebraicIndependent κ (Fin.cons β Y : Fin (n + 1) → L) := by
  have hY' : AlgebraicIndependent κ Y := AlgebraicIndependent.of_comp τb hY
  set S : Subalgebra κ L := Algebra.adjoin κ (Set.range Y) with hS
  have injS : ∀ s : S, τb (s : L) = 0 → s = 0 := by
    intro s hs
    have hmem : (s : L) ∈ (MvPolynomial.aeval (R := κ) Y).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]; exact s.2
    obtain ⟨G, hG⟩ := hmem
    change MvPolynomial.aeval Y G = (s : L) at hG
    rw [← hG, aeval_algHom] at hs
    have : G = 0 := (algebraicIndependent_iff.1 hY) G hs
    apply Subtype.ext
    rw [← hG, this, map_zero]; rfl
  have htr : Transcendental S β := by
    intro halg
    obtain ⟨p, hp0, hpe⟩ := halg
    obtain ⟨q, hpq, hndvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp0
      (algebraMap κ S b)
    have hbL : algebraMap S L (algebraMap κ S b) = algebraMap κ L b :=
      (IsScalarTower.algebraMap_apply κ S L b).symm
    have hq : Polynomial.aeval β q = 0 := by
      rw [hpq, map_mul, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, hbL] at hpe
      rcases mul_eq_zero.1 hpe with h | h
      · exact absurd (pow_eq_zero_iff'.1 h).1 (sub_ne_zero.2 hne)
      · exact h
    have hev : Polynomial.eval (algebraMap κ S b) q ≠ 0 := by
      intro h; exact hndvd (Polynomial.dvd_iff_isRoot.2 h)
    apply hev
    apply injS
    have e1 : τb (Polynomial.aeval β q) = τb (Polynomial.aeval (algebraMap κ L b) q) := by
      rw [Polynomial.aeval_def, Polynomial.aeval_def]
      rw [show (τb : L → L') = τb.toRingHom from rfl, Polynomial.hom_eval₂, Polynomial.hom_eval₂]
      congr 1
      show τb β = τb (algebraMap κ L b)
      rw [hβ, AlgHom.commutes]
    rw [hq, map_zero, ← hbL, Polynomial.aeval_algebraMap_apply] at e1
    have e2 : Polynomial.aeval (algebraMap κ S b) q = Polynomial.eval (algebraMap κ S b) q := by
      rw [Polynomial.coe_aeval_eq_eval]
    rw [e2] at e1
    exact e1.symm
  have h1 : AlgebraicIndependent κ (fun o : Option (Fin n) => o.elim β Y) :=
    AlgebraicIndependent.option_iff.2 ⟨hY', htr⟩
  have h2 := h1.comp (finSuccEquiv n) (finSuccEquiv n).injective
  convert h2 using 1
  funext j
  refine Fin.cases ?_ (fun l => ?_) j <;> simp

theorem exists_algebraicIndependent {κ L : Type*} [Field κ] [CommRing L] [IsDomain L] [Algebra κ L]
    (S : Set L) {n : ℕ} (w : Fin n → L) (hw : AlgebraicIndependent κ w)
    (halg : ∀ l, IsAlgebraic (Algebra.adjoin κ S) (w l)) :
    ∃ z : Fin n → L, (∀ l, z l ∈ S) ∧ AlgebraicIndependent κ z := by
  set M := AlgebraicIndependent.matroid κ L
  have hI : M.Indep (Set.range w) := AlgebraicIndependent.matroid_indep_iff.2 hw.to_subtype_range
  have hsub : Set.range w ⊆ M.closure S := by
    rw [AlgebraicIndependent.matroid_closure_eq]
    rintro _ ⟨l, rfl⟩
    exact (Subalgebra.mem_algebraicClosure _ _).2 (halg l)
  have henc : (Set.range w).encard = n := by
    rw [← Set.image_univ, hw.injective.encard_image, Set.encard_univ]; simp
  have hle : ((n : ℕ) : ℕ∞) ≤ M.eRk S := by
    rw [← M.eRk_closure_eq S, ← henc]; exact hI.encard_le_eRk_of_subset hsub
  obtain ⟨B, hB⟩ := M.exists_isBasis S (by simp [M])
  rw [← hB.encard_eq_eRk] at hle
  obtain ⟨t, htB, htc⟩ := Set.exists_subset_encard_eq hle
  have ht_ind : M.Indep t := hB.indep.subset htB
  have ht_fin : t.Finite := Set.finite_of_encard_eq_coe htc
  have : Finite t := ht_fin.to_subtype
  have hcard : Nat.card t = n := by
    rw [Nat.card_coe_set_eq, Set.ncard_def, htc]; rfl
  let e : t ≃ Fin n := (Finite.equivFin t).trans (finCongr hcard)
  refine ⟨fun l => (e.symm l : L), fun l => hB.subset (htB (e.symm l).2), ?_⟩
  have := (AlgebraicIndependent.matroid_indep_iff.1 ht_ind)
  exact this.comp e.symm e.symm.injective

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting.IntegralLift
