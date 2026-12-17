import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.SncIdealFamilyDefs
universe u

open Desingularization.LogResolution.JacobianResolution

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction

namespace ElkikIdealDescent

theorem exists_mem_dvd_mul_not_mem_of_span_mul_eq {B₁ : Type u} [CommRing B₁] (S : Set B₁) (I' : Ideal B₁) (g : B₁) (hg : g ∈ nonZeroDivisors B₁)
    (h : Ideal.span S * I' = Ideal.span {g}) (Q : Ideal B₁) (hQ : Q ≠ ⊤) :
    ∃ s ∈ S, ∃ e, e ∉ Q ∧ s ∣ g * e := by
  by_contra hn
  push Not at hn
  have hle : Ideal.span S * I' ≤ Ideal.span {g} * Q := by
    rw [Ideal.mul_le]
    intro a ha y hy
    induction ha using Submodule.span_induction with
    | mem s hs =>
      obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.1
        (h ▸ Ideal.mul_mem_mul (Ideal.subset_span hs) hy : s * y ∈ Ideal.span {g})
      have : e ∈ Q := by_contra fun hh => hn s hs e hh ⟨y, by rw [mul_comm, he]⟩
      rw [← he, mul_comm e g]
      exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self g) this
    | zero => simp
    | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
    | smul a b _ hb => rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ _ hb
  obtain ⟨q, hq, he⟩ := Ideal.mem_span_singleton_mul.1 (hle (h ▸ Ideal.mem_span_singleton_self g))
  have : (q - 1) * g = 0 := by rw [sub_mul, one_mul, mul_comm, he, sub_self]
  have h1 := (mem_nonZeroDivisors_iff_right.1 hg) _ this
  exact hQ ((Ideal.eq_top_iff_one Q).2 (by rwa [sub_eq_zero.1 h1] at hq))

def elkikIdealGenerators {R B : Type u} [CommRing R] [CommRing B] (φ : R →+* B) {c : ℕ} (x : Fin c → R) (I : Finset (Fin c)) : Set R :=
  {y | ∃ (l : ℕ) (F : Fin l → R) (D : Fin l → IntDerivation R) (h : R), (∀ i, F i ∈ RingHom.ker φ) ∧
    (∀ g ∈ RingHom.ker φ, h * g ∈ Ideal.span (Set.range F)) ∧ (∀ j, ∀ w ∈ x '' (I : Set (Fin c)), (D j).1 w = 0) ∧
    y = h * jacobianDet D F}

def imageGenerators {R B B₁ : Type u} [CommRing R] [CommRing B] [CommRing B₁] (φ : R →+* B) (β : B →+* B₁) {c : ℕ} (x : Fin c → R)
    (I : Finset (Fin c)) : Set B₁ :=
  (β.comp φ) '' elkikIdealGenerators φ x I ∪ β '' ((fun i => φ (x i)) '' (I : Set (Fin c)))

theorem map_elkikIdealWithVars {R B B₁ : Type u} [CommRing R] [CommRing B] [CommRing B₁] (φ : R →+* B) (β : B →+* B₁) {c : ℕ}
    (x : Fin c → R) (I : Finset (Fin c)) : (elkikIdealWithVars φ x I).map β = Ideal.span (imageGenerators φ β x I) := by
  rw [elkikIdealWithVars, Ideal.map_sup, Ideal.map_map, elkikIdeal, Ideal.map_span, Ideal.map_span, imageGenerators, Ideal.span_union]
  rfl

end ElkikIdealDescent

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.ElkikIdealDescent in
theorem existsJacobianDvdOfSpanEq : ExistsJacobianDvdOfSpanEq := by
  intro R B B₁ _ _ _ φ β c x j' g hg hgen Q _
  classical
  simp only [prodElkikIdealWithVars] at hgen
  have hQ : Q ≠ ⊤ := Ideal.IsPrime.ne_top inferInstance
  have hmul : ∀ a b : B₁, a ∉ Q → b ∉ Q → a * b ∉ Q := fun a b ha hb hm =>
    (Ideal.IsPrime.mem_or_mem inferInstance hm).elim ha hb
  have key : ∀ I : Finset (Fin c), ∃ s ∈ imageGenerators φ β x I, ∃ e, e ∉ Q ∧ s ∣ g * e := by
    intro I
    refine exists_mem_dvd_mul_not_mem_of_span_mul_eq _ (((∏ J ∈ Finset.univ.erase I, elkikIdealWithVars φ x J) * j').map β) g hg ?_ Q hQ
    rw [← map_elkikIdealWithVars, ← Ideal.map_mul, ← mul_assoc, Finset.mul_prod_erase _ _ (Finset.mem_univ I)]
    exact hgen
  have main : ∀ I : Finset (Fin c), ∀ a₀ : B₁, a₀ ∉ Q → (∀ i, i ∉ I → β (φ (x i)) ∣ g * a₀) →
      ∃ (I : Finset (Fin c)) (a : B₁), a ∉ Q ∧ (∀ i, i ∉ I → β (φ (x i)) ∣ g * a) ∧
      ∃ (l : ℕ) (F : Fin l → R) (D : Fin l → IntDerivation R) (h : R), (∀ i, F i ∈ RingHom.ker φ) ∧
        (∀ f ∈ RingHom.ker φ, h * f ∈ Ideal.span (Set.range F)) ∧ (∀ j, ∀ i ∈ I, (D j).1 (x i) = 0) ∧
        β (φ (h * jacobianDet D F)) ∣ g * a := by
    intro I
    induction I using Finset.strongInduction with
    | H I ih =>
      intro a₀ ha₀ hout
      obtain ⟨s, hs, e, he, hdvd⟩ := key I
      rcases hs with ⟨y, ⟨l, F, D, h, hF, hh, hD, rfl⟩, rfl⟩ | ⟨z, ⟨i, hi, rfl⟩, rfl⟩
      · refine ⟨I, a₀ * e, hmul _ _ ha₀ he, fun i hi => (hout i hi).trans ⟨e, by ring⟩, l, F, D, h, hF, hh,
          fun j i hi => hD j (x i) ⟨i, hi, rfl⟩, ?_⟩
        exact hdvd.trans ⟨a₀, by ring⟩
      · refine ih (I.erase i) (Finset.erase_ssubset hi) (a₀ * e) (hmul _ _ ha₀ he) ?_
        intro k hk
        by_cases hki : k = i
        · subst hki
          exact hdvd.trans ⟨a₀, by ring⟩
        · exact (hout k (fun h' => hk (Finset.mem_erase.2 ⟨hki, h'⟩))).trans ⟨e, by ring⟩
  exact main Finset.univ 1 ((Ideal.ne_top_iff_one Q).1 hQ) (fun i hi => absurd (Finset.mem_univ i) hi)

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction
