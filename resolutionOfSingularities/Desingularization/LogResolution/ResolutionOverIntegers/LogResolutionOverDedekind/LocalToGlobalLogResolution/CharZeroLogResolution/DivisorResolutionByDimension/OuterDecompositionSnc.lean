import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.DivisorResolutionPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.DivisorResolutionByDimension.SncBoundarySubfamily
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.NewtonAlgebraization.SncIdealFamilyVerticalPrincipal
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.InvertibleIdealStalks.StalkGeneralization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.PrincipalTransformUniqueness
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.LocallyPrincipalBlowup.StrictLogResolution

namespace SncStalkIdealProducts

theorem not_le_maximalIdeal_sq {O : Type u} [CommRing O] [IsLocalRing O] {ι : Type} {H : ι → Ideal O} (h : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.IsSncIdealFamily O ⊤ H) (i : ι) :
    ¬ H i ≤ maximalIdeal O ^ 2 := by
  classical
  obtain ⟨hreg, n, z, b, a, hz, hP, hH, c1, c2, _⟩ := h
  have : IsRegularLocalRing O := hreg
  have hzm : ∀ k, z k ∈ maximalIdeal O := fun k => hz.1 ▸ Ideal.subset_span ⟨k, rfl⟩
  have hb : ∀ k, b k = 0 := by
    intro k
    by_contra hk
    have hu : IsUnit (∏ k, z k ^ b k) := Ideal.span_singleton_eq_top.1 hP.symm
    have h1 : IsUnit (z k ^ b k) :=
      isUnit_of_dvd_unit (Finset.dvd_prod_of_mem (fun k => z k ^ b k) (Finset.mem_univ k)) hu
    exact (mem_maximalIdeal _).mp (hzm k) ((isUnit_pow_iff hk).1 h1)
  intro hle
  by_cases hex : ∃ k, a i k ≠ 0
  · obtain ⟨k, hk⟩ := hex
    have hak : a i k = 1 := by
      have := c1 i k (hb k)
      omega
    have hprod : ∏ k', z k' ^ a i k' = z k := by
      rw [Finset.prod_eq_single k]
      · rw [hak, pow_one]
      · intro k' _ hne
        have : a i k' = 0 := by
          by_contra h0
          exact hne (c2 i k' k (hb k') (hb k) h0 hk)
        rw [this, pow_zero]
      · intro hn
        exact absurd (Finset.mem_univ k) hn
    have hmem : z k ∈ H i := by
      rw [hH i, hprod]
      exact Ideal.mem_span_singleton_self _
    exact IsRegularLocalRing.notMem_maximalIdeal_sq z hzm (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.SncSubfamily.linearIndependent_toCotangent_of_isRegularParameterSystem z hz hzm) k (hle hmem)
  · have h0 : ∀ k, a i k = 0 := fun k => by
      by_contra hk
      exact hex ⟨k, hk⟩
    have hHi : H i = ⊤ := by
      rw [hH i]
      simp [h0]
    rw [hHi] at hle
    have h1 : (1 : O) ∈ maximalIdeal O := Ideal.pow_le_self two_ne_zero (hle Submodule.mem_top)
    exact (Ideal.ne_top_iff_one _).1 (maximalIdeal.isMaximal O).ne_top h1

theorem stalkIdeal_prod_mul_le {X : Scheme.{u}} {κ : Type} (P : κ → X.IdealSheafData) (s : Finset κ) (R : X.IdealSheafData) {j : κ} (hj : j ∈ s)
    (x : X) : stalkIdeal ((∏ j ∈ s, P j) * R) x ≤ stalkIdeal (P j) x := by
  classical
  rw [PrincipalizationInvariant.stalkIdeal_mul, ← Finset.mul_prod_erase s P hj, PrincipalizationInvariant.stalkIdeal_mul]
  exact Ideal.mul_le_left.trans Ideal.mul_le_left

theorem stalkIdeal_prod_mul_le_mul {X : Scheme.{u}} {κ : Type} (P : κ → X.IdealSheafData) (s : Finset κ) (R : X.IdealSheafData) {a b : κ} (ha : a ∈ s)
    (hb : b ∈ s) (hab : a ≠ b) (x : X) :
    stalkIdeal ((∏ j ∈ s, P j) * R) x ≤ stalkIdeal (P a) x * stalkIdeal (P b) x := by
  classical
  have hb' : b ∈ s.erase a := Finset.mem_erase.2 ⟨hab.symm, hb⟩
  rw [PrincipalizationInvariant.stalkIdeal_mul, ← Finset.mul_prod_erase s P ha, ← Finset.mul_prod_erase (s.erase a) P hb', PrincipalizationInvariant.stalkIdeal_mul, PrincipalizationInvariant.stalkIdeal_mul,
    ← mul_assoc]
  exact Ideal.mul_le_left.trans Ideal.mul_le_left

theorem isSncIdealFamily_top_of_isSimpleNormalCrossingsBoundaryAt {X : Scheme.{u}} {ι : Type} {M : ι → X.IdealSheafData} {Ex : List X.IdealSheafData} {x : X} (h : IsSimpleNormalCrossingsBoundaryAt M Ex x) :
    Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.IsSncIdealFamily (X.presheaf.stalk x) ⊤ (fun j => stalkIdeal (Sum.elim M (fun e : Fin Ex.length => Ex.get e) j) x) := by
  have h0 := h
  unfold IsSimpleNormalCrossingsBoundaryAt Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.IsSncAt at h0
  rwa [PrincipalizationInvariant.stalkIdeal_top] at h0

open Classical in
theorem stalkIdeal_eq_top_or_of_same_member {X : Scheme.{u}} {ι : Type} {B : ι → X.IdealSheafData} {N : ℕ} {P : Fin N → X.IdealSheafData} {σ : Fin N → ι}
    {R : ι → X.IdealSheafData} (hB : ∀ i, B i = (∏ j ∈ Finset.univ.filter (fun j => σ j = i), P j) * R i) {x : X}
    (h : IsSimpleNormalCrossingsBoundaryAt B [] x) {a b : Fin N} (hab : a ≠ b) (hσ : σ a = σ b) : stalkIdeal (P a) x = ⊤ ∨ stalkIdeal (P b) x = ⊤ := by
  by_contra hc
  push Not at hc
  refine not_le_maximalIdeal_sq (isSncIdealFamily_top_of_isSimpleNormalCrossingsBoundaryAt h) (Sum.inl (σ a)) ?_
  show stalkIdeal (B (σ a)) x ≤ _
  rw [hB (σ a), sq]
  have ha : a ∈ Finset.univ.filter (fun j => σ j = σ a) := Finset.mem_filter.2 ⟨Finset.mem_univ a, rfl⟩
  have hb : b ∈ Finset.univ.filter (fun j => σ j = σ a) := Finset.mem_filter.2 ⟨Finset.mem_univ b, hσ.symm⟩
  exact (stalkIdeal_prod_mul_le_mul P _ (R (σ a)) ha hb hab x).trans (Ideal.mul_mono (le_maximalIdeal hc.1) (le_maximalIdeal hc.2))

end SncStalkIdealProducts

open Classical in
theorem outerDecompositionSnc : OuterDecompositionSnc.{u} := by
  intro X _ ι B N P σ R hP _ _ hB
  refine ⟨fun x h => ?_, fun a b hab hσ x hx h => ?_⟩
  · have h' := SncStalkIdealProducts.isSncIdealFamily_top_of_isSimpleNormalCrossingsBoundaryAt h
    have key : ∀ j, stalkIdeal (P j) x = ⊤ ∨ stalkIdeal (P j) x = stalkIdeal (B (σ j)) x := by
      intro j
      obtain ⟨e, _, he⟩ := PrincipalTransformUniqueness.exists_nonZeroDivisor_stalkIdeal_eq_span (hP j).1 x
      have h1 : stalkIdeal (B (σ j)) x ≤ stalkIdeal (P j) x := by
        rw [hB (σ j)]
        have hj : j ∈ Finset.univ.filter (fun j' => σ j' = σ j) := Finset.mem_filter.2 ⟨Finset.mem_univ j, rfl⟩
        exact SncStalkIdealProducts.stalkIdeal_prod_mul_le P _ (R (σ j)) hj x
      rw [he] at h1 ⊢
      exact SncSingletonMember.span_singleton_eq_top_or_eq_of_isSncIdealFamily h' (Sum.inl (σ j)) e h1
    refine PrincipalizationInvariant.isSncIdealFamily_of_reindex (ι := ι ⊕ Fin ([] : List X.IdealSheafData).length)
      (fun j => match j with
        | Sum.inl j => if stalkIdeal (P j) x = ⊤ then none else some (Sum.inl (σ j))
        | Sum.inr _ => none) ?_ ?_ ?_ h
    · rintro (j | e) (j' | e') c h1 h2
      · by_cases t1 : stalkIdeal (P j) x = ⊤
        · simp [t1] at h1
        · by_cases t2 : stalkIdeal (P j') x = ⊤
          · simp [t2] at h2
          · simp only [t1, t2, if_false, Option.some.injEq] at h1 h2
            have hσ : σ j = σ j' := Sum.inl_injective (h1.trans h2.symm)
            by_contra hne
            have hne' : j ≠ j' := fun e => hne (by rw [e])
            rcases SncStalkIdealProducts.stalkIdeal_eq_top_or_of_same_member hB h hne' hσ with t | t
            · exact t1 t
            · exact t2 t
      · exact absurd e'.2 (by simp)
      · exact absurd e.2 (by simp)
      · exact absurd e.2 (by simp)
    · rintro (j | e) h1
      · by_cases t1 : stalkIdeal (P j) x = ⊤
        · exact t1
        · simp [t1] at h1
      · exact absurd e.2 (by simp)
    · rintro (j | e) c h1
      · by_cases t1 : stalkIdeal (P j) x = ⊤
        · simp [t1] at h1
        · simp only [t1, if_false, Option.some.injEq] at h1
          subst h1
          exact (key j).resolve_left t1
      · exact absurd e.2 (by simp)
  · rcases SncStalkIdealProducts.stalkIdeal_eq_top_or_of_same_member hB h hab hσ with t | t
    · exact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.memSupportIffStalkIdealNeTop X (P a) x).1 hx.1 t
    · exact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.memSupportIffStalkIdealNeTop X (P b) x).1 hx.2 t

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction
