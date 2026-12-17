import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.DivisorResolutionPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.PrincipalTransform
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.InvertibleIdealStalks.InvertibleAtComap
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalStrictNormalCrossings.NormalCrossingsFamilyAtOfNormalCrossingsAt
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.LocallyPrincipalBlowup.StrictLogResolution

namespace SncSingletonMember

theorem span_singleton_eq_top_or_eq_of_isSncIdealFamily {O : Type u} [CommRing O] [IsLocalRing O] {ι : Type} {H : ι → Ideal O} (h : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.IsSncIdealFamily O ⊤ H) (i : ι)
    (f : O) (hle : H i ≤ Ideal.span {f}) : Ideal.span {f} = ⊤ ∨ Ideal.span {f} = H i := by
  classical
  obtain ⟨hreg, n, z, b, a, hz, hP, hH, c1, c2, _⟩ := h
  have : IsRegularLocalRing O := hreg
  have hpr : ∀ k, Prime (z k) := GlobalToLocalStrictNormalCrossings.prime_of_isRegularParameterSystem z hz
  have hb : ∀ k, b k = 0 := by
    intro k
    by_contra hk
    have hu : IsUnit (∏ k, z k ^ b k) := Ideal.span_singleton_eq_top.1 hP.symm
    have h1 : IsUnit (z k ^ b k) :=
      isUnit_of_dvd_unit (Finset.dvd_prod_of_mem (fun k => z k ^ b k) (Finset.mem_univ k)) hu
    exact (hpr k).not_isUnit ((isUnit_pow_iff hk).1 h1)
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
    have hHi : H i = Ideal.span {z k} := by rw [hH i, hprod]
    rw [hHi] at hle ⊢
    obtain ⟨c, hc⟩ := Ideal.span_singleton_le_span_singleton.1 hle
    rcases (hpr k).dvd_or_dvd (dvd_of_eq hc) with hd | ⟨d, hd⟩
    · exact Or.inr (le_antisymm (Ideal.span_singleton_le_span_singleton.2 hd) hle)
    · left
      rw [Ideal.span_singleton_eq_top]
      have h2 : z k * 1 = z k * (f * d) := by
        rw [mul_one]
        calc z k = f * c := hc
          _ = f * (z k * d) := by rw [hd]
          _ = z k * (f * d) := by ring
      have h3 : 1 = f * d := mul_left_cancel₀ (hpr k).ne_zero h2
      exact IsUnit.of_mul_eq_one d h3.symm
  · left
    have h0 : ∀ k, a i k = 0 := fun k => by
      by_contra hk
      exact hex ⟨k, hk⟩
    have hHi : H i = ⊤ := by
      rw [hH i]
      simp [h0]
    rw [hHi] at hle
    exact top_le_iff.1 hle

theorem stalkIdeal_mono {X : Scheme.{u}} {I J : X.IdealSheafData} (h : I ≤ J) (x : X) : stalkIdeal I x ≤ stalkIdeal J x := by
  rw [PrincipalizationInvariant.stalkIdeal_eq_stalkIdeal, PrincipalizationInvariant.stalkIdeal_eq_stalkIdeal]
  exact Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal_mono h x

end SncSingletonMember

open Classical in
theorem sncBoundaryOfDivisorsOfMembers : SncBoundaryOfDivisorsOfMembers.{u} := by
  intro X ι κ M Ex N g hg hN hle x h
  have h' : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.IsSncIdealFamily (X.presheaf.stalk x) ⊤ (fun j => stalkIdeal (Sum.elim M (fun e : Fin Ex.length => Ex.get e) j) x) := by
    have h0 := h
    unfold IsSimpleNormalCrossingsBoundaryAt Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.IsSncAt at h0
    rwa [PrincipalizationInvariant.stalkIdeal_top] at h0
  have key : ∀ j, stalkIdeal (N j) x = ⊤ ∨ stalkIdeal (N j) x = stalkIdeal (Sum.elim M (fun e => Ex.get e) (g j)) x := by
    intro j
    obtain ⟨U, f, hx, hf, hU⟩ := hN j x
    obtain ⟨f', _, hf'⟩ := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.InvertibleIdealPullback.isInvertibleAt_of_eq_span_nonZeroDivisor (N j) U f hf hU x hx
    have h1 := SncSingletonMember.stalkIdeal_mono (hle j) x
    rw [hf'] at h1 ⊢
    exact SncSingletonMember.span_singleton_eq_top_or_eq_of_isSncIdealFamily h' (g j) f' h1
  refine PrincipalizationInvariant.isSncIdealFamily_of_reindex (ι := ι ⊕ Fin Ex.length)
    (fun j => match j with
      | Sum.inl j => if stalkIdeal (N j) x = ⊤ then none else some (g j)
      | Sum.inr _ => none) ?_ ?_ ?_ h
  · rintro (j | e) (j' | e') c h1 h2
    · by_cases t1 : stalkIdeal (N j) x = ⊤
      · simp [t1] at h1
      · by_cases t2 : stalkIdeal (N j') x = ⊤
        · simp [t2] at h2
        · simp only [t1, t2, if_false, Option.some.injEq] at h1 h2
          rw [hg (h1.trans h2.symm)]
    · exact absurd e'.2 (by simp)
    · exact absurd e.2 (by simp)
    · exact absurd e.2 (by simp)
  · rintro (j | e) h1
    · by_cases t1 : stalkIdeal (N j) x = ⊤
      · exact t1
      · simp [t1] at h1
    · exact absurd e.2 (by simp)
  · rintro (j | e) c h1
    · by_cases t1 : stalkIdeal (N j) x = ⊤
      · simp [t1] at h1
      · simp only [t1, if_false, Option.some.injEq] at h1
        subst h1
        exact (key j).resolve_left t1
    · exact absurd e.2 (by simp)

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction
