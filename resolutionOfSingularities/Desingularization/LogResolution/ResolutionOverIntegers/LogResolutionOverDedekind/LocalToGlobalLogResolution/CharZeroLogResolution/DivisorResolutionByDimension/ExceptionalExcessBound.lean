import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.DivisorResolutionPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.PrincipalTransform
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.NormalCrossingsPositionOfSnc
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.PrincipalTransformExistence
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.SimpleNormalCrossings.SncIdealFamilyPrimeFactors
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.InvertibleIdealStalks.InvertibleAtComap
import Desingularization.HironakaResolution.Blowup.BlowupBasic
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.DerivativeIdeal.IdealSheafOrder
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.LocallyPrincipalBlowup.StrictLogResolution

namespace RadicalPowerPrincipalization

theorem eq_top_or_span_prime_of_isSncIdealFamily {O : Type u} [CommRing O] [IsLocalRing O] {J : Type} {H : J → Ideal O} (hs : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.IsSncIdealFamily O ⊤ H) (i : J) :
    H i = ⊤ ∨ ∃ z, Prime z ∧ H i = Ideal.span {z} := by
  have hreg : IsRegularLocalRing O := hs.1
  obtain ⟨n, z, hz, κ, h0, h1, -⟩ := StrictNormalCrossingPosition.exists_isRegularParameterSystem_of_isSncIdealFamily H hs
  rcases hk : κ i with _ | k
  · exact Or.inl (h0 i hk)
  · exact Or.inr ⟨z k, Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.SimpleNormalCrossingsComparison.prime_of_isRegularParameterSystem z hz k, h1 i k hk⟩

theorem eq_top_of_le_of_isSncIdealFamily {O : Type u} [CommRing O] [IsLocalRing O] {J : Type} {H : J → Ideal O} (hs : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.IsSncIdealFamily O ⊤ H) {i j : J}
    (hij : i ≠ j) (hle : H i ≤ H j) : H j = ⊤ := by
  have hreg : IsRegularLocalRing O := hs.1
  obtain ⟨n, z, hz, κ, h0, h1, hinj⟩ := StrictNormalCrossingPosition.exists_isRegularParameterSystem_of_isSncIdealFamily H hs
  rcases hk : κ j with _ | k
  · exact h0 j hk
  · rcases hk' : κ i with _ | k'
    · rw [h0 i hk'] at hle
      exact top_le_iff.1 hle
    · exfalso
      rw [h1 i k' hk', h1 j k hk, Ideal.span_singleton_le_span_singleton] at hle
      have hass := (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.SimpleNormalCrossingsComparison.prime_of_isRegularParameterSystem z hz k).associated_of_dvd
        (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.SimpleNormalCrossingsComparison.prime_of_isRegularParameterSystem z hz k') hle
      have hkk := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.SimpleNormalCrossingsComparison.eq_of_associated_of_isRegularParameterSystem z hz hass
      subst hkk
      exact hij (hinj i j k hk' hk)

open Classical in
theorem le_of_mul_le_of_eq_ite_le_mul {O : Type u} [CommRing O] [IsDomain O] (d I I'' W : Ideal O) (hd : d = ⊤ ∨ ∃ z, Prime z ∧ d = Ideal.span {z})
    (hI'' : ∃ g, I'' = Ideal.span {g}) (hI : I = (if I ≤ d then d else ⊤) * I'') (hW : d * W ≤ I) : W ≤ I'' := by
  rcases hd with rfl | ⟨z, hz, rfl⟩
  · rw [if_pos le_top, Ideal.top_mul] at hI
    rw [Ideal.top_mul] at hW
    exact hI ▸ hW
  · by_cases hle : I ≤ Ideal.span {z}
    · rw [if_pos hle] at hI
      rw [hI] at hW
      exact (Ideal.span_singleton_mul_right_mono hz.ne_zero).1 hW
    · rw [if_neg hle, Ideal.top_mul] at hI
      subst hI
      obtain ⟨g, rfl⟩ := hI''
      rw [Ideal.span_singleton_le_span_singleton] at hle
      intro w hw
      have h1 : z * w ∈ Ideal.span {g} := hW (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self z) hw)
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 h1
      rcases hz.dvd_or_dvd (Dvd.intro w hc) with h2 | ⟨c', rfl⟩
      · exact absurd h2 hle
      · rw [Ideal.mem_span_singleton]
        refine ⟨c', mul_left_cancel₀ hz.ne_zero ?_⟩
        rw [hc]; ring

open Classical in
theorem mul_eq_ite_le_mul_of_not_le {O : Type u} [CommRing O] (d A I I'' : Ideal O) (hd : d = ⊤ ∨ d.IsPrime) (hA : A ≤ d → d = ⊤)
    (hI : I = (if I ≤ d then d else ⊤) * I'') : A * I = (if A * I ≤ d then d else ⊤) * (A * I'') := by
  have hiff : A * I ≤ d ↔ I ≤ d := by
    rcases hd with rfl | hp
    · simp
    · rw [hp.mul_le]
      constructor
      · rintro (h | h)
        · exact absurd (hA h) hp.ne_top
        · exact h
      · exact Or.inr
  rw [if_congr hiff rfl rfl, mul_left_comm, ← hI]

theorem stalkIdeal_prod {X : Scheme.{u}} {κ : Type} (s : Finset κ) (P : κ → X.IdealSheafData) (x : X) :
    stalkIdeal (∏ j ∈ s, P j) x = ∏ j ∈ s, stalkIdeal (P j) x := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, Scheme.IdealSheafData.one_eq_top, PrincipalizationInvariant.stalkIdeal_top, Ideal.one_eq_top]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, PrincipalizationInvariant.stalkIdeal_mul, ih]

theorem le_of_stalkIdeal_le {Y : Scheme.{u}} {A B : Y.IdealSheafData} (h : ∀ x, stalkIdeal A x ≤ stalkIdeal B x) : A ≤ B := by
  rw [Scheme.IdealSheafData.le_def]
  intro U
  rw [U.2.ideal_le_iff]
  intro x hx
  rw [← Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.InvertibleIdealPullback.stalkIdeal_eq_map_germ A x U hx, ← Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.InvertibleIdealPullback.stalkIdeal_eq_map_germ B x U hx]
  exact h x

theorem exists_stalkIdeal_eq_span_singleton {X : Scheme.{u}} {I : X.IdealSheafData} (hI : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor I) (x : X) :
    ∃ g, stalkIdeal I x = Ideal.span {g} := by
  obtain ⟨U, f, hx, hf, hU⟩ := hI x
  obtain ⟨f', _, hf'⟩ := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.InvertibleIdealPullback.isInvertibleAt_of_eq_span_nonZeroDivisor I U f hf hU x hx
  exact ⟨f', hf'⟩

open Classical in
theorem isPrincipalTransform_id_iff {X : Scheme.{u}} (D H H' : X.IdealSheafData) :
    IsPrincipalTransform (𝟙 X) D H H' ↔
      ∀ x, stalkIdeal H x = (if stalkIdeal H x ≤ stalkIdeal D x then stalkIdeal D x else ⊤) * stalkIdeal H' x := by
  unfold IsPrincipalTransform
  rw [Scheme.IdealSheafData.comap_id, Scheme.IdealSheafData.comap_id]
  rfl

theorem exists_radical_pow_succ_le {W : Scheme.{u}} [IsNoetherian W] (K : W.IdealSheafData) : ∃ n : ℕ, K.radical ^ (n + 1) ≤ K := by
  have hn : ∀ U : W.affineOpens, ∃ n : ℕ, (K.ideal U).radical ^ n ≤ K.ideal U := fun U => by
    have := IsLocallyNoetherian.component_noetherian (X := W) U
    exact Ideal.exists_radical_pow_le_of_fg _ (IsNoetherian.noetherian _)
  choose n hn using hn
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun U : W.affineOpens => ((U.1 : W.Opens) : Set W))
    (fun U => U.1.isOpen) (fun x _ => by
      obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
        W.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
      exact Set.mem_iUnion.mpr ⟨⟨U, hU⟩, hxU⟩)
  refine ⟨s.sup n, ?_⟩
  refine Scheme.IdealSheafData.le_of_iSup_eq_top (ι := s) (fun i => i.1) ?_ ?_
  · rw [eq_top_iff]
    intro x _
    obtain ⟨U, hU, hxU⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨U, hU⟩, hxU⟩
  · intro i
    rw [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply, Scheme.IdealSheafData.radical_ideal]
    exact (Ideal.pow_le_pow_right ((Finset.le_sup i.2).trans (Nat.le_succ _))).trans (hn i.1)

theorem le_one {X : Scheme.{u}} (I : X.IdealSheafData) : I ≤ 1 := by
  rw [Scheme.IdealSheafData.one_eq_top]
  exact le_top

theorem prod_le_of_mem {X : Scheme.{u}} (L : List X.IdealSheafData) {D : X.IdealSheafData} (hD : D ∈ L) : L.prod ≤ D := by
  induction L with
  | nil => simp at hD
  | cons a L ih =>
    rw [List.prod_cons]
    rcases List.mem_cons.1 hD with rfl | h
    · exact mul_le_of_le_one_right' (le_one _)
    · exact (mul_le_of_le_one_left' (le_one _)).trans (ih h)

theorem exists_list_prod_le_of_support_subset_supportUnion {X : Scheme.{u}} [IsNoetherian X] {ι : Type} [Finite ι] (Ex : List X.IdealSheafData)
    (X' : ι → X.IdealSheafData) (h : ∀ i, ((X' i).support : Set X) ⊆ supportUnion Ex) :
    ∃ T : List X.IdealSheafData, (∀ D ∈ T, D ∈ Ex) ∧ ∀ i, T.prod ≤ X' i := by
  have h1 : ∀ i, Ex.prod ≤ (X' i).radical := by
    intro i
    rw [← Scheme.IdealSheafData.vanishingIdeal_support, ← Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal]
    intro x hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (h i hx)
    exact Scheme.IdealSheafData.support_antitone (prod_le_of_mem Ex (List.get_mem Ex j)) hj
  choose n hn using fun i => exists_radical_pow_succ_le (X' i)
  obtain ⟨m, hm⟩ := (Set.finite_range n).bddAbove
  refine ⟨(List.replicate (m + 1) Ex).flatten, ?_, ?_⟩
  · intro D hD
    obtain ⟨l, hl, hDl⟩ := List.mem_flatten.1 hD
    rw [List.eq_of_mem_replicate hl] at hDl
    exact hDl
  · intro i
    rw [List.prod_flatten, List.map_replicate, List.prod_replicate]
    calc Ex.prod ^ (m + 1) ≤ Ex.prod ^ (n i + 1) :=
          pow_le_pow_right_of_le_one' (le_one _) (Nat.succ_le_succ (hm ⟨i, rfl⟩))
      _ ≤ (X' i).radical ^ (n i + 1) := pow_le_pow_left' (h1 i) _
      _ ≤ X' i := hn i

theorem isSncIdealFamily_of_isSimpleNormalCrossingsBoundaryAt {X : Scheme.{u}} {ι : Type} {M : ι → X.IdealSheafData} {Ex : List X.IdealSheafData} {x : X} (h : IsSimpleNormalCrossingsBoundaryAt M Ex x) :
    Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.IsSncIdealFamily (X.presheaf.stalk x) ⊤ (fun j => stalkIdeal (Sum.elim M (fun e : Fin Ex.length => Ex.get e) j) x) := by
  have h0 := h
  unfold IsSimpleNormalCrossingsBoundaryAt Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.IsSncAt at h0
  rwa [PrincipalizationInvariant.stalkIdeal_top] at h0

theorem stalkIdeal_eq_top_or_of_sup_eq_top {X : Scheme.{u}} {A B : X.IdealSheafData} (h : A ⊔ B = ⊤) (x : X) : stalkIdeal A x = ⊤ ∨ stalkIdeal B x = ⊤ := by
  by_contra hc
  rw [not_or] at hc
  have h1 : stalkIdeal (A ⊔ B) x = stalkIdeal A x ⊔ stalkIdeal B x := by
    rw [PrincipalizationInvariant.stalkIdeal_eq_stalkIdeal, PrincipalizationInvariant.stalkIdeal_eq_stalkIdeal, PrincipalizationInvariant.stalkIdeal_eq_stalkIdeal, Desingularization.LogResolution.CharZeroEmbeddedResolution.stalkIdeal_sup]
  rw [h, PrincipalizationInvariant.stalkIdeal_top] at h1
  have h2 : stalkIdeal A x ⊔ stalkIdeal B x ≤ maximalIdeal _ :=
    sup_le (le_maximalIdeal hc.1) (le_maximalIdeal hc.2)
  rw [← h1] at h2
  exact (maximalIdeal.isMaximal _).ne_top (top_le_iff.1 h2)

theorem stalkIdeal_eq_top_or_prime_and_eq_top_of_le_of_mem {X : Scheme.{u}} {κ : Type} {P : κ → X.IdealSheafData} {Ex : List X.IdealSheafData} {x : X} (h : IsSimpleNormalCrossingsBoundaryAt P Ex x)
    {D : X.IdealSheafData} (hD : D ∈ Ex) :
    (stalkIdeal D x = ⊤ ∨ ∃ z, Prime z ∧ stalkIdeal D x = Ideal.span {z}) ∧
      (∀ j, stalkIdeal (P j) x ≤ stalkIdeal D x → stalkIdeal D x = ⊤) ∧
      ∀ H ∈ Ex, H ≠ D → stalkIdeal H x ≤ stalkIdeal D x → stalkIdeal D x = ⊤ := by
  obtain ⟨e, rfl⟩ := List.mem_iff_get.1 hD
  have hs := isSncIdealFamily_of_isSimpleNormalCrossingsBoundaryAt h
  refine ⟨eq_top_or_span_prime_of_isSncIdealFamily hs (Sum.inr e),
    fun j hj => eq_top_of_le_of_isSncIdealFamily hs (i := Sum.inl j) (j := Sum.inr e) Sum.inl_ne_inr hj, ?_⟩
  intro H hH hne hle
  obtain ⟨e', rfl⟩ := List.mem_iff_get.1 hH
  refine eq_top_of_le_of_isSncIdealFamily hs (i := Sum.inr e') (j := Sum.inr e) ?_ hle
  intro he
  rw [Sum.inr.injEq] at he
  exact hne (by rw [he])

open Classical in
theorem isPrincipalTransform_id_of_mem {X : Scheme.{u}} {κ : Type} {P : κ → X.IdealSheafData} {Ex : List X.IdealSheafData} (hs : ∀ w, IsSimpleNormalCrossingsBoundaryAt P Ex w)
    {D H : X.IdealSheafData} (hD : D ∈ Ex) (hH : H ∈ Ex) : IsPrincipalTransform (𝟙 X) D H (if H = D then ⊤ else H) := by
  rw [isPrincipalTransform_id_iff]
  intro x
  by_cases hHD : H = D
  · subst hHD
    rw [if_pos le_rfl, if_pos rfl, PrincipalizationInvariant.stalkIdeal_top, Ideal.mul_top]
  · rw [if_neg hHD]
    by_cases hle : stalkIdeal H x ≤ stalkIdeal D x
    · rw [if_pos hle, (stalkIdeal_eq_top_or_prime_and_eq_top_of_le_of_mem (hs x) hD).2.2 H hH hHD hle, Ideal.top_mul]
    · rw [if_neg hle, Ideal.top_mul]

end RadicalPowerPrincipalization

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction
