import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.DivisorResolutionPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.SncOfNormalCrossingsPosition
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.NormalCrossingsPositionOfSnc
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.SncPairLocus.OpenSncBoundaryLocus
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.InvertibleIdealStalks.InvertibleAtOpenImmersion
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.InvertibleIdealStalks.InvertibleAt
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.NewtonAlgebraization.SncIdealFamilyVerticalPrincipal
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.NewtonAlgebraization.SncIdealFamilyFlatDescent
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.LocallyPrincipalBlowup.StrictLogResolution

namespace SncKernelExtension

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction

theorem natCast_eq_of_add_one_eq_natCast {a : WithBot ℕ∞} {m : ℕ} (h : a + 1 = ((m + 1 : ℕ) : WithBot ℕ∞)) : (m : WithBot ℕ∞) = a := by
  induction a using WithBot.recBotCoe with
  | bot =>
    rw [WithBot.bot_add] at h
    exact absurd h.symm (WithBot.natCast_ne_bot _)
  | coe e =>
    induction e using ENat.recTopCoe with
    | top =>
      have h' : (⊤ : ℕ∞) + 1 = ((m + 1 : ℕ) : ℕ∞) := by exact_mod_cast h
      rw [top_add] at h'
      exact absurd h'.symm (ENat.natCast_ne_top _)
    | coe d =>
      have h' : d + 1 = m + 1 := by exact_mod_cast h
      have : d = m := by omega
      subst this
      norm_cast

theorem ringKrullDim_add_one_of_ker_eq_span {O O' : Type u} [CommRing O] [CommRing O'] [IsLocalRing O] [IsNoetherianRing O] (φ : O →+* O')
    (hφ : Function.Surjective φ) (t : O) (ht : t ∈ nonZeroDivisors O) (htm : t ∈ maximalIdeal O)
    (hk : RingHom.ker φ = Ideal.span {t}) : ringKrullDim O' + 1 = ringKrullDim O := by
  rw [← ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors ht htm, ← hk,
    ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hφ)]

theorem comap_maximalIdeal {O O' : Type u} [CommRing O] [CommRing O'] [IsLocalRing O] [IsLocalRing O'] (φ : O →+* O') [IsLocalHom φ] :
    (maximalIdeal O').comap φ = maximalIdeal O := by
  have h := (IsLocalRing.local_hom_TFAE φ).out 1 5
  exact h.mp ‹_›

theorem ringKrullDim_add_one_of_ker_eq_span_regularParameter {O O' : Type u} [CommRing O] [CommRing O'] [IsLocalRing O] [IsLocalRing O'] (φ : O →+* O')
    (hφ : Function.Surjective φ) (hreg : IsRegularLocalRing O) {n : ℕ} (z : Fin n → O)
    (hz : Desingularization.LogResolution.CharZeroEmbeddedResolution.IsRegularParameterSystem O n z) (k0 : Fin n) (hker : RingHom.ker φ = Ideal.span {z k0}) :
    ringKrullDim O' + 1 = ringKrullDim O := by
  have : IsDomain O := Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isDomain O
  have hprime := SncSubfamily.prime_of_isRegularParameterSystem z hz k0
  have hzm : z k0 ∈ maximalIdeal O := hz.1 ▸ Ideal.subset_span ⟨k0, rfl⟩
  exact ringKrullDim_add_one_of_ker_eq_span φ hφ (z k0) (mem_nonZeroDivisors_of_ne_zero hprime.ne_zero) hzm hker

theorem isSncIdealFamily_map_of_sumElim_ker {O O' : Type u} [CommRing O] [CommRing O'] [IsLocalRing O] [IsLocalRing O'] (φ : O →+* O') [IsLocalHom φ]
    (hφ : Function.Surjective φ) {κ : Type} (H : κ → Ideal O)
    (h : IsSncIdealFamily O ⊤ (Sum.elim (fun _ : Unit => RingHom.ker φ) H)) : IsSncIdealFamily O' ⊤ (fun j => (H j).map φ) := by
  classical
  have hreg := h.1
  obtain ⟨n, z, hz, e, h0, h1, hinj⟩ := StrictNormalCrossingPosition.exists_isRegularParameterSystem_of_isSncIdealFamily _ h
  have hkt : RingHom.ker φ ≠ ⊤ := RingHom.ker_ne_top φ
  obtain ⟨k0, hk0⟩ : ∃ k0, e (Sum.inl ()) = some k0 := by
    cases hh : e (Sum.inl ()) with
    | none => exact absurd (h0 _ hh) hkt
    | some k => exact ⟨k, rfl⟩
  have hker : RingHom.ker φ = Ideal.span {z k0} := h1 _ _ hk0
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := k0.pos; omega⟩
  have : IsNoetherianRing O' := isNoetherianRing_of_surjective O O' φ hφ
  have hdim := ringKrullDim_add_one_of_ker_eq_span_regularParameter φ hφ hreg z hz k0 hker
  have hz' : Desingularization.LogResolution.CharZeroEmbeddedResolution.IsRegularParameterSystem O' m (fun i => φ (z (k0.succAbove i))) := by
    refine ⟨?_, natCast_eq_of_add_one_eq_natCast (by rw [hdim, ← hz.2])⟩
    have hmax : maximalIdeal O' = (maximalIdeal O).map φ := by
      rw [← comap_maximalIdeal φ, Ideal.map_comap_of_surjective φ hφ]
    rw [hmax, ← hz.1, Ideal.map_span]
    apply le_antisymm
    · apply Ideal.span_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨_, ⟨_, rfl⟩, rfl⟩
    · rw [Ideal.span_le]
      rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      rcases eq_or_ne k k0 with rfl | hk
      · have h3 : φ (z k) = 0 := by
          rw [← RingHom.mem_ker, hker]
          exact Ideal.mem_span_singleton_self _
        rw [h3]
        exact zero_mem _
      · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hk
        exact Ideal.subset_span ⟨i, rfl⟩
  have hreg' := SncFlatDescent.isRegularLocalRing_of_isRegularParameterSystem hz'
  have hex : ∀ j, ∃ o : Option (Fin m), (o = none → e (Sum.inr j) = none) ∧
      ∀ i, o = some i → e (Sum.inr j) = some (k0.succAbove i) := by
    intro j
    cases hj : e (Sum.inr j) with
    | none => exact ⟨none, fun _ => rfl, fun i hi => by simp at hi⟩
    | some k =>
      have hk : k ≠ k0 := by
        rintro rfl
        exact absurd (hinj _ _ _ hj hk0) (by simp)
      obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hk
      exact ⟨some i, fun h => by simp at h, fun i' hi' => by rw [Option.some.inj hi']⟩
  choose e' he0 he1 using hex
  refine CoordinateSncFamily.isSncIdealFamily_of_isRegularParameterSystem hreg' _ hz' _ e' ?_ ?_ ?_
  · intro j hj
    have h4 := h0 _ (he0 j hj)
    simp only [Sum.elim_inr] at h4
    rw [h4]
    exact Ideal.map_top φ
  · intro j i hj
    have h4 := h1 _ _ (he1 j i hj)
    simp only [Sum.elim_inr] at h4
    rw [h4, Ideal.map_span, Set.image_singleton]
  · intro j j' i hj hj'
    exact Sum.inr.inj (hinj _ _ _ (he1 j i hj) (he1 j' i hj'))

theorem isSncIdealFamily_sumElim_ker_of_map {O O' : Type u} [CommRing O] [CommRing O'] [IsLocalRing O] [IsLocalRing O'] (φ : O →+* O') [IsLocalHom φ]
    (hφ : Function.Surjective φ) {κ : Type} (H : κ → Ideal O) (hP : IsSncIdealFamily O ⊤ (fun _ : Unit => RingHom.ker φ))
    (hH : ∀ j, (H j).IsPrincipal) (h : IsSncIdealFamily O' ⊤ (fun j => (H j).map φ)) :
    IsSncIdealFamily O ⊤ (Sum.elim (fun _ : Unit => RingHom.ker φ) H) := by
  classical
  have hreg := hP.1
  have hreg' := h.1
  obtain ⟨n, z, hz, e, h0, h1, -⟩ := StrictNormalCrossingPosition.exists_isRegularParameterSystem_of_isSncIdealFamily _ hP
  have hkt : RingHom.ker φ ≠ ⊤ := RingHom.ker_ne_top φ
  obtain ⟨k0, hk0⟩ : ∃ k0, e () = some k0 := by
    cases hh : e () with
    | none => exact absurd (h0 _ hh) hkt
    | some k => exact ⟨k, rfl⟩
  have hker : RingHom.ker φ = Ideal.span {z k0} := h1 _ _ hk0
  have hdim := ringKrullDim_add_one_of_ker_eq_span_regularParameter φ hφ hreg z hz k0 hker
  obtain ⟨m, w, hw, e', g0, g1, ginj⟩ := StrictNormalCrossingPosition.exists_isRegularParameterSystem_of_isSncIdealFamily _ h
  have : IsDomain O' := Desingularization.RegularLocalRings.Normality.IsRegularLocalRing.isDomain O'
  have hlift : ∀ i : Fin m, ∃ t : O, φ t = w i ∧ ∀ j, e' j = some i → H j = Ideal.span {t} := by
    intro i
    by_cases hj : ∃ j, e' j = some i
    · obtain ⟨j, hj⟩ := hj
      obtain ⟨g, hg⟩ := (hH j).principal
      have hg' : H j = Ideal.span {g} := hg
      have h2 : Ideal.span {φ g} = Ideal.span {w i} := by
        rw [← g1 j i hj, hg', Ideal.map_span, Set.image_singleton]
      obtain ⟨v, hv⟩ := Ideal.span_singleton_eq_span_singleton.mp h2
      obtain ⟨c, hc⟩ := hφ (v : O')
      have hcu : IsUnit c := by
        apply isUnit_of_map_unit φ
        rw [hc]
        exact v.isUnit
      refine ⟨g * c, by rw [map_mul, hc, hv], fun j' hj' => ?_⟩
      rw [ginj j' j i hj' hj, hg']
      exact (Ideal.span_singleton_mul_right_unit hcu g).symm
    · obtain ⟨t, ht⟩ := hφ (w i)
      exact ⟨t, ht, fun j hj' => absurd ⟨j, hj'⟩ hj⟩
  choose t ht1 ht2 using hlift
  have hZ : Desingularization.LogResolution.CharZeroEmbeddedResolution.IsRegularParameterSystem O (m + 1) (Fin.cons (z k0) t : Fin (m + 1) → O) := by
    refine ⟨?_, ?_⟩
    · have hr : Set.range w = φ '' Set.range t := by
        rw [← Set.range_comp]
        congr 1
        funext i
        exact (ht1 i).symm
      rw [Fin.range_cons, Ideal.span_insert, ← hker, ← comap_maximalIdeal φ, ← hw.1, hr, ← Ideal.map_span,
        Ideal.comap_map_of_surjective' φ hφ, sup_comm]
    · rw [← hdim, ← hw.2]
      push_cast
      rfl
  refine CoordinateSncFamily.isSncIdealFamily_of_isRegularParameterSystem hreg _ hZ _ (Sum.elim (fun _ => some 0) (fun j => (e' j).map Fin.succ)) ?_ ?_ ?_
  · rintro (⟨⟩ | j) hj
    · simp at hj
    · have hj' : e' j = none := by simpa using hj
      have h3 : (H j).map φ = ⊤ := g0 j hj'
      show H j = ⊤
      by_contra hne
      have hle : H j ≤ maximalIdeal O := le_maximalIdeal hne
      have h4 : (H j).map φ ≤ maximalIdeal O' := Ideal.map_le_iff_le_comap.2 (hle.trans (comap_maximalIdeal φ).ge)
      rw [h3] at h4
      exact (maximalIdeal.isMaximal O').ne_top (top_le_iff.1 h4)
  · rintro (⟨⟩ | j) k hj
    · have hk : (0 : Fin (m + 1)) = k := by simpa using hj
      subst hk
      simpa using hker
    · have hj' : ∃ i, e' j = some i ∧ Fin.succ i = k := by simpa [Option.map_eq_some_iff] using hj
      obtain ⟨i, hi, rfl⟩ := hj'
      simpa using ht2 i j hi
  · rintro (⟨⟩ | j) (⟨⟩ | j') k hj hj'
    · rfl
    · exfalso
      have hk : (0 : Fin (m + 1)) = k := by simpa using hj
      have hj2 : ∃ i, e' j' = some i ∧ Fin.succ i = k := by simpa [Option.map_eq_some_iff] using hj'
      obtain ⟨i, -, hi⟩ := hj2
      exact Fin.succ_ne_zero i (hi.trans hk.symm)
    · exfalso
      have hk : (0 : Fin (m + 1)) = k := by simpa using hj'
      have hj2 : ∃ i, e' j = some i ∧ Fin.succ i = k := by simpa [Option.map_eq_some_iff] using hj
      obtain ⟨i, -, hi⟩ := hj2
      exact Fin.succ_ne_zero i (hi.trans hk.symm)
    · have hj1 : ∃ i, e' j = some i ∧ Fin.succ i = k := by simpa [Option.map_eq_some_iff] using hj
      have hj2 : ∃ i, e' j' = some i ∧ Fin.succ i = k := by simpa [Option.map_eq_some_iff] using hj'
      obtain ⟨i, hi, rfl⟩ := hj1
      obtain ⟨i', hi', hii⟩ := hj2
      rw [Fin.succ_injective _ hii] at hi'
      rw [ginj j j' i hi hi']

theorem isSimpleNormalCrossingsBoundaryAt_nil_iff {X : Scheme.{u}} {ι : Type} (M : ι → X.IdealSheafData) (x : X) :
    IsSimpleNormalCrossingsBoundaryAt M [] x ↔ IsSncIdealFamily (X.presheaf.stalk x) ⊤ (fun i => stalkIdeal (M i) x) := by
  unfold IsSimpleNormalCrossingsBoundaryAt IsSncAt
  rw [SncLocusOpen.stalkIdeal_top]
  constructor
  · intro h
    exact SncSubfamily.isSncIdealFamily_comp_of_injective Sum.inl Sum.inl_injective h
  · intro h
    have hσ : Function.Injective (Sum.elim id (fun j => j.elim0) : ι ⊕ Fin 0 → ι) := by
      rintro (a | a) (b | b) hab
      · exact congrArg Sum.inl hab
      · exact b.elim0
      · exact a.elim0
      · exact a.elim0
    have h2 := SncSubfamily.isSncIdealFamily_comp_of_injective _ hσ h
    have h3 : (fun j : ι ⊕ Fin 0 => stalkIdeal (Sum.elim M
        (fun j : Fin ([] : List X.IdealSheafData).length => ([] : List X.IdealSheafData).get j) j) x) =
        fun j => stalkIdeal (M ((Sum.elim id (fun j => j.elim0) : ι ⊕ Fin 0 → ι) j)) x := by
      funext j
      rcases j with j | j
      · rfl
      · exact j.elim0
    have h4 : IsSncIdealFamily (X.presheaf.stalk x) ⊤ (fun j : ι ⊕ Fin 0 => stalkIdeal (Sum.elim M
        (fun j : Fin ([] : List X.IdealSheafData).length => ([] : List X.IdealSheafData).get j) j) x) := by
      rw [h3]
      exact h2
    exact h4

end SncKernelExtension

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction in
theorem sncIffRestrictionSnc : SncIffRestrictionSnc.{u} := by
  intro X _ P _ hP κ C hC _ y
  rw [SncKernelExtension.isSimpleNormalCrossingsBoundaryAt_nil_iff, SncKernelExtension.isSimpleNormalCrossingsBoundaryAt_nil_iff]
  have hφ : Function.Surjective (P.subschemeι.stalkMap y).hom := P.subschemeι.stalkMap_surjective y
  have hker : RingHom.ker (P.subschemeι.stalkMap y).hom = stalkIdeal P (P.subschemeι.base y) := InvertibleIdealStalks.ker_subschemeι_stalkMap P y
  have e1 : (fun i => stalkIdeal (Sum.elim (fun _ : Unit => P) C i) (P.subschemeι.base y)) =
      Sum.elim (fun _ : Unit => RingHom.ker (P.subschemeι.stalkMap y).hom)
        (fun j => stalkIdeal (C j) (P.subschemeι.base y)) := by
    funext i
    rcases i with i | i
    · exact hker.symm
    · rfl
  have e2 : (fun j => stalkIdeal ((C j).comap P.subschemeι) y) =
      fun j => (stalkIdeal (C j) (P.subschemeι.base y)).map (P.subschemeι.stalkMap y).hom :=
    funext fun j => InvertibleIdealPullback.stalkIdeal_comap _ _ _
  rw [e1, e2]
  refine ⟨SncKernelExtension.isSncIdealFamily_map_of_sumElim_ker _ hφ _, SncKernelExtension.isSncIdealFamily_sumElim_ker_of_map _ hφ _ ?_ ?_⟩
  · rw [hker]
    exact (SncKernelExtension.isSimpleNormalCrossingsBoundaryAt_nil_iff _ _).1 (hP _)
  · intro j
    obtain ⟨f, -, hf⟩ := (isInvertibleAt_iff_isEffectiveCartier X (C j)).2 (hC j) (P.subschemeι.base y)
    exact ⟨⟨f, hf⟩⟩

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction
