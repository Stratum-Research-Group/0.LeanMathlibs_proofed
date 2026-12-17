import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CharZeroLogResolution.AdmissibleSequencePropositions
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.InvertibleIdealStalks.InvertibleAt
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.BlowupComp
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.LocallyPrincipalBlowup.StrictLogResolution

namespace PrincipalTransformCartier

open Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction

theorem isInvertibleIdeal_of_span_eq_span_mul {O : Type u} [CommRing O] (c g : O) (B : Ideal O) (hg : g ∈ nonZeroDivisors O)
    (h : Ideal.span {g} = Ideal.span {c} * B) : IsInvertibleIdeal O B := by
  have hgm : g ∈ Ideal.span {c} * B := h ▸ Ideal.mem_span_singleton_self g
  obtain ⟨b, hb, hcb⟩ := Ideal.mem_span_singleton_mul.1 hgm
  rw [← hcb] at hg
  have hc : c ∈ nonZeroDivisors O := (mul_mem_nonZeroDivisors.1 hg).1
  have hbn : b ∈ nonZeroDivisors O := (mul_mem_nonZeroDivisors.1 hg).2
  refine ⟨b, hbn, le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).2 hb)⟩
  intro b' hb'
  have h1 : c * b' ∈ Ideal.span {g} := by
    rw [h]; exact Ideal.mem_span_singleton_mul.2 ⟨b', hb', rfl⟩
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 h1
  rw [Ideal.mem_span_singleton']
  refine ⟨r, ?_⟩
  have h2 : (r * b - b') * c = 0 := by
    have e : r * (c * b) = c * b' := by rw [hcb]; exact hr
    linear_combination e
  exact sub_eq_zero.1 ((mem_nonZeroDivisors_iff_right.1 hc) _ h2)

theorem isInvertibleIdeal_of_eq_mul {O : Type u} [CommRing O] (A B G : Ideal O) (hG : IsInvertibleIdeal O G) (hA : A = ⊤ ∨ IsInvertibleIdeal O A)
    (h : G = A * B) : IsInvertibleIdeal O B := by
  rcases hA with rfl | ⟨c, -, rfl⟩
  · rw [Ideal.top_mul] at h; exact h ▸ hG
  · obtain ⟨g, hg, rfl⟩ := hG
    exact isInvertibleIdeal_of_span_eq_span_mul c g B hg h

theorem isInvertibleAt_of_isLocallyGeneratedByNonZeroDivisor {Y : Scheme.{u}} {a : Y.IdealSheafData} (h : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor a) (y : Y) : IsInvertibleAt a y := by
  obtain ⟨U, f, hx, hf, hU⟩ := h y
  exact InvertibleIdealPullback.isInvertibleAt_of_eq_span_nonZeroDivisor a U f hf hU y hx

theorem isLocallyGeneratedByNonZeroDivisor_of_isPrincipalTransform {X' X : Scheme.{u}} [IsLocallyNoetherian X'] (f : X' ⟶ X) (C H : X.IdealSheafData)
    (H' : X'.IdealSheafData) (hf : Desingularization.Blowup.IsBlowupAlongIdealSheaf f C) (hH : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor H) (hT : IsPrincipalTransform f C H H') :
    Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor H' := by
  have hHf : Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor (H.comap f) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.BlowupCompIsBlowup.isLocallyGeneratedByNonZeroDivisor_comap_of_isBlowupAlongIdealSheaf hf hH
  refine (isInvertibleAt_iff_isEffectiveCartier X' H').1 fun x' => ?_
  refine isInvertibleIdeal_of_eq_mul _ _ _ (isInvertibleAt_of_isLocallyGeneratedByNonZeroDivisor hHf x') ?_ (hT x')
  split_ifs
  · exact Or.inr (isInvertibleAt_of_isLocallyGeneratedByNonZeroDivisor hf.1 x')
  · exact Or.inl rfl

theorem exists_mem_left_of_forall₂ {α β : Type*} {R : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ R l l')
    {b : β} (hb : b ∈ l') : ∃ a ∈ l, R a b := by
  induction h with
  | nil => simp at hb
  | cons hab _ ih =>
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨a, ha, hR⟩ := ih hb
      exact ⟨a, List.mem_cons_of_mem _ ha, hR⟩

end PrincipalTransformCartier

theorem admissibleSequenceIsEffectiveCartier_of_smooth (hS : AdmissibleSequenceSmooth.{u}) : AdmissibleSequenceIsEffectiveCartier.{u} := by
  intro k _ _ X p _ _ _ Z ι M Ex t ht hM hEx
  induction ht with
  | refl => exact ⟨hM, hEx⟩
  | @tail s t hs hst ih =>
    obtain ⟨-, hft, -, -⟩ := hS k X p Z ι M Ex t (hs.tail hst)
    have : IsLocallyNoetherian t.W := LocallyOfFiniteType.isLocallyNoetherian (t.π ≫ p)
    obtain ⟨C, f, hf, -, -, -, hTM, Ex', hTE, hE⟩ := hst
    refine ⟨fun i => PrincipalTransformCartier.isLocallyGeneratedByNonZeroDivisor_of_isPrincipalTransform f C _ _ hf (ih.1 i) (hTM i), fun D hD => ?_⟩
    rw [hE, List.mem_append, List.mem_singleton] at hD
    rcases hD with hD | rfl
    · obtain ⟨D₀, hD₀, hR⟩ := PrincipalTransformCartier.exists_mem_left_of_forall₂ hTE hD
      exact PrincipalTransformCartier.isLocallyGeneratedByNonZeroDivisor_of_isPrincipalTransform f C _ _ hf (ih.2 D₀ hD₀) hR
    · exact hf.1

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.CharacteristicZeroReduction
