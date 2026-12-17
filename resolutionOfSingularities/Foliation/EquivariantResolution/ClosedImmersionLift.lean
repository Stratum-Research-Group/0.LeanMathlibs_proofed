import Mathlib
import Foliation.EquivariantResolution.DivisorReductionStatements
import Foliation.EquivariantResolution.DerivationSheaf
import Foliation.EquivariantResolution.DerivationLiftLocalIso
import Foliation.EquivariantResolution.MarkedPreservation
import Foliation.EquivariantResolution.EquivariantHypothesisOfSteps

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite

set_option linter.style.haveILetI false

namespace Foliation.EquivariantResolution

open Statement Hironaka

section Congr

variable {k : Type u} [Field k]

theorem schemeDerivation_der_map_zero {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)} (θ : SchemeDerivation k X p)
    (U : X.affineOpens) : θ.der U 0 = 0 := by
  have h := (θ.isElementaryDerivation_der U).1 0 0
  rw [add_zero] at h
  simpa using h

theorem isLift_congr_der {X Y : Scheme.{u}} {p p' : X ⟶ Spec (CommRingCat.of k)} {q q' : Y ⟶ Spec (CommRingCat.of k)}
    {f : Y ⟶ X} {θ : SchemeDerivation k X p} {θ' : SchemeDerivation k X p'} {η : SchemeDerivation k Y q}
    {η' : SchemeDerivation k Y q'} (hθ : θ.der = θ'.der) (hη : η.der = η'.der) (h : η.IsLift f θ) :
    η'.IsLift f θ' := by
  intro U V e a
  rw [← hθ, ← hη]
  exact h U V e a

theorem isLift_of_hom_eq {X Y : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k)}
    {f f' : Y ⟶ X} (hf : f = f') {θ : SchemeDerivation k X p} {η : SchemeDerivation k Y q}
    (h : η.IsLift f θ) : η.IsLift f' θ := by
  subst hf
  exact h

theorem preserves_congr_der {X : Scheme.{u}} {p p' : X ⟶ Spec (CommRingCat.of k)} {θ : SchemeDerivation k X p}
    {θ' : SchemeDerivation k X p'} (hθ : θ.der = θ'.der) {I : X.IdealSheafData} (h : θ.Preserves I) :
    θ'.Preserves I := by
  intro U a ha
  rw [← hθ]
  exact h U a ha

end Congr

theorem liftPreservesKer : LiftPreservesKer.{u} := by
  intro k _ X Y p q f _ θ θY hl U a ha
  rw [Scheme.Hom.ker_apply, RingHom.mem_ker] at ha ⊢
  apply sections_ext_of_locally_eq
  intro y hy
  obtain ⟨W, hyW, hW⟩ := exists_affineOpen_mem_le hy
  refine ⟨W.1, hW, hyW, ?_⟩
  have e : ∀ x, (Y.presheaf.map (homOfLE hW).op).hom ((f.app U.1).hom x) = (f.appLE U.1 W.1 hW).hom x := by
    intro x
    rw [Scheme.Hom.appLE, CommRingCat.comp_apply]
  rw [e, map_zero, ← hl U W hW a, ← e, ha, map_zero, schemeDerivation_der_map_zero]

theorem surjective_appLE_and_ker_of_isClosedImmersion {X S : Scheme.{u}} (f : S ⟶ X) [IsClosedImmersion f] (U : X.affineOpens) (V : S.Opens)
    (hV : V = f ⁻¹ᵁ U.1) (e : V ≤ f ⁻¹ᵁ U.1) :
    Function.Surjective (f.appLE U.1 V e).hom ∧ RingHom.ker (f.appLE U.1 V e).hom = f.ker.ideal U := by
  subst hV
  rw [Scheme.Hom.appLE_eq_app]
  exact ⟨f.app_surjective U.1 U.2, (Scheme.Hom.ker_apply f U).symm⟩

theorem existsUniqueLiftToClosedImmersion : ExistsUniqueLiftToClosedImmersion.{u} := by
  intro k _ X S p f _ θ hpres
  have hB : ∀ (V : S.affineOpens) (y : S), y ∈ V.1 →
      ∃ W : S.affineOpens, (∃ U : X.affineOpens, W.1 = f ⁻¹ᵁ U.1) ∧
        y ∈ W.1 ∧ W.1 ≤ V.1 := by
    intro V y hy
    obtain ⟨O, hO, hOV⟩ := f.isClosedEmbedding.isInducing.isOpen_iff.mp V.1.isOpen
    have hyO : f.base y ∈ (⟨O, hO⟩ : X.Opens) := by
      show y ∈ f.base ⁻¹' O
      rw [hOV]
      exact hy
    obtain ⟨U, hyU, hUO⟩ := exists_affineOpen_mem_le hyO
    refine ⟨⟨f ⁻¹ᵁ U.1, U.2.preimage _⟩, ⟨U, rfl⟩, hyU, ?_⟩
    intro z hz
    show z ∈ (V.1 : Set S)
    rw [← hOV]
    exact hUO hz
  have key : ∀ W : S.affineOpens, (∃ U : X.affineOpens, W.1 = f ⁻¹ᵁ U.1) →
      ∃ (U : X.affineOpens) (hWU : W.1 = f ⁻¹ᵁ U.1) (e : W.1 ≤ f ⁻¹ᵁ U.1),
        Function.Surjective (f.appLE U.1 W.1 e).hom ∧
        RingHom.ker (f.appLE U.1 W.1 e).hom = f.ker.ideal U :=
    fun W ⟨U, hU⟩ => ⟨U, hU, hU.le, surjective_appLE_and_ker_of_isClosedImmersion f U W.1 hU hU.le⟩
  choose Uo hWU eo hso hko using key
  have hkerp : ∀ W hW a, (f.appLE (Uo W hW).1 W.1 (eo W hW)).hom a = 0 →
      (f.appLE (Uo W hW).1 W.1 (eo W hW)).hom (θ.der (Uo W hW) a) = 0 := by
    intro W hW a ha
    rw [← RingHom.mem_ker, hko] at ha ⊢
    exact hpres _ a ha
  have qd := fun (W : S.affineOpens) (hW : ∃ U : X.affineOpens, W.1 = f ⁻¹ᵁ U.1) =>
    exists_der_quotient_of_surjective (f.appLE (Uo W hW).1 W.1 (eo W hW)).hom (hso W hW) (θ.der (Uo W hW))
      (θ.isElementaryDerivation_der (Uo W hW)).1 (θ.isElementaryDerivation_der (Uo W hW)).2.1 (hkerp W hW)
  let δ : ∀ W : S.affineOpens, (∃ U : X.affineOpens, W.1 = f ⁻¹ᵁ U.1) →
      Γ(S, W.1) → Γ(S, W.1) := fun W hW b =>
    (f.appLE (Uo W hW).1 W.1 (eo W hW)).hom
      (θ.der (Uo W hW) (Function.surjInv (hso W hW) b))
  refine existsUnique_lift_of_affineBasis f θ _ hB δ ?_ ?_ ?_
  · intro W hW
    refine ⟨(qd W hW).2.1, (qd W hW).2.2, fun c => ?_⟩
    show (f.appLE (Uo W hW).1 W.1 (eo W hW)).hom (θ.der (Uo W hW) (Function.surjInv (hso W hW)
      (Hironaka.sectionsAlgebraMap k (f ≫ p) W.1 c))) = 0
    rw [← appLE_sectionsAlgebraMap k p f (eo W hW) c, (qd W hW).1, (θ.isElementaryDerivation_der (Uo W hW)).2.2, map_zero]
  · intro W hW U' e' a'
    obtain ⟨a, ha⟩ := hso W hW ((f.appLE U'.1 W.1 e').hom a')
    show (f.appLE (Uo W hW).1 W.1 (eo W hW)).hom (θ.der (Uo W hW) (Function.surjInv (hso W hW)
      ((f.appLE U'.1 W.1 e').hom a'))) = _
    rw [← ha, (qd W hW).1]
    apply sections_ext_of_locally_eq
    intro y hy
    have hyU : f.base y ∈ (Uo W hW).1 ⊓ U'.1 := ⟨eo W hW hy, e' hy⟩
    obtain ⟨D, hyD, hD⟩ := exists_affineOpen_mem_le hyU
    have hDU : D.1 ≤ (Uo W hW).1 := hD.trans inf_le_left
    have hDU' : D.1 ≤ U'.1 := hD.trans inf_le_right
    have hW' : f ⁻¹ᵁ D.1 ≤ W.1 := by
      rw [hWU W hW]
      exact fun z hz => hDU hz
    refine ⟨f ⁻¹ᵁ D.1, hW', hyD, ?_⟩
    have eD : f ⁻¹ᵁ D.1 ≤ f ⁻¹ᵁ D.1 := le_rfl
    rw [presheafMap_appLE, presheafMap_appLE, ← appLE_presheafMap_homOfLE f hDU eD, ← appLE_presheafMap_homOfLE f hDU' eD,
      ← θ.map_restrict (Uo W hW) D hDU, ← θ.map_restrict U' D hDU']
    have hk : (f.appLE D.1 (f ⁻¹ᵁ D.1) eD).hom
        ((X.presheaf.map (homOfLE hDU).op).hom a - (X.presheaf.map (homOfLE hDU').op).hom a') = 0 := by
      rw [map_sub, appLE_presheafMap_homOfLE, appLE_presheafMap_homOfLE, sub_eq_zero, ← presheafMap_appLE f (eo W hW) hW',
        ← presheafMap_appLE f e' hW', ha]
    have hkD := (surjective_appLE_and_ker_of_isClosedImmersion f D (f ⁻¹ᵁ D.1) rfl eD).2
    rw [← RingHom.mem_ker, hkD] at hk
    have hθk := hpres D _ hk
    rw [← hkD, RingHom.mem_ker, (θ.isElementaryDerivation_der D).map_sub, map_sub, sub_eq_zero] at hθk
    exact hθk
  · intro W hW
    exact ⟨Uo W hW, eo W hW, hso W hW⟩

theorem isLiftCancelClosedImmersion : IsLiftCancelClosedImmersion.{u} := by
  intro k _ X S Y p q r f _ g θ θbar η hf hη U V e a
  apply sections_ext_of_locally_eq
  intro y hy
  have hgy : g.base y ∈ U.1 := e hy
  obtain ⟨O, hO, hOU⟩ := f.isClosedEmbedding.isInducing.isOpen_iff.mp U.1.isOpen
  have hfO : f.base (g.base y) ∈ (⟨O, hO⟩ : X.Opens) := by
    show g.base y ∈ f.base ⁻¹' O
    rw [hOU]
    exact hgy
  obtain ⟨U', hyU', hU'O⟩ := exists_affineOpen_mem_le hfO
  let U'' : S.affineOpens := ⟨f ⁻¹ᵁ U'.1, U'.2.preimage f⟩
  have hU''U : U''.1 ≤ U.1 := fun z hz => by
    show z ∈ (U.1 : Set S)
    rw [← hOU]
    exact hU'O hz
  obtain ⟨W, hyW, hW⟩ := exists_affineOpen_mem_le (show y ∈ V.1 ⊓ g ⁻¹ᵁ U''.1 from ⟨hy, hyU'⟩)
  have hWV : W.1 ≤ V.1 := hW.trans inf_le_left
  have hWU'' : W.1 ≤ g ⁻¹ᵁ U''.1 := hW.trans inf_le_right
  refine ⟨W.1, hWV, hyW, ?_⟩
  rw [← η.map_restrict V W hWV, presheafMap_appLE, presheafMap_appLE]
  obtain ⟨b, hb⟩ := f.app_surjective U'.1 U'.2 ((S.presheaf.map (homOfLE hU''U).op).hom a)
  have hfa : ∀ x, (f.app U'.1).hom x = (f.appLE U'.1 U''.1 le_rfl).hom x := by
    intro x
    rw [Scheme.Hom.appLE_eq_app]
  have hcomp : ∀ x, (g.appLE U''.1 W.1 hWU'').hom ((f.app U'.1).hom x) =
      ((g ≫ f).appLE U'.1 W.1 hWU'').hom x := by
    intro x
    rw [hfa, ← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]
  rw [← appLE_presheafMap_homOfLE g hU''U hWU'' a, ← appLE_presheafMap_homOfLE g hU''U hWU'' (θbar.der U a), ← θbar.map_restrict U U'' hU''U a,
    ← hb, hcomp, hη U' W hWU'' b, ← hcomp, hfa, hfa, hf U' U'' le_rfl b]

theorem liftsAlongEmptyBlowupSeq : LiftsAlongEmptyBlowupSeq.{u} := by
  intro k _ X p θ
  have hs : ∀ i, (emptyBlowupSeq X).structMap i ≫ p = p := by
    intro i
    simp only [BlowupSeq.structMap, BlowupSeq.down, emptyBlowupSeq]
    erw [Category.id_comp]
  refine ⟨fun i => withStructMap (hs i) θ, ?_, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  have h := isLift_derivationIdComp_id p θ
  exact isLift_congr_der rfl rfl h

end Foliation.EquivariantResolution
