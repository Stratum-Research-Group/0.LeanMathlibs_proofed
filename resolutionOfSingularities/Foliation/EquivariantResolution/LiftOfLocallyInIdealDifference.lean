import Mathlib
import Foliation.EquivariantResolution.OrderReductionStageSpec
import Foliation.EquivariantResolution.ConcatLift
import Foliation.EquivariantResolution.BlowupLift
import Foliation.EquivariantResolution.MaxContactLemma
import Foliation.EquivariantResolution.DerivationSheaf
import Foliation.EquivariantResolution.DerivationLiftLocalIso
import ResolutionCharZero.Derivations.CenterOrderCompare
import ResolutionCharZero.Derivations.SmoothDerivBaseChange
import ResolutionCharZero.Charts.BlowupSmoothness
import ResolutionCharZero.Charts.ControlledTransform

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite

namespace Foliation.EquivariantResolution

open Statement Hironaka

theorem locallyInIdealDerivations_of_surjective_openImmersion {k : Type u} [Field k] {A B : Scheme.{u}} {q : B ⟶ Spec (CommRingCat.of k)}
    (g : A ⟶ B) [IsOpenImmersion g] (hg : Function.Surjective g.base)
    (θA : SchemeDerivation k A (g ≫ q)) (θB : SchemeDerivation k B q) (hl : θA.IsLift g θB)
    (N : B.IdealSheafData) (hN : LocallyInIdealDerivations θA (N.comap g)) : LocallyInIdealDerivations θB N := by
  intro x
  obtain ⟨y, rfl⟩ := hg x
  obtain ⟨U', hyU', n, a, d, ha, hd, hsum⟩ := hN y
  let O : B.affineOpens := ⟨g ''ᵁ U'.1, U'.2.image_of_isOpenImmersion g⟩
  have e : U'.1 ≤ g ⁻¹ᵁ O.1 := fun z hz => ⟨z, hz, rfl⟩
  have hφ : g.appLE O.1 U'.1 e = (g.appIso U'.1).hom := by
    rw [Scheme.Hom.appIso_hom']
  have hbij : Function.Bijective (g.appLE O.1 U'.1 e).hom := by
    rw [hφ]
    exact (g.appIso U'.1).commRingCatIsoToRingEquiv.bijective
  let φ := RingEquiv.ofBijective (g.appLE O.1 U'.1 e).hom hbij
  have φa : ∀ s, φ s = (g.appLE O.1 U'.1 e).hom s := fun _ => rfl
  refine ⟨O, ⟨y, hyU', rfl⟩, n, fun l => φ.symm (a l), fun l s => φ.symm (d l (φ s)), ?_, ?_, ?_⟩
  · intro l
    have h := ha l
    rw [Scheme.IdealSheafData.comap_ideal_eq_map_appLE N g O U' e] at h
    rw [← Ideal.comap_map_of_bijective _ hbij (I := N.ideal O)]
    refine Ideal.mem_comap.mpr ?_
    rw [← φa, φ.apply_symm_apply]
    exact h
  · intro l
    apply (derivation_exists_iff_isElementaryDerivation _ _).mpr
    have hD := (derivation_exists_iff_isElementaryDerivation _ _).mp (hd l)
    refine ⟨fun s t => ?_, fun s t => ?_, fun c => ?_⟩ <;> beta_reduce
    · rw [map_add, hD.1, map_add]
    · rw [map_mul, hD.2.1, map_add, map_mul, map_mul, φ.symm_apply_apply, φ.symm_apply_apply]
    · rw [φa, appLE_sectionsAlgebraMap k q g e c, hD.2.2, map_zero]
  · intro s
    have hl' := hl O U' e s
    rw [hsum] at hl'
    apply φ.injective
    rw [φa, ← hl', map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, φ.apply_symm_apply, φ.apply_symm_apply, φa]

theorem locallyInIdealDerivations_iso {k : Type u} [Field k] {A B : Scheme.{u}} (e : A ≅ B) (p : B ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.Smooth p] {pA : A ⟶ Spec (CommRingCat.of k)} [LocallyOfFiniteType pA]
    (hpA : pA = e.hom ≫ p)
    (θB : SchemeDerivation k B p) (θA : SchemeDerivation k A pA) (hl : θA.IsLift e.hom θB)
    (W : B.IdealSheafData) (j : ℕ) (h : LocallyInIdealDerivations θB (derivIdealSheafIter k p j W)) :
    LocallyInIdealDerivations θA (derivIdealSheafIter k pA j (W.comap e.hom)) := by
  subst hpA
  rw [derivIdealSheafIter_comap k p e.hom j W]
  have hp' : p = e.inv ≫ e.hom ≫ p := by rw [Iso.inv_hom_id_assoc]
  refine locallyInIdealDerivations_of_surjective_openImmersion e.inv (fun x => ⟨e.hom.base x, by
      rw [← Scheme.Hom.comp_apply, e.hom_inv_id]; rfl⟩)
    (withStructMap' hp' θB) θA (isLift_iso_inv e θA θB hl) _ ?_
  rw [← Scheme.IdealSheafData.comap_comp, e.inv_hom_id, Scheme.IdealSheafData.comap_id]
  exact locallyInIdealDerivations_withStructMap' hp' θB _ h

theorem locallyInIdealDerivations_derivIdealSheafIter_withStructMap' {k : Type u} [Field k] {X : Scheme.{u}} {p p' : X ⟶ Spec (CommRingCat.of k)}
    [LocallyOfFiniteType p] [LocallyOfFiniteType p'] (h : p = p') (θ : SchemeDerivation k X p) (j : ℕ)
    (W : X.IdealSheafData) :
    LocallyInIdealDerivations θ (derivIdealSheafIter k p j W) → LocallyInIdealDerivations (withStructMap' h θ) (derivIdealSheafIter k p' j W) := by
  subst h
  intro H
  have : withStructMap' rfl θ = θ := by cases θ; rfl
  rw [this]; exact H

section Claim

variable {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) (s : BlowupSeq X)

theorem blowupMap_comp_structMap_succ (i : ℕ) : s.blowupMap i ≫ s.structMap i ≫ p = s.structMap (i + 1) ≫ p := by
  rw [BlowupSeq.structMap_succ, Category.assoc]

theorem isoZero_comp_structMap_zero : s.isoZero.hom ≫ p = s.structMap 0 ≫ p := by rw [BlowupSeq.structMap_zero]

open scoped Classical in

noncomputable def liftFamilyAlongBlowupSeq (θ : SchemeDerivation k X p) :
    ∀ i : ℕ, SchemeDerivation k (s.obj i) (s.structMap i ≫ p)
  | 0 => withStructMap' (isoZero_comp_structMap_zero p s) (existsUniqueLiftOpenImmersion k X (s.obj 0) p s.isoZero.hom θ).exists.choose
  | i + 1 =>
    if h : i < s.length ∧ (liftFamilyAlongBlowupSeq θ i).Preserves (s.center i) then
      withStructMap' (blowupMap_comp_structMap_succ p s i)
        (existsUniqueLiftAlongBlowup k (s.obj i) (s.obj (i + 1)) (s.structMap i ≫ p) (s.blowupMap i) (s.center i)
          (s.isBlowup_blowupMap i h.1) (liftFamilyAlongBlowupSeq θ i) h.2).exists.choose
    else SchemeDerivation.zero k _ _

theorem liftFamilyAlongBlowupSeq_zero_isLift (θ : SchemeDerivation k X p) :
    (liftFamilyAlongBlowupSeq p s θ 0).IsLift s.isoZero.hom θ :=
  (existsUniqueLiftOpenImmersion k X (s.obj 0) p s.isoZero.hom θ).exists.choose_spec

theorem liftFamilyAlongBlowupSeq_succ_isLift (θ : SchemeDerivation k X p) (i : ℕ) (hi : i < s.length)
    (hP : (liftFamilyAlongBlowupSeq p s θ i).Preserves (s.center i)) :
    (liftFamilyAlongBlowupSeq p s θ (i + 1)).IsLift (s.blowupMap i) (liftFamilyAlongBlowupSeq p s θ i) := by
  have h : i < s.length ∧ (liftFamilyAlongBlowupSeq p s θ i).Preserves (s.center i) := ⟨hi, hP⟩
  have e : liftFamilyAlongBlowupSeq p s θ (i + 1) = withStructMap' (blowupMap_comp_structMap_succ p s i)
      (existsUniqueLiftAlongBlowup k (s.obj i) (s.obj (i + 1)) (s.structMap i ≫ p) (s.blowupMap i) (s.center i)
        (s.isBlowup_blowupMap i h.1) (liftFamilyAlongBlowupSeq p s θ i) h.2).exists.choose := by
    rw [liftFamilyAlongBlowupSeq, dif_pos h]
  rw [e]
  exact (existsUniqueLiftAlongBlowup k (s.obj i) (s.obj (i + 1)) (s.structMap i ≫ p) (s.blowupMap i) (s.center i)
    (s.isBlowup_blowupMap i h.1) (liftFamilyAlongBlowupSeq p s θ i) h.2).exists.choose_spec

end Claim

theorem liftsAlongMarkedSeqOfDifferenceInDerivIdealIter : LiftsAlongMarkedSeqOfDifferenceInDerivIdealIter.{u} := by
  intro k _ _ X p _ s W μ hμ hMA θ θ' hL' hN
  obtain ⟨Ws, Es, hW0, hnoeth, hstep⟩ := hMA
  obtain ⟨θ's, h0', hs'⟩ := hL'
  have hsmAll : ∀ i, i ≤ s.length → AlgebraicGeometry.Smooth (s.structMap i ≫ p) := by
    intro i
    induction i with
    | zero => intro _; rw [BlowupSeq.structMap_zero]; infer_instance
    | succ i ih =>
      intro hi
      obtain ⟨hE, -, -⟩ := hstep i hi
      have := ih (Nat.le_of_succ_le hi)
      rw [BlowupSeq.structMap_succ, Category.assoc]
      exact smooth_comp_of_isBlowup hE (s.isBlowup_blowupMap i hi)

  have mcStep : ∀ i, i < s.length → ∀ [AlgebraicGeometry.Smooth (s.structMap i ≫ p)]
      [AlgebraicGeometry.Smooth (s.structMap (i + 1) ≫ p)],
      LocallyInIdealDerivations (SchemeDerivation.sub (liftFamilyAlongBlowupSeq p s θ i) (θ's i)) (derivIdealSheafIter k (s.structMap i ≫ p) (μ - 1) (Ws i)) →
      (liftFamilyAlongBlowupSeq p s θ i).Preserves (s.center i) ∧
      LocallyInIdealDerivations (SchemeDerivation.sub (liftFamilyAlongBlowupSeq p s θ (i + 1)) (θ's (i + 1)))
        (derivIdealSheafIter k (s.structMap (i + 1) ≫ p) (μ - 1) (Ws (i + 1))) := by
    intro i hi _ _ hη
    obtain ⟨hE, hord, hsucc⟩ := hstep i hi
    have hnoe : IsLocallyNoetherian (s.obj (i + 1)) := hnoeth (i + 1) hi
    have hπ := s.isBlowup_blowupMap i hi
    have hWle := le_pow_of_hasSNCWith (s.structMap i ≫ p) (s.center i) (Ws i) (Es i) hE μ hord
    obtain ⟨hηZ, -, hall⟩ := maxContactPassesToControlledTransform k (s.obj i) (s.obj (i + 1)) (s.structMap i ≫ p) (s.blowupMap i)
      (s.center i) (Es i) hE hπ (Ws i) μ hWle hμ _ hη
    have hP : (liftFamilyAlongBlowupSeq p s θ i).Preserves (s.center i) := by
      intro U a ha
      have h1 := (hs' i hi).1 U a ha
      have h2 := hηZ U a ha
      have e : (liftFamilyAlongBlowupSeq p s θ i).der U a =
          (θ's i).der U a + (SchemeDerivation.sub (liftFamilyAlongBlowupSeq p s θ i) (θ's i)).der U a := by
        show _ = _ + ((liftFamilyAlongBlowupSeq p s θ i).der U a - (θ's i).der U a)
        abel
      rw [e]
      exact Ideal.add_mem _ h1 h2
    have hlift := liftFamilyAlongBlowupSeq_succ_isLift p s θ i hi hP
    have hsub : (SchemeDerivation.sub (liftFamilyAlongBlowupSeq p s θ (i + 1)) (θ's (i + 1))).IsLift (s.blowupMap i)
        (SchemeDerivation.sub (liftFamilyAlongBlowupSeq p s θ i) (θ's i)) :=
      (derivationLiftAddSub k _ _ _ _ _ _ _ _ _ hlift (hs' i hi).2).2
    have hnext := hall (withStructMap' (blowupMap_comp_structMap_succ p s i).symm
      (SchemeDerivation.sub (liftFamilyAlongBlowupSeq p s θ (i + 1)) (θ's (i + 1)))) hsub
    have hct : controlledTransform (s.blowupMap i) (s.center i) (Ws i) μ hπ hWle = Ws (i + 1) :=
      (existsUnique_mul_pow_eq_comap_of_isBlowup (s.blowupMap i) (s.center i) (Ws i) μ hπ hWle).unique
        (controlledTransform_spec (s.blowupMap i) (s.center i) (Ws i) μ hπ hWle) hsucc
    rw [hct] at hnext
    have : AlgebraicGeometry.Smooth (s.blowupMap i ≫ s.structMap i ≫ p) := smooth_comp_of_isBlowup hE hπ
    refine ⟨hP, ?_⟩
    exact locallyInIdealDerivations_congr_der _ _ rfl _
      (locallyInIdealDerivations_derivIdealSheafIter_withStructMap' (blowupMap_comp_structMap_succ p s i) _ (μ - 1) (Ws (i + 1)) hnext)
  have key : ∀ i, i ≤ s.length → ∀ [AlgebraicGeometry.Smooth (s.structMap i ≫ p)],
      LocallyInIdealDerivations (SchemeDerivation.sub (liftFamilyAlongBlowupSeq p s θ i) (θ's i)) (derivIdealSheafIter k (s.structMap i ≫ p) (μ - 1) (Ws i)) := by
    intro i
    induction i with
    | zero =>
      intro _ _
      rw [hW0]
      exact locallyInIdealDerivations_iso s.isoZero p (isoZero_comp_structMap_zero p s).symm (SchemeDerivation.sub θ θ')
        (SchemeDerivation.sub (liftFamilyAlongBlowupSeq p s θ 0) (θ's 0))
        (derivationLiftAddSub k _ _ _ _ _ _ _ _ _ (liftFamilyAlongBlowupSeq_zero_isLift p s θ) h0').2 W (μ - 1) hN
    | succ i ih =>
      intro hi _
      have := hsmAll i (Nat.le_of_succ_le hi)
      exact (mcStep i hi (ih (Nat.le_of_succ_le hi))).2
  refine ⟨liftFamilyAlongBlowupSeq p s θ, liftFamilyAlongBlowupSeq_zero_isLift p s θ, fun i hi => ?_⟩
  have := hsmAll i hi.le
  have := hsmAll (i + 1) hi
  have hP := (mcStep i hi (key i hi.le)).1
  exact ⟨hP, liftFamilyAlongBlowupSeq_succ_isLift p s θ i hi hP⟩

end Foliation.EquivariantResolution
