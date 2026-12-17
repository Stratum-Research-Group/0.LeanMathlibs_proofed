import Mathlib

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IrreducibleComponentDecomposition

variable {σ : Type u} (g : σ → Scheme.{u})

theorem exists_sigmaι_apply_eq (x : (∐ g : Scheme.{u})) : ∃ i y, Sigma.ι g i y = x := by
  obtain ⟨⟨i, y⟩, rfl⟩ := (sigmaMk g).surjective x
  exact ⟨i, y, (sigmaMk_mk g i y).symm⟩

theorem eq_of_sigmaι_apply_eq {i j : σ} {x : g i} {y : g j} (h : Sigma.ι g i x = Sigma.ι g j y) : i = j := by
  have := (sigmaι_eq_iff g i j x y).mp h
  exact congrArg Sigma.fst this

theorem mem_range_sigmaι_of_specializes {i : σ} {x y : (∐ g : Scheme.{u})}
    (hx : x ∈ Set.range (Sigma.ι g i)) (h : x ⤳ y) : y ∈ Set.range (Sigma.ι g i) := by
  obtain ⟨j, y', rfl⟩ := exists_sigmaι_apply_eq g y
  by_cases hij : i = j
  · subst hij; exact ⟨y', rfl⟩
  · exfalso
    have hxj : x ∈ (Sigma.ι g j).opensRange :=
      h.mem_open (Sigma.ι g j).opensRange.isOpen ⟨y', rfl⟩
    obtain ⟨x', rfl⟩ := hx
    obtain ⟨x'', hx''⟩ := hxj
    exact hij (eq_of_sigmaι_apply_eq g hx'').symm

theorem valuativeCriterion_sigmaDesc {X : Scheme.{u}} (f : ∀ i, g i ⟶ X)
    (hf : ∀ i, ValuativeCriterion (f i)) : ValuativeCriterion (Sigma.desc f) := by
  intro S
  let p0 : Spec (.of S.K) := IsLocalRing.closedPoint S.K
  obtain ⟨i, y, hy⟩ := exists_sigmaι_apply_eq g (S.i₁ p0)
  have hr : Set.range S.i₁ ⊆ Set.range (Sigma.ι g i) := by
    rintro _ ⟨q, rfl⟩
    have : q = p0 := Subsingleton.elim (α := PrimeSpectrum S.K) _ _
    exact ⟨y, by rw [hy, this]⟩
  let a := IsOpenImmersion.lift (Sigma.ι g i) S.i₁ hr
  have ha : a ≫ Sigma.ι g i = S.i₁ := IsOpenImmersion.lift_fac _ _ _
  let S' : ValuativeCommSq (f i) :=
    { R := S.R, K := S.K, i₁ := a, i₂ := S.i₂,
      commSq := ⟨by rw [← Sigma.ι_desc f i, ← Category.assoc, ha]; exact S.commSq.w⟩ }
  obtain ⟨hU⟩ := hf i S'
  let l' : S'.commSq.LiftStruct := default
  let L0 : S.commSq.LiftStruct :=
    { l := l'.l ≫ Sigma.ι g i
      fac_left := by rw [← Category.assoc, l'.fac_left]; exact ha
      fac_right := by rw [Category.assoc, Sigma.ι_desc]; exact l'.fac_right }
  refine ⟨⟨⟨L0⟩, fun L => ?_⟩⟩
  have hL : Set.range L.l ⊆ Set.range (Sigma.ι g i) := by
    rintro _ ⟨p, rfl⟩
    let η := genericPoint (Spec (.of S.R))
    have hq : Spec.map (CommRingCat.ofHom (algebraMap S.R S.K)) p0 ∈ L.l ⁻¹' Set.range (Sigma.ι g i) := by
      change L.l (Spec.map (CommRingCat.ofHom (algebraMap S.R S.K)) p0) ∈ Set.range (Sigma.ι g i)
      rw [← Scheme.Hom.comp_apply, L.fac_left]; exact hr ⟨p0, rfl⟩
    have hopen : IsOpen (L.l ⁻¹' Set.range (Sigma.ι g i)) :=
      (Sigma.ι g i).isOpenEmbedding.isOpen_range.preimage L.l.continuous
    have hη : η ∈ L.l ⁻¹' Set.range (Sigma.ι g i) :=
      ((genericPoint_spec (Spec (.of S.R))).mem_open_set_iff hopen).mpr ⟨_, trivial, hq⟩
    exact mem_range_sigmaι_of_specializes g hη
      (((genericPoint_spec (Spec (.of S.R))).specializes (Set.mem_univ p)).map L.l.continuous)
  let m := IsOpenImmersion.lift (Sigma.ι g i) L.l hL
  have hm : m ≫ Sigma.ι g i = L.l := IsOpenImmersion.lift_fac _ _ _
  let M : S'.commSq.LiftStruct :=
    { l := m
      fac_left := by
        rw [← cancel_mono (Sigma.ι g i), Category.assoc, hm, ha]; exact L.fac_left
      fac_right := by
        show m ≫ f i = S.i₂
        rw [← Sigma.ι_desc f i, ← Category.assoc, hm]; exact L.fac_right }
  have hM : M = l' := hU.uniq M
  apply CommSq.LiftStruct.ext
  show L.l = l'.l ≫ Sigma.ι g i
  rw [← hm]; exact congrArg (fun T : S'.commSq.LiftStruct => T.l ≫ Sigma.ι g i) hM

theorem isProper_sigmaDesc {X : Scheme.{u}} (f : ∀ i, g i ⟶ X) [∀ i, IsProper (f i)]
    [CompactSpace (∐ g : Scheme.{u})] [IsLocallyNoetherian (∐ g : Scheme.{u})] [QuasiSeparatedSpace X] :
    IsProper (Sigma.desc f) := by
  have hv : ∀ i, ValuativeCriterion (f i) := fun i => by
    have h : (ValuativeCriterion ⊓ @QuasiCompact ⊓ @QuasiSeparated ⊓ @LocallyOfFiniteType) (f i) := by
      rw [← IsProper.eq_valuativeCriterion]; infer_instance
    exact h.1.1.1
  have : IsZariskiLocalAtSource @LocallyOfFiniteType := HasRingHomProperty.instIsZariskiLocalAtSource
  have : LocallyOfFiniteType (Sigma.desc f) :=
    IsZariskiLocalAtSource.sigmaDesc (fun i => inferInstance)
  exact IsProper.of_valuativeCriterion _ (valuativeCriterion_sigmaDesc g f hv)

theorem compactSpace_sigma [Finite σ] [∀ i, CompactSpace (g i)] : CompactSpace (∐ g : Scheme.{u}) :=
  (sigmaMk g).compactSpace

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.IrreducibleComponentDecomposition
