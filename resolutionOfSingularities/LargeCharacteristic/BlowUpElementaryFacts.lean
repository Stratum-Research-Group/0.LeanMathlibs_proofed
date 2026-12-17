import LargeCharacteristic.CoordinateAxes
import LargeCharacteristic.InverseImageIdeal

universe u

open CategoryTheory AlgebraicGeometry

namespace LargeCharacteristic

theorem inverseImageIdeal_top {T X : Scheme.{u}} (g : T ⟶ X) :
    inverseImageIdeal (⊤ : X.IdealSheafData) g = ⊤ :=
  Scheme.IdealSheafData.comap_top g

theorem isEffectiveCartier_top (T : Scheme.{u}) : IsEffectiveCartier (⊤ : T.IdealSheafData) := by
  intro x
  obtain ⟨V, hV, hxV, -⟩ :=
    exists_isAffineOpen_mem_and_subset (x := x) (U := (⊤ : T.Opens)) trivial
  refine ⟨⟨V, hV⟩, hxV, 1, ?_, one_mem _⟩
  rw [Scheme.IdealSheafData.ideal_top, Pi.top_apply, Ideal.span_singleton_one]

theorem isBlowUp_top_iff {X W : Scheme.{u}} (π : W ⟶ X) :
    IsBlowUp (⊤ : X.IdealSheafData) π ↔ IsIso π := by
  constructor
  · rintro ⟨-, hπ⟩
    obtain ⟨s, hs, -⟩ :=
      hπ X (𝟙 X) (by rw [inverseImageIdeal_top]; exact isEffectiveCartier_top X)
    obtain ⟨t, -, ht⟩ := hπ W π (by rw [inverseImageIdeal_top]; exact isEffectiveCartier_top W)
    have h1 : (π ≫ s) ≫ π = π := by rw [Category.assoc, hs, Category.comp_id]
    have h2 : 𝟙 W ≫ π = π := Category.id_comp π
    exact ⟨⟨s, (ht _ h1).trans (ht _ h2).symm, hs⟩⟩
  · intro hπ
    refine ⟨by rw [inverseImageIdeal_top]; exact isEffectiveCartier_top W,
      fun T g _ => ⟨g ≫ inv π, by simp, fun h hh => ?_⟩⟩
    rw [← hh, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

theorem isBlowUp_top_id (X : Scheme.{u}) : IsBlowUp (⊤ : X.IdealSheafData) (𝟙 X) :=
  (isBlowUp_top_iff (𝟙 X)).2 inferInstance

set_option backward.isDefEq.respectTransparency.types false in

theorem isField_stalk_spec_field (k : Type u) [Field k] (x : Spec (CommRingCat.of k)) :
    IsField ((Spec (CommRingCat.of k)).presheaf.stalk x) := by
  let K' := (Spec.structureSheaf k).presheaf.stalk x
  let e : k ≃ₐ[k] K' := IsLocalization.atUnits _ x.asIdeal.primeCompl
    (fun y hy => (IsUnit.mem_submonoid_iff y).2
      (isUnit_iff_ne_zero.2 fun h0 => hy (h0 ▸ x.asIdeal.zero_mem)))
  exact e.toRingEquiv.symm.isField (Field.toIsField k)

theorem isRegularLocalRing_stalk_spec_field (k : Type u) [Field k] (x : Spec (CommRingCat.of k)) :
    IsRegularLocalRing ((Spec (CommRingCat.of k)).presheaf.stalk x) := by
  let := (isField_stalk_spec_field k x).toField
  infer_instance

theorem resolutionConclusion_spec_field (k : Type u) [Field k] :
    ResolutionConclusion (⊤ : (Spec (CommRingCat.of k)).IdealSheafData)
      (𝟙 (Spec (CommRingCat.of k))) ⊤ := by
  refine ⟨isBlowUp_top_id _, ?_, isRegularLocalRing_stalk_spec_field k, inferInstance, ?_,
    inferInstance, fun x => ⟨fun _ => isRegularLocalRing_stalk_spec_field k x, fun _ => trivial⟩,
    fun w => ⟨isRegularLocalRing_stalk_spec_field k w, 0, Fin.elim0, ∅, ?_, ?_, ?_⟩⟩
  · rw [Scheme.IdealSheafData.support_top]
    intro x hx
    exact absurd hx (by simp)
  · simp
  · rw [Set.range_eq_empty, Ideal.span_empty, eq_comm,
      ← IsLocalRing.isField_iff_maximalIdeal_eq]
    exact isField_stalk_spec_field k w
  · let := (isField_stalk_spec_field k w).toField
    exact (ringKrullDim_eq_zero_of_field _).trans (by simp)
  · intro w' h
    simp

noncomputable def affineLineOrigin (k : Type u) [Field k] :
    (Spec (CommRingCat.of (Polynomial k))).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop
    (Ideal.span {(Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).inv.hom Polynomial.X})

theorem affineLineOrigin_isEffectiveCartier (k : Type u) [Field k] :
    IsEffectiveCartier (affineLineOrigin k) := by
  intro x
  refine ⟨⟨⊤, isAffineOpen_top _⟩, trivial,
    (Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).inv.hom Polynomial.X, ?_, ?_⟩
  · rw [affineLineOrigin, Scheme.IdealSheafData.ofIdealTop_ideal]
    simp
  · have hinj : ∀ z : Γ(Spec (CommRingCat.of (Polynomial k)), ⊤),
        (Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).hom.hom z = 0 → z = 0 := fun z hz => by
      have h := congrArg (Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).inv.hom hz
      simpa using h
    have hg : (Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).hom.hom
        ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).inv.hom Polynomial.X) = Polynomial.X := by
      simp
    refine ⟨fun z hz => hinj z ?_, fun z hz => hinj z ?_⟩
    · have h := congrArg (Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).hom.hom hz
      rw [map_mul, map_zero, hg] at h
      exact (mul_eq_zero.1 h).resolve_left Polynomial.X_ne_zero
    · have h := congrArg (Scheme.ΓSpecIso (CommRingCat.of (Polynomial k))).hom.hom hz
      rw [map_mul, map_zero, hg] at h
      exact (mul_eq_zero.1 h).resolve_right Polynomial.X_ne_zero

theorem isBlowUp_id_affineLine (k : Type u) [Field k] :
    IsBlowUp (affineLineOrigin k) (𝟙 (Spec (CommRingCat.of (Polynomial k)))) := by
  refine ⟨?_, fun T g _ => ⟨g, Category.comp_id g, fun h hh => ?_⟩⟩
  · rw [inverseImageIdeal, Scheme.IdealSheafData.comap_id]
    exact affineLineOrigin_isEffectiveCartier k
  · simpa using hh

theorem inverseImageIdeal_ideal_affine {T X : Scheme.{u}} (J : X.IdealSheafData) (g : T ⟶ X)
    (V : X.affineOpens) (V' : T.affineOpens) (h : (V' : T.Opens) ≤ g ⁻¹ᵁ (V : X.Opens)) :
    (inverseImageIdeal J g).ideal V' = (J.ideal V).map (g.appLE V V' h).hom :=
  inverseImageIdeal_ideal J g V V' h

theorem inverseImageIdeal_bot {T X : Scheme.{u}} (g : T ⟶ X) :
    inverseImageIdeal (⊥ : X.IdealSheafData) g = ⊥ :=
  (Scheme.IdealSheafData.map_gc g).l_bot

theorem isEffectiveCartier_bot_iff (T : Scheme.{u}) :
    IsEffectiveCartier (⊥ : T.IdealSheafData) ↔ IsEmpty T := by
  constructor
  · intro h
    refine ⟨fun x => ?_⟩
    obtain ⟨V, hxV, g, hg, hnz⟩ := h x
    have hg0 : g = 0 := by
      have hmem : g ∈ (⊥ : T.IdealSheafData).ideal V := by
        rw [hg]; exact Ideal.subset_span rfl
      simpa using hmem
    subst hg0
    have : Nontrivial Γ(T, V) := (T.presheaf.germ (V : T.Opens) x hxV).hom.domain_nontrivial
    exact zero_notMem_nonZeroDivisors hnz
  · intro hT x
    exact isEmptyElim x

theorem isBlowUp_bot_iff {X W : Scheme.{u}} (π : W ⟶ X) :
    IsBlowUp (⊥ : X.IdealSheafData) π ↔ IsEmpty W := by
  simp only [IsBlowUp, inverseImageIdeal_bot, isEffectiveCartier_bot_iff]
  constructor
  · exact fun h => h.1
  · intro hW
    refine ⟨hW, fun T g hT => ?_⟩
    have := hT
    exact ⟨isInitialOfIsEmpty.to W, isInitialOfIsEmpty.hom_ext _ _,
      fun _ _ => isInitialOfIsEmpty.hom_ext _ _⟩

theorem isBlowUp_id_iff {X : Scheme.{u}} (J : X.IdealSheafData) :
    IsBlowUp J (𝟙 X) ↔ IsEffectiveCartier J := by
  rw [IsBlowUp, inverseImageIdeal, Scheme.IdealSheafData.comap_id]
  exact ⟨fun h => h.1, fun h => ⟨h, fun T g _ => ⟨g, Category.comp_id g, fun k hk => by
    simpa using hk⟩⟩⟩

theorem exists_field_charP (p : ℕ) (hp : p.Prime) : ∃ (k : Type u) (_ : Field k), CharP k p := by
  have : Fact p.Prime := ⟨hp⟩
  exact ⟨ULift.{u} (ZMod p), inferInstance, inferInstance⟩

theorem resolutionHypotheses_spec_field (k : Type u) [Field k] :
    ResolutionHypotheses 0 (𝟙 (Spec (CommRingCat.of k))) := by
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  rw [show topologicalKrullDim (Spec (CommRingCat.of k)) = ringKrullDim k from
    PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim k, ringKrullDim_eq_zero_of_field]
  simp

theorem not_isIso_of_resolutionConclusion {X W : Scheme.{u}} {J : X.IdealSheafData} {π : W ⟶ X}
    {U : X.Opens} (h : ResolutionConclusion J π U) (hX : ¬ IsRegularScheme X) : ¬ IsIso π := by
  intro hπ
  exact hX fun x =>
    haveI := h.2.2.1 ((inv π) x)
    IsRegularLocalRing.of_ringEquiv (asIso ((inv π).stalkMap x)).commRingCatIsoToRingEquiv

abbrev axesRing (k : Type u) [Field k] : Type u :=
  MvPolynomial (Fin 2) k ⧸
    Ideal.span {(MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) k)}

noncomputable abbrev axes (k : Type u) [Field k] : Scheme.{u} :=
  Spec (CommRingCat.of (axesRing k))

noncomputable abbrev axesToSpec (k : Type u) [Field k] : axes k ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (axesRing k)))

noncomputable abbrev axesOriginIdeal (k : Type u) [Field k] : Ideal (axesRing k) :=
  Ideal.span {Ideal.Quotient.mk _ (MvPolynomial.X 0), Ideal.Quotient.mk _ (MvPolynomial.X 1)}

theorem axes_resolutionHypotheses (k : Type u) [Field k] :
    ResolutionHypotheses 1 (axesToSpec k) :=
  CoordinateAxes.resolutionHypotheses k

theorem axes_mem_singularLocus_iff (k : Type u) [Field k] (x : axes k) :
    x ∈ singularLocus (axes k) ↔ x.asIdeal = axesOriginIdeal k :=
  CoordinateAxes.mem_singularLocus_iff k x

theorem axes_not_isRegularScheme (k : Type u) [Field k] : ¬ IsRegularScheme (axes k) :=
  CoordinateAxes.not_isRegularScheme k

theorem axes_nonvacuous (p : ℕ) (_hp : p.Prime) (k : Type u) [Field k] [CharP k p] :
    ResolutionHypotheses 1 (axesToSpec k) ∧ ¬ IsRegularScheme (axes k) ∧
      ∀ (J : (axes k).IdealSheafData) (W : Scheme.{u}) (π : W ⟶ axes k) (U : (axes k).Opens),
        ResolutionConclusion J π U → ¬ IsIso π :=
  ⟨axes_resolutionHypotheses k, axes_not_isRegularScheme k,
    fun _ _ _ _ h => not_isIso_of_resolutionConclusion h (axes_not_isRegularScheme k)⟩

end LargeCharacteristic
