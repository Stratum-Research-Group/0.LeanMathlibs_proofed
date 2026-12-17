import Foliation.Curves.GaloisCharts.ResolutionContainsBaseSeparatedRegular

open AlgebraicGeometry CategoryTheory Foliation.Statement CompleteModels Desingularization.SemistableReduction.SchemeModels Foliation.Compat.Regularity

universe u

set_option linter.style.haveILetI false

namespace Foliation.Curves.GaloisCharts

section Away
variable (k : Type u) [Field k] {L : Type u} [Field L] [Algebra k L] (Dd : Subalgebra k L)

theorem base_le_awaySubalgebra (h : L) : Dd ≤ awaySubalgebra k Dd h := fun _ hx => Algebra.subset_adjoin (Set.mem_insert_of_mem _ hx)

theorem inv_mem_awaySubalgebra_base (h : L) : h⁻¹ ∈ awaySubalgebra k Dd h := Algebra.subset_adjoin (Set.mem_insert _ _)

noncomputable abbrev algebraAwaySubalgebra (h : L) : Algebra Dd (awaySubalgebra k Dd h) :=
  (Subalgebra.inclusion (base_le_awaySubalgebra k Dd h)).toRingHom.toAlgebra

theorem isLocalization_awaySubalgebra_base (f : Dd) (hf : (f : L) ≠ 0) :
    letI := algebraAwaySubalgebra k Dd (f : L)
    IsLocalization.Away f (awaySubalgebra k Dd (f : L)) := by
  letI := algebraAwaySubalgebra k Dd (f : L)
  have hinj : Function.Injective (algebraMap Dd (awaySubalgebra k Dd (f : L))) := by
    intro a b h
    have h2 : ((algebraMap Dd (awaySubalgebra k Dd (f : L)) a : awaySubalgebra k Dd (f : L)) : L) =
      ((algebraMap Dd (awaySubalgebra k Dd (f : L)) b : awaySubalgebra k Dd (f : L)) : L) := congrArg Subtype.val h
    exact Subtype.val_injective h2
  refine (isLocalization_iff _ _).2 ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    rw [map_pow]
    refine IsUnit.pow n (IsUnit.of_mul_eq_one (⟨(f : L)⁻¹, inv_mem_awaySubalgebra_base k Dd (f : L)⟩ : awaySubalgebra k Dd (f : L)) (Subtype.ext ?_))
    show (f : L) * (f : L)⁻¹ = 1
    exact mul_inv_cancel₀ hf
  · rintro ⟨z, hz⟩
    have key : ∃ (a : Dd) (n : ℕ), z * (f : L) ^ n = a := by
      induction hz using Algebra.adjoin_induction with
      | mem x hx =>
        rcases hx with rfl | hx
        · exact ⟨1, 1, by simp [hf]⟩
        · exact ⟨⟨x, hx⟩, 0, by simp⟩
      | algebraMap c => exact ⟨algebraMap k Dd c, 0, by simp⟩
      | add x y _ _ h1 h2 =>
        obtain ⟨a1, n1, e1⟩ := h1
        obtain ⟨a2, n2, e2⟩ := h2
        refine ⟨a1 * f ^ n2 + a2 * f ^ n1, n1 + n2, ?_⟩
        push_cast
        rw [← e1, ← e2]
        ring
      | mul x y _ _ h1 h2 =>
        obtain ⟨a1, n1, e1⟩ := h1
        obtain ⟨a2, n2, e2⟩ := h2
        refine ⟨a1 * a2, n1 + n2, ?_⟩
        push_cast
        rw [← e1, ← e2]
        ring
    obtain ⟨a, n, e⟩ := key
    refine ⟨(a, ⟨f ^ n, n, rfl⟩), Subtype.ext ?_⟩
    show z * ((f ^ n : Dd) : L) = (a : L)
    push_cast
    exact e
  · intro x y h
    exact ⟨1, by rw [hinj h]⟩

end Away

section Smooth
variable (k : Type u) [Field k] [CharZero k] {L : Type u} [Field L] [Algebra k L] (Dd : Subalgebra k L)
  (hD : Dd.FG)

theorem mem_smoothLocus_of_awaySubalgebra_smooth (P : Ideal Dd) (hP : P.IsPrime) (f : Dd) (hfP : f ∉ P)
    (hsm : Algebra.Smooth k (awaySubalgebra k Dd (f : L))) :
    haveI := locallyOfFiniteType_specStructureMap k Dd hD
    (⟨P, hP⟩ : Spec (.of Dd)) ∈ (specStructureMap k Dd).smoothLocus := by
  haveI := locallyOfFiniteType_specStructureMap k Dd hD
  letI := algebraAwaySubalgebra k Dd (f : L)
  have hf0 : (f : L) ≠ 0 := by
    intro h
    apply hfP
    have : f = 0 := Subtype.val_injective h
    rw [this]; exact P.zero_mem
  haveI := isLocalization_awaySubalgebra_base k Dd f hf0
  haveI : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap Dd (awaySubalgebra k Dd (f : L))))) :=
    IsOpenImmersion.of_isLocalization f
  have hcomp : Spec.map (CommRingCat.ofHom (algebraMap Dd (awaySubalgebra k Dd (f : L)))) ≫ specStructureMap k Dd =
      specStructureMap k (awaySubalgebra k Dd (f : L)) := by
    rw [specStructureMap, specStructureMap, ← Spec.map_comp]
    rfl
  have hsmA : Smooth (specStructureMap k (awaySubalgebra k Dd (f : L))) :=
    (HasRingHomProperty.Spec_iff (P := @Smooth)).2 (RingHom.smooth_algebraMap.2 hsm)
  have htop := (specStructureMap k (awaySubalgebra k Dd (f : L))).smoothLocus_eq_top
  have hpre := Scheme.Hom.preimage_smoothLocus_eq
    (Spec.map (CommRingCat.ofHom (algebraMap Dd (awaySubalgebra k Dd (f : L))))) (specStructureMap k Dd)
  have hd : Disjoint ((Submonoid.powers f : Submonoid Dd) : Set Dd) (P : Set Dd) := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ h
    exact hfP (hP.mem_of_pow_mem n h)
  have hQ := IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers f) (awaySubalgebra k Dd (f : L)) P hP hd
  let q : Spec (.of (awaySubalgebra k Dd (f : L))) := ⟨_, hQ⟩
  have hq : q ∈ (specStructureMap k (awaySubalgebra k Dd (f : L))).smoothLocus := by rw [htop]; trivial
  have hq' : q ∈ (Spec.map (CommRingCat.ofHom (algebraMap Dd (awaySubalgebra k Dd (f : L)))) ≫ specStructureMap k Dd).smoothLocus := by
    rw [Scheme.Hom.mem_smoothLocus] at hq ⊢
    rw [hcomp]
    exact hq
  rw [← hpre] at hq'
  have himg : (Spec.map (CommRingCat.ofHom (algebraMap Dd (awaySubalgebra k Dd (f : L))))).base q = ⟨P, hP⟩ := by
    rw [Spec.map_base]
    apply PrimeSpectrum.ext
    exact IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers f) _ hP hd
  rw [← himg]
  exact hq'

end Smooth

section Stalk

theorem stalkToFunctionField_germ_eq_germToFunctionField {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] (U : X.Opens) [Nonempty U] (y : X) (hy : y ∈ U)
    (s : Γ(X, U)) : (stalkToFunctionField y).hom (X.presheaf.germ U y hy s) = X.germToFunctionField U s := by
  rw [stalkToFunctionField]
  exact TopCat.Presheaf.germ_stalkSpecializes_apply _ _ _ _

variable (R : Hironaka.ResolutionRule.{u}) (hR : Hironaka.IsResolutionRule R) (k : Type u) [Field k] [CharZero k]
  {L : Type u} [Field L] [Algebra k L] (Dd : Subalgebra k L) (hD : Dd.FG)
  [AlgebraicGeometry.IsIntegral (ruleResolutionSeq R k Dd hD).top] (hF : HasFractionField k Dd)

theorem resolutionTopModel_ev_germ_base (y : (ruleResolutionSeq R k Dd hD).top) (d : Dd)
    (hx : (ruleResolutionSeq R k Dd hD).topMap y ∈ (⊤ : (Spec (.of Dd)).Opens)) :
    SeparatedModels.stalkToField (resolutionTopModel R hR k Dd hD hF) y ((ruleResolutionSeq R k Dd hD).topMap.stalkMap y
      ((Spec (.of Dd)).presheaf.germ ⊤ ((ruleResolutionSeq R k Dd hD).topMap y) hx
        ((Scheme.ΓSpecIso (.of Dd)).inv d))) = (d : L) := by
  haveI : Nonempty (⊤ : (ruleResolutionSeq R k Dd hD).top.Opens) := ⟨⟨genericPoint _, trivial⟩⟩
  haveI : Nonempty ((ruleResolutionSeq R k Dd hD).topMap ⁻¹ᵁ (⊤ : (Spec (.of Dd)).Opens)) := ⟨⟨genericPoint _, trivial⟩⟩
  rw [Scheme.Hom.germ_stalkMap_apply]
  have h := stalkToFunctionField_germ_eq_germToFunctionField ((ruleResolutionSeq R k Dd hD).topMap ⁻¹ᵁ (⊤ : (Spec (.of Dd)).Opens)) y hx
    ((ruleResolutionSeq R k Dd hD).topMap.app ⊤ ((Scheme.ΓSpecIso (.of Dd)).inv d))
  exact (congrArg (functionFieldTopToField R hR k Dd hD hF) h).trans (functionFieldTopToField_germ R hR k Dd hD hF d)

variable (y : (ruleResolutionSeq R k Dd hD).top)

theorem localizationSet_subset_resolutionTopModel_pt :
    localizationSet k Dd ((ruleResolutionSeq R k Dd hD).topMap y).asIdeal ⊆ ((resolutionTopModel R hR k Dd hD hF).stalkSubalgebra y : Set L) := by
  rintro z ⟨a, b, hb, rfl⟩
  rw [SeparatedModels.coe_stalkSubalgebra_eq_range]
  set p := (ruleResolutionSeq R k Dd hD).topMap y
  haveI := p.isPrime
  letI : Algebra Dd ((Spec (.of Dd)).presheaf.stalk p) := StructureSheaf.stalkAlgebra Dd p
  haveI : IsLocalization.AtPrime ((Spec (.of Dd)).presheaf.stalk p) p.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk Dd p
  have hu : IsUnit (algebraMap Dd ((Spec (.of Dd)).presheaf.stalk p) b) :=
    IsLocalization.map_units _ (⟨b, hb⟩ : p.asIdeal.primeCompl)
  obtain ⟨u, hu1⟩ := hu.exists_right_inv
  let g := (SeparatedModels.stalkToField (resolutionTopModel R hR k Dd hD hF) y).comp ((ruleResolutionSeq R k Dd hD).topMap.stalkMap y).hom
  have hg : ∀ d : Dd, g (algebraMap Dd ((Spec (.of Dd)).presheaf.stalk p) d) = (d : L) :=
    fun d => resolutionTopModel_ev_germ_base R hR k Dd hD hF y d trivial
  have hb0 : (b : L) ≠ 0 := by
    intro h; apply hb
    have : b = 0 := Subtype.val_injective h
    rw [this]; exact p.asIdeal.zero_mem
  refine ⟨((ruleResolutionSeq R k Dd hD).topMap.stalkMap y).hom (algebraMap _ _ a * u), ?_⟩
  have h1 : g (algebraMap Dd _ b * u) = 1 := by rw [hu1, map_one]
  rw [map_mul, hg] at h1
  show g (algebraMap Dd _ a * u) = _
  rw [map_mul, hg, eq_inv_of_mul_eq_one_right h1, div_eq_mul_inv]

theorem resolutionTopModel_pt_subset_localizationSet (hbij : Function.Bijective ((ruleResolutionSeq R k Dd hD).topMap.stalkMap y).hom) :
    ((resolutionTopModel R hR k Dd hD hF).stalkSubalgebra y : Set L) ⊆ localizationSet k Dd ((ruleResolutionSeq R k Dd hD).topMap y).asIdeal := by
  rw [SeparatedModels.coe_stalkSubalgebra_eq_range]
  rintro _ ⟨t, rfl⟩
  set p := (ruleResolutionSeq R k Dd hD).topMap y
  haveI := p.isPrime
  letI : Algebra Dd ((Spec (.of Dd)).presheaf.stalk p) := StructureSheaf.stalkAlgebra Dd p
  haveI : IsLocalization.AtPrime ((Spec (.of Dd)).presheaf.stalk p) p.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk Dd p
  obtain ⟨s, rfl⟩ := hbij.2 t
  obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective p.asIdeal.primeCompl s
  let g := (SeparatedModels.stalkToField (resolutionTopModel R hR k Dd hD hF) y).comp ((ruleResolutionSeq R k Dd hD).topMap.stalkMap y).hom
  have hg : ∀ d : Dd, g (algebraMap Dd ((Spec (.of Dd)).presheaf.stalk p) d) = (d : L) :=
    fun d => resolutionTopModel_ev_germ_base R hR k Dd hD hF y d trivial
  have hb0 : ((b : Dd) : L) ≠ 0 := by
    intro h; apply b.2
    have : (b : Dd) = 0 := Subtype.val_injective h
    rw [this]; exact p.asIdeal.zero_mem
  have hs := IsLocalization.mk'_spec ((Spec (.of Dd)).presheaf.stalk p) a b
  have h2 := congrArg g hs
  rw [map_mul, hg, hg] at h2
  refine ⟨a, b, b.2, ?_⟩
  show g _ = _
  rw [eq_div_iff hb0]
  exact h2

end Stalk

section Dom
variable {k : Type u} [Field k] {L : Type u} [Field L] [Algebra k L]

theorem exists_valuationSubring_dominates (O : Subalgebra k L) (hO : IsLocalRing O) :
    ∃ V : ValuationSubring L, IsValuationRingOver k V ∧ RingDominates (O : Set L) (V : Set L) := by
  let OL : LocalSubring L := @LocalSubring.mk L _ O.toSubring hO
  obtain ⟨V, hle, hloc⟩ := OL.exists_le_valuationSubring
  refine ⟨V, fun c => hle (O.algebraMap_mem c), fun z hz => hle hz, ?_⟩
  intro z hz
  constructor
  · rintro (h0 | hn)
    · exact Or.inl h0
    · by_cases h0 : z = 0
      · exact Or.inl h0
      right
      intro hinv
      apply hn
      have hu : IsUnit (Subring.inclusion hle (⟨z, hz⟩ : O.toSubring)) := by
        refine IsUnit.of_mul_eq_one (⟨z⁻¹, hinv⟩ : V.toSubring) (Subtype.ext ?_)
        show z * z⁻¹ = 1
        exact mul_inv_cancel₀ h0
      obtain ⟨u, hu⟩ := hloc.map_nonunit _ hu
      have h1 : ((u⁻¹ : O.toSubringˣ) : O.toSubring) * ⟨z, hz⟩ = 1 := by rw [← hu]; exact u.inv_mul
      have h2 : (((u⁻¹ : O.toSubringˣ) : O.toSubring) : L) * z = 1 := congrArg Subtype.val h1
      have h3 : (((u⁻¹ : O.toSubringˣ) : O.toSubring) : L) = z⁻¹ := eq_inv_of_mul_eq_one_left h2
      rw [← h3]
      exact (((u⁻¹ : O.toSubringˣ) : O.toSubring)).2
  · rintro (h0 | hn)
    · exact Or.inl h0
    · exact Or.inr (fun h => hn (hle h))

theorem ringDominates_trans_sets {A B C : Set L} (h1 : RingDominates A B) (h2 : RingDominates B C) :
    RingDominates A C :=
  ⟨h1.1.trans h2.1, fun z hz => (h1.2 z hz).trans (h2.2 z (h1.1 hz))⟩

end Dom

end Foliation.Curves.GaloisCharts

namespace Foliation.Curves.GaloisCharts

open GaloisCharts

theorem resolutionIsoOverSmoothLocus : ResolutionIsoOverSmoothLocus.{u} := by
  intro R hR k L _ _ _ _ Dd hD hF hI P hP ⟨f, hfP, hsm⟩ O₀ hO₀
  haveI := ruleResolutionSeq_isIntegral_top R k Dd hD hR.1
  haveI := locallyOfFiniteType_specStructureMap k Dd hD
  obtain ⟨-, -, hiso, -⟩ := ruleResolutionSeq_isResolution R k Dd hD hR.1
  have hp := mem_smoothLocus_of_awaySubalgebra_smooth k Dd hD P hP f hfP hsm
  obtain ⟨y, hy⟩ := exists_preimage_of_mem_of_isIso_restrict (ruleResolutionSeq R k Dd hD).topMap _ hiso hp
  have hmem : y ∈ (ruleResolutionSeq R k Dd hD).topMap ⁻¹ᵁ (specStructureMap k Dd).smoothLocus := by
    show (ruleResolutionSeq R k Dd hD).topMap y ∈ (specStructureMap k Dd).smoothLocus
    rw [hy]; exact hp
  have h1 : IsIso (((ruleResolutionSeq R k Dd hD).topMap ∣_ (specStructureMap k Dd).smoothLocus).stalkMap ⟨y, hmem⟩) :=
    ((isIso_iff_isIso_stalkMap _).mp hiso).2 _
  have h2 : IsIso ((ruleResolutionSeq R k Dd hD).topMap.stalkMap y) :=
    ((MorphismProperty.isomorphisms CommRingCat).arrow_mk_iso_iff
      (morphismRestrictStalkMap (ruleResolutionSeq R k Dd hD).topMap _ ⟨y, hmem⟩)).mp h1
  have hbij : Function.Bijective ((ruleResolutionSeq R k Dd hD).topMap.stalkMap y).hom :=
    (ConcreteCategory.isIso_iff_bijective _).mp h2
  have hPy : P = ((ruleResolutionSeq R k Dd hD).topMap y).asIdeal := by rw [hy]
  have hEq : O₀ = (resolutionTopModel R hR.1 k Dd hD hF).stalkSubalgebra y := by
    apply SetLike.coe_injective
    rw [hO₀, hPy]
    exact le_antisymm (localizationSet_subset_resolutionTopModel_pt R hR.1 k Dd hD hF y) (resolutionTopModel_pt_subset_localizationSet R hR.1 k Dd hD hF y hbij)
  have hmemb : O₀ ∈ resolutionLocalRings R k Dd hD := (mem_resolutionLocalRings_iff R hR.1 k Dd hD hF O₀).2 ⟨y, hEq⟩
  refine ⟨hmemb, fun O hO hdom => ?_⟩
  have hreg := resolutionLocalRingsRegular R hR k L Dd hD hF hI O hO
  obtain ⟨V, hVk, hV⟩ := exists_valuationSubring_dominates O hreg.toIsLocalRing
  exact resolutionLocalRingsSeparated R hR k L Dd hD hF hI V hVk O hO O₀ hmemb hV (ringDominates_trans_sets hdom hV)

end Foliation.Curves.GaloisCharts
