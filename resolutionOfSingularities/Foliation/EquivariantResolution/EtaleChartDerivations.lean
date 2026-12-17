import Foliation.EquivariantResolution.OrderReductionLiftStatement
import Foliation.EquivariantResolution.ElementaryDerivation
import Foliation.EquivariantResolution.DerivationSheaf
import Foliation.EquivariantResolution.PreservedIdealSheaf
import ResolutionCharZero.MaximalContact.TuningBasic
import ResolutionCharZero.Derivations.SmoothDerivBaseChange
import ResolutionCharZero.Derivations.DivisorLocal
import ResolutionCharZero.Derivations.SheafOrderDrop
import ResolutionCharZero.Coordinates.ChartGeom
import ResolutionCharZero.Coordinates.EtaleCoords
import ResolutionCharZero.ForMathlib.OpensCoprod

universe u
open AlgebraicGeometry CategoryTheory Limits Opposite
set_option linter.style.haveILetI false

namespace Foliation.EquivariantResolution
open Hironaka Statement

theorem opensCoprodDescIsLocalIso : OpensCoprodDescIsLocalIso.{u} := by
  intro Y ι U y
  obtain ⟨⟨i, z⟩, hz⟩ := (sigmaMk fun i => (U i).toScheme).surjective y
  have hz' : (Sigma.ι (fun i => (U i).toScheme) i).base z = y := by simpa using hz
  subst hz'
  refine ⟨(Sigma.ι (fun i => (U i).toScheme) i).opensRange, ⟨z, rfl⟩, ?_⟩
  have : (Sigma.ι (fun i => (U i).toScheme) i).opensRange.ι ≫ opensCoprodDesc Y U =
      (Sigma.ι (fun i => (U i).toScheme) i).isoOpensRange.inv ≫ (U i).ι := by
    rw [← sigmaι_opensCoprodDesc Y U i, ← Category.assoc]
    congr 1
    rw [Iso.eq_inv_comp, Scheme.Hom.isoOpensRange_hom_ι]
  rw [this]
  infer_instance

theorem existsFiniteAffineSNCChartCover : ExistsFiniteAffineSNCChartCover.{u} := by
  intro k _ X p E hc hE
  have key : ∀ x : X, ∃ V : X.Opens, IsAffineOpen V ∧ x ∈ V ∧
      ∃ (m : ℕ) (c : EtaleChart p V m) (a : ℕ → Option (Fin m)),
        (∀ i < E.length, ∀ j < E.length, ∀ t : Fin m, a i = some t → a j = some t → i = j) ∧
        (∀ i, ∀ h : i < E.length, a i = none → restrictIdeal (E[i]'h) V = ⊤) ∧
        (∀ i, ∀ h : i < E.length, ∀ t : Fin m, a i = some t →
          restrictIdeal (E[i]'h) V = c.coordIdeal {t}) := by
    intro x
    obtain ⟨U, hxU, m, c, a, h1, h2, h3⟩ := hE x
    obtain ⟨V, hVB, hxV, hVU⟩ :=
      TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hxU
    exact ⟨V, hVB, hxV, m, c.restrict hVU, a, h1,
      fun i hi hn => restrictIdeal_eq_top_of_le _ hVU (h2 i hi hn),
      fun i hi s hs => restrictIdeal_coordIdeal_of_le hVU c _ {s} (h3 i hi s hs)⟩
  choose V hVa hxV hV using key
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : X => (V x : Set X))
    (fun x => (V x).isOpen) (fun x _ => Set.mem_iUnion.mpr ⟨x, hxV x⟩)
  refine ⟨{ x : X // x ∈ t }, inferInstance, fun i => V i.1, ?_, fun i => ⟨hVa i.1, hV i.1⟩⟩
  refine TopologicalSpace.Opens.ext ?_
  rw [TopologicalSpace.Opens.coe_iSup, TopologicalSpace.Opens.coe_top]
  refine Set.eq_univ_of_univ_subset fun x _ => ?_
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
  exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hxy⟩

theorem admissibleHypersurfaceLeDerivIdealIter : AdmissibleHypersurfaceLeDerivIdealIter.{u} := by
  intro k _ _ X p _ A H m hm h
  rw [idealSheafData_le_iff_stalkIdeal_le]
  intro x
  obtain ⟨U, hU, hxU, hcase⟩ := h x
  rcases hcase with ⟨hdisj, -⟩ | ⟨n, c, j, hH, hmc⟩
  · have hx : x ∉ coSupport A m := fun hx => Set.disjoint_left.mp hdisj hx hxU
    have hx' : x ∉ (derivIdealSheafIter k p (m - 1) A).support := by
      intro hs
      have hs' : x ∈ ((derivIdealSheafIter k p (m - 1) A).support : Set X) := hs
      rw [support_derivIdealSheafIter_eq_coSupport k p A hm] at hs'
      exact hx hs'
    rw [mem_support_iff_stalkIdeal_ne_top, not_not] at hx'
    rw [hx']
    exact le_top
  · have hmem : c.coord j ∈ (maxContactIdeal k p A m).ideal ⟨U, hU⟩ :=
      (isMaxContactCoord_iff_coord_mem k p A m hU c j).mp hmc
    have hHideal :
        H.ideal ⟨U, hU⟩ = Ideal.span (c.coord '' (({j} : Finset (Fin n)) : Set (Fin n))) :=
      c.ideal_eq_span_coord hU H {j} hH
    have hle : H.ideal ⟨U, hU⟩ ≤ (maxContactIdeal k p A m).ideal ⟨U, hU⟩ := by
      rw [hHideal, Finset.coe_singleton, Set.image_singleton, Ideal.span_le,
        Set.singleton_subset_iff]
      exact hmem
    rw [stalkIdeal_eq_map_germ H x ⟨U, hU⟩ hxU,
      stalkIdeal_eq_map_germ (derivIdealSheafIter k p (m - 1) A) x ⟨U, hU⟩ hxU]
    exact Ideal.map_mono hle

theorem derivation_eq_of_eq_on_formallyEtale_coords {k : Type u} [CommRing k] {ι : Type u} {S N : Type u} [CommRing S] [CommRing N]
    [Algebra (MvPolynomial ι k) S] [Algebra k S] [IsScalarTower k (MvPolynomial ι k) S]
    [Algebra.FormallyEtale (MvPolynomial ι k) S] (ρ : S →+* N) (d₁ d₂ : S → N)
    (ha₁ : ∀ a b, d₁ (a + b) = d₁ a + d₁ b) (ha₂ : ∀ a b, d₂ (a + b) = d₂ a + d₂ b)
    (hm₁ : ∀ a b, d₁ (a * b) = ρ a * d₁ b + ρ b * d₁ a)
    (hm₂ : ∀ a b, d₂ (a * b) = ρ a * d₂ b + ρ b * d₂ a)
    (hk₁ : ∀ c : k, d₁ (algebraMap k S c) = 0) (hk₂ : ∀ c : k, d₂ (algebraMap k S c) = 0)
    (hc : ∀ i, d₁ (EtaleCoordinates.coord k ι S i) = d₂ (EtaleCoordinates.coord k ι S i)) (a : S) :
    d₁ a = d₂ a := by
  let _ : Algebra S N := ρ.toAlgebra
  let _ : Algebra k N := (ρ.comp (algebraMap k S)).toAlgebra
  have _ : IsScalarTower k S N := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hsm : ∀ (x : S) (n : N), x • n = ρ x * n := fun _ _ => rfl
  let D : Derivation k S N :=
    { toFun := fun a => d₁ a - d₂ a
      map_add' := fun a b => by simp only [ha₁, ha₂]; ring
      map_smul' := fun c a => by
        simp only [RingHom.id_apply]
        rw [Algebra.smul_def, hm₁, hm₂, hk₁, hk₂, Algebra.smul_def]
        show _ = ρ (algebraMap k S c) * _
        ring
      map_one_eq_zero' := by
        show d₁ 1 - d₂ 1 = 0
        have e₁ := hk₁ 1
        have e₂ := hk₂ 1
        rw [map_one] at e₁ e₂
        rw [e₁, e₂, sub_zero]
      leibniz' := fun a b => by
        show d₁ (a * b) - d₂ (a * b) = a • (d₁ b - d₂ b) + b • (d₁ a - d₂ a)
        rw [hsm, hsm, hm₁, hm₂]
        ring }
  have hL : D.liftKaehlerDifferential = 0 := by
    refine (EtaleCoordinates.basisKaehler k ι S).ext fun i => ?_
    rw [EtaleCoordinates.basisKaehler_apply, Derivation.liftKaehlerDifferential_comp_D]
    show d₁ _ - d₂ _ = (0 : Ω[S⁄k] →ₗ[S] N) _
    rw [hc i, sub_self, LinearMap.zero_apply]
  have h := congrArg (fun L : Ω[S⁄k] →ₗ[S] N => L (KaehlerDifferential.D k S a)) hL
  simp only [Derivation.liftKaehlerDifferential_comp_D, LinearMap.zero_apply] at h
  exact sub_eq_zero.mp h

section ChartDeriv

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {n : ℕ}

private theorem comp_presheaf_map_map {X₁ : Scheme.{u}} {R : CommRingCat.{u}}
    {A B C : (X₁.Opens)ᵒᵖ} (h : R ⟶ X₁.presheaf.obj A) (g₁ : A ⟶ B) (g₂ : B ⟶ C) (g₃ : A ⟶ C) :
    (h ≫ X₁.presheaf.map g₁) ≫ X₁.presheaf.map g₂ = h ≫ X₁.presheaf.map g₃ := by
  rw [Category.assoc, ← Functor.map_comp, Scheme.presheaf_map_eq_of_parallel X₁ (g₁ ≫ g₂) g₃]

theorem opensι_comp_appTop_topIso {X₁ Y₁ : Scheme.{u}} (f : X₁ ⟶ Y₁) (V : X₁.Opens)
    (hV : V ≤ f ⁻¹ᵁ (⊤ : Y₁.Opens)) :
    (V.ι ≫ f).appTop ≫ V.topIso.hom = f.appLE ⊤ V hV := by
  have hR : f.appLE ⊤ V hV = f.app ⊤ ≫ X₁.presheaf.map (homOfLE hV).op := rfl
  simp
  rw [hR]
  exact comp_presheaf_map_map _ _ _ _

noncomputable def etaleChartRestrict (c : EtaleChart p U n) (V : U.toScheme.Opens) : EtaleChart (U.ι ≫ p) V n where
  map := V.ι ≫ c.map
  comp_struct := by rw [Category.assoc, c.comp_struct]
  isEtale := by
    have := c.isEtale
    infer_instance

theorem etaleChartRestrict_coord (c : EtaleChart p U n) (V : U.toScheme.Opens) (s : Fin n) :
    (etaleChartRestrict c V).coord s =
      (c.map.appLE ⊤ V le_top).hom (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s)) := by
  rw [EtaleChart.coord_def, ← opensι_comp_appTop_topIso c.map V le_top]
  rfl

noncomputable def etaleChartPartialDeriv (c : EtaleChart p U n) (t : Fin n) (V : U.toScheme.affineOpens)
    (a : Γ(U.toScheme, V.1)) : Γ(U.toScheme, V.1) :=
  letI := (etaleChartRestrict c V.1).algebra
  letI := Hironaka.sectionsAlgebra k (U.ι ≫ p) V.1
  haveI := (etaleChartRestrict c V.1).isScalarTower
  haveI := (etaleChartRestrict c V.1).algebra_formallyEtale V.2
  EtaleCoordinates.partialDeriv k (ULift.{u} (Fin n)) Γ(U.toScheme, V.1) (ULift.up t) a

theorem etaleChartPartialDeriv_isDerivation (c : EtaleChart p U n) (t : Fin n) (V : U.toScheme.affineOpens) :
    letI := Hironaka.sectionsAlgebra k (U.ι ≫ p) V.1
    ∃ D : Derivation k Γ(U.toScheme, V.1) Γ(U.toScheme, V.1), ⇑D = etaleChartPartialDeriv c t V := by
  letI := (etaleChartRestrict c V.1).algebra
  letI := Hironaka.sectionsAlgebra k (U.ι ≫ p) V.1
  haveI := (etaleChartRestrict c V.1).isScalarTower
  haveI := (etaleChartRestrict c V.1).algebra_formallyEtale V.2
  exact ⟨EtaleCoordinates.partialDeriv k (ULift.{u} (Fin n)) Γ(U.toScheme, V.1) (ULift.up t), rfl⟩

theorem etaleChartPartialDeriv_isElementaryDerivation (c : EtaleChart p U n) (t : Fin n) (V : U.toScheme.affineOpens) :
    IsElementaryDerivation (Hironaka.sectionsAlgebraMap k (U.ι ≫ p) V.1) (etaleChartPartialDeriv c t V) :=
  (derivation_exists_iff_isElementaryDerivation _ _).mp (etaleChartPartialDeriv_isDerivation c t V)

theorem etaleCoordinates_coord_etaleChartRestrict (c : EtaleChart p U n) (V : U.toScheme.Opens) (i : ULift.{u} (Fin n)) :
    @EtaleCoordinates.coord k _ (ULift.{u} (Fin n)) Γ(U.toScheme, V) _ (etaleChartRestrict c V).algebra i =
      (c.map.appLE ⊤ V le_top).hom (AffineSpace.coord (Spec (CommRingCat.of k)) i) := by
  rw [show i = ULift.up i.down from rfl, EtaleChart.coordinates_coord, etaleChartRestrict_coord]

theorem etaleChartPartialDeriv_coord (c : EtaleChart p U n) (t : Fin n) (V : U.toScheme.affineOpens)
    (i : ULift.{u} (Fin n)) :
    etaleChartPartialDeriv c t V ((c.map.appLE ⊤ V.1 le_top).hom (AffineSpace.coord (Spec (CommRingCat.of k)) i)) =
      if ULift.up t = i then 1 else 0 := by
  classical
  rw [← etaleCoordinates_coord_etaleChartRestrict c V.1 i]
  letI := (etaleChartRestrict c V.1).algebra
  letI := Hironaka.sectionsAlgebra k (U.ι ≫ p) V.1
  haveI := (etaleChartRestrict c V.1).isScalarTower
  haveI := (etaleChartRestrict c V.1).algebra_formallyEtale V.2
  exact EtaleCoordinates.partialDeriv_coord k (ULift.{u} (Fin n)) Γ(U.toScheme, V.1) (ULift.up t) i

theorem etaleChartPartialDeriv_restrict (c : EtaleChart p U n) (t : Fin n) (V V' : U.toScheme.affineOpens)
    (h : V'.1 ≤ V.1) (a : Γ(U.toScheme, V.1)) :
    etaleChartPartialDeriv c t V' ((U.toScheme.presheaf.map (homOfLE h).op).hom a) =
      (U.toScheme.presheaf.map (homOfLE h).op).hom (etaleChartPartialDeriv c t V a) := by
  classical
  set ρ := (U.toScheme.presheaf.map (homOfLE h).op).hom with hρ
  have hres : ∀ x : k, ρ (Hironaka.sectionsAlgebraMap k (U.ι ≫ p) V.1 x) =
      Hironaka.sectionsAlgebraMap k (U.ι ≫ p) V'.1 x := by
    intro x
    simp only [hρ, Hironaka.sectionsAlgebraMap_eq]
    rw [← CommRingCat.comp_apply, Category.assoc, Scheme.Hom.appLE_map]
  have hcoord : ∀ i : ULift.{u} (Fin n),
      ρ ((c.map.appLE ⊤ V.1 le_top).hom (AffineSpace.coord (Spec (CommRingCat.of k)) i)) =
        (c.map.appLE ⊤ V'.1 le_top).hom (AffineSpace.coord (Spec (CommRingCat.of k)) i) := by
    intro i
    have e := Scheme.Hom.appLE_map c.map (U := ⊤) (le_top : V.1 ≤ c.map ⁻¹ᵁ ⊤) (homOfLE h).op
    exact congrArg (fun g => g.hom (AffineSpace.coord (Spec (CommRingCat.of k)) i)) e
  obtain ⟨a₁, m₁, k₁⟩ := etaleChartPartialDeriv_isElementaryDerivation c t V
  obtain ⟨a₂, m₂, k₂⟩ := etaleChartPartialDeriv_isElementaryDerivation c t V'
  letI := (etaleChartRestrict c V.1).algebra
  letI := Hironaka.sectionsAlgebra k (U.ι ≫ p) V.1
  haveI := (etaleChartRestrict c V.1).isScalarTower
  haveI := (etaleChartRestrict c V.1).algebra_formallyEtale V.2
  refine derivation_eq_of_eq_on_formallyEtale_coords (k := k) (ι := ULift.{u} (Fin n)) ρ (fun x => etaleChartPartialDeriv c t V' (ρ x))
    (fun x => ρ (etaleChartPartialDeriv c t V x)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ a
  · intro x y
    simp only [map_add, a₂]
  · intro x y
    simp only [a₁, map_add]
  · intro x y
    simp only [map_mul, m₂]
  · intro x y
    simp only [m₁, map_mul, map_add]
  · intro x
    show etaleChartPartialDeriv c t V' (ρ (Hironaka.sectionsAlgebraMap k (U.ι ≫ p) V.1 x)) = 0
    rw [hres, k₂]
  · intro x
    show ρ (etaleChartPartialDeriv c t V (Hironaka.sectionsAlgebraMap k (U.ι ≫ p) V.1 x)) = 0
    rw [k₁, map_zero]
  · intro i
    show etaleChartPartialDeriv c t V' (ρ (@EtaleCoordinates.coord k _ (ULift.{u} (Fin n)) Γ(U.toScheme, V.1) _
        (etaleChartRestrict c V.1).algebra i)) =
      ρ (etaleChartPartialDeriv c t V (@EtaleCoordinates.coord k _ (ULift.{u} (Fin n)) Γ(U.toScheme, V.1) _
        (etaleChartRestrict c V.1).algebra i))
    rw [etaleCoordinates_coord_etaleChartRestrict, hcoord, etaleChartPartialDeriv_coord, etaleChartPartialDeriv_coord]
    split_ifs <;> simp

noncomputable def etaleChartCoordDerivation (c : EtaleChart p U n) (t : Fin n) :
    SchemeDerivation k U.toScheme (U.ι ≫ p) where
  der := etaleChartPartialDeriv c t
  isDerivation := etaleChartPartialDeriv_isDerivation c t
  map_restrict := fun V V' h a => etaleChartPartialDeriv_restrict c t V V' h a

end ChartDeriv

theorem etaleChartCoordDerivationExists : EtaleChartCoordDerivationExists.{u} := by
  intro k _ X p U n c t
  refine ⟨etaleChartCoordDerivation c t, ?_⟩
  intro V s
  show etaleChartPartialDeriv c t V _ = _
  rw [etaleChartPartialDeriv_coord]
  by_cases hst : s = t
  · subst hst; simp
  · rw [if_neg hst, if_neg]
    intro h
    exact hst (congrArg ULift.down h).symm

section Correction

variable {k : Type u} [Field k]

noncomputable def globalSectionSMulDerivation {Y : Scheme.{u}} {q : Y ⟶ Spec (CommRingCat.of k)} (f : Γ(Y, ⊤))
    (δ : SchemeDerivation k Y q) : SchemeDerivation k Y q where
  der V b := (Y.presheaf.map (homOfLE (le_top : V.1 ≤ ⊤)).op).hom f * δ.der V b
  isDerivation V := by
    letI := Hironaka.sectionsAlgebra k q V.1
    obtain ⟨D, hD⟩ := δ.isDerivation V
    refine ⟨((Y.presheaf.map (homOfLE (le_top : V.1 ≤ ⊤)).op).hom f) • D, ?_⟩
    funext b
    rw [Derivation.smul_apply, hD, smul_eq_mul]
  map_restrict V V' h b := by
    rw [map_mul, δ.map_restrict, presheafMap_presheafMap_homOfLE]

theorem preserves_sub {Y : Scheme.{u}} {q : Y ⟶ Spec (CommRingCat.of k)} (θ₁ θ₂ : SchemeDerivation k Y q)
    (J : Y.IdealSheafData) (h₁ : θ₁.Preserves J) (h₂ : θ₂.Preserves J) : (SchemeDerivation.sub θ₁ θ₂).Preserves J :=
  fun V b hb => Ideal.sub_mem _ (h₁ V b hb) (h₂ V b hb)

theorem preserves_top {Y : Scheme.{u}} {q : Y ⟶ Spec (CommRingCat.of k)} (θ : SchemeDerivation k Y q) :
    θ.Preserves ⊤ :=
  fun V b _ => by rw [Scheme.IdealSheafData.ideal_top]; trivial

theorem preserves_of_span_singleton_affine {Y : Scheme.{u}} [IsAffine Y] {q : Y ⟶ Spec (CommRingCat.of k)}
    (δ : SchemeDerivation k Y q) (J : Y.IdealSheafData) (y : Γ(Y, ⊤))
    (hJ : J.ideal ⟨⊤, isAffineOpen_top Y⟩ = Ideal.span {y})
    (hy : δ.der ⟨⊤, isAffineOpen_top Y⟩ y ∈ Ideal.span {y}) : δ.Preserves J := by
  refine preserves_of_locally_preservesOnAffine δ J fun x => ⟨⟨⊤, isAffineOpen_top Y⟩, trivial, ?_⟩
  intro b hb
  rw [hJ] at hb ⊢
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hb
  obtain ⟨-, hm, -⟩ := δ.isElementaryDerivation_der ⟨⊤, isAffineOpen_top Y⟩
  rw [hm]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hy)
    (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self y))

variable {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)} {U : X.Opens} {n : ℕ}

theorem coordIdeal_singleton_top [IsAffine U.toScheme] (c : EtaleChart p U n) (s : Fin n) :
    (c.coordIdeal {s}).ideal ⟨⊤, isAffineOpen_top _⟩ =
      Ideal.span {((c.map.appLE ⊤ ⊤ le_top).hom
        (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s)))} := by
  rw [EtaleChart.coordIdeal_eq, Scheme.IdealSheafData.comap_ideal_eq_map_appLE _ c.map
    ⟨⊤, isAffineOpen_top _⟩ ⟨⊤, isAffineOpen_top _⟩ le_top, coordSubspaceIdeal_eq,
    Scheme.IdealSheafData.ofIdealTop_ideal_top, Ideal.map_span]
  congr 1
  simp

end Correction

theorem existsChartCorrectedDerivation : ExistsChartCorrectedDerivation.{u} := by
  intro k _ _ X p _ U hU m c E a hinj hnone hsome H F hE W μ hμ hHN θ hθW hθF θU hθU
  subst hE
  have hUa : IsAffine U.toScheme := hU
  let T : U.toScheme.affineOpens := ⟨⊤, isAffineOpen_top _⟩
  have hθN : θ.Preserves (derivIdealSheafIter k p (μ - 1) W) := (preservesDerivIdealIterAndTuned k X p θ W hθW).1 (μ - 1)
  have hθUT : ∀ s, θU.Preserves ((tunedSheaf k p W μ s).comap U.ι) := fun s =>
    preservesComapOfLift k X U.toScheme p (U.ι ≫ p) U.ι θ θU _ hθU ((preservesDerivIdealIterAndTuned k X p θ W hθW).2 μ s)
  have hθUF : ∀ D ∈ F, θU.Preserves (D.comap U.ι) := fun D hD =>
    preservesComapOfLift k X U.toScheme p (U.ι ≫ p) U.ι θ θU _ hθU (hθF D hD)
  rcases h0 : a 0 with _ | t
  · refine ⟨θU, hθUT, ?_, ?_⟩
    · intro D hD
      rcases List.mem_cons.mp hD with rfl | hD
      · have e : restrictIdeal D U = ⊤ := hnone 0 (by simp) h0
        rw [← restrictIdeal_eq, e]
        exact preserves_top θU
      · exact hθUF D hD
    · intro x
      refine ⟨T, trivial, 0, Fin.elim0, Fin.elim0, fun l => l.elim0, fun l => l.elim0, fun s => ?_⟩
      show θU.der T s - θU.der T s = _
      simp
  · let y : Fin m → Γ(U.toScheme, ⊤) := fun s =>
      (c.map.appLE ⊤ ⊤ le_top).hom (AffineSpace.coord (Spec (CommRingCat.of k)) (ULift.up s))
    let δ := etaleChartCoordDerivation c t
    have hδ : ∀ s, δ.der T (y s) = if s = t then 1 else 0 := by
      intro s
      show etaleChartPartialDeriv c t T _ = _
      rw [etaleChartPartialDeriv_coord]
      by_cases hst : s = t
      · subst hst; simp
      · rw [if_neg hst, if_neg]
        intro h
        exact hst (congrArg ULift.down h).symm
    let f := θU.der T (y t)
    let η := globalSectionSMulDerivation f δ
    have hη : ∀ b, η.der T b = f * δ.der T b := by
      intro b
      show (U.toScheme.presheaf.map (homOfLE (le_top : T.1 ≤ ⊤)).op).hom f * _ = _
      rw [presheafMap_homOfLE_self]
    have hHU : (H.comap U.ι).ideal T = Ideal.span {y t} := by
      have e : restrictIdeal H U = c.coordIdeal {t} := hsome 0 (by simp) t h0
      rw [← restrictIdeal_eq, e, coordIdeal_singleton_top]
    have hf : f ∈ ((derivIdealSheafIter k p (μ - 1) W).comap U.ι).ideal T := by
      have hy : y t ∈ ((derivIdealSheafIter k p (μ - 1) W).comap U.ι).ideal T := by
        have hle := Scheme.IdealSheafData.comap_mono U.ι hHN
        rw [Scheme.IdealSheafData.le_def] at hle
        refine hle T ?_
        rw [hHU]
        exact Ideal.mem_span_singleton_self _
      exact preservesComapOfLift k X U.toScheme p (U.ι ≫ p) U.ι θ θU _ hθU hθN T (y t) hy
    have hInN : LocallyInIdealDerivations η ((derivIdealSheafIter k p (μ - 1) W).comap U.ι) := by
      intro x
      refine ⟨T, trivial, 1, fun _ => f, fun _ => δ.der T, fun _ => hf, fun _ => δ.isDerivation T,
        fun b => ?_⟩
      rw [hη, Fin.sum_univ_one]
    refine ⟨SchemeDerivation.sub θU η, fun s => ?_, ?_, ?_⟩
    · refine preserves_sub θU η _ (hθUT s) ?_
      rw [← tunedSheaf_comap k p U.ι W μ s]
      refine preservesTunedOfLocallyInMaxContactDer k U.toScheme (U.ι ≫ p) (W.comap U.ι) μ s η ?_
      rw [derivIdealSheafIter_comap k p U.ι (μ - 1) W]
      exact hInN
    · intro D hD
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hD
      rcases i with _ | i
      · refine preserves_of_span_singleton_affine _ _ (y t) hHU ?_
        show θU.der T (y t) - η.der T (y t) ∈ _
        rw [hη, hδ, if_pos rfl, mul_one, sub_self]
        exact Ideal.zero_mem _
      · have hmem : (H :: F)[i + 1] ∈ F := by
          simp only [List.getElem_cons_succ]
          exact List.getElem_mem _
        refine preserves_sub θU η _ (hθUF _ hmem) ?_
        rcases hai : a (i + 1) with _ | s
        · have e : restrictIdeal ((H :: F)[i + 1]) U = ⊤ := hnone (i + 1) hi hai
          rw [← restrictIdeal_eq, e]
          exact preserves_top η
        · have hst : s ≠ t := by
            rintro rfl
            exact absurd (hinj (i + 1) hi 0 (by simp) s hai h0) (by omega)
          have e : restrictIdeal ((H :: F)[i + 1]) U = c.coordIdeal {s} := hsome (i + 1) hi s hai
          refine preserves_of_span_singleton_affine _ _ (y s) ?_ ?_
          · rw [← restrictIdeal_eq, e, coordIdeal_singleton_top]
          · rw [hη, hδ, if_neg hst, mul_zero]
            exact Ideal.zero_mem _
    · intro x
      refine ⟨T, trivial, 1, fun _ => f, fun _ => δ.der T, fun _ => hf, fun _ => δ.isDerivation T,
        fun b => ?_⟩
      show θU.der T b - (θU.der T b - η.der T b) = _
      rw [sub_sub_cancel, hη, Fin.sum_univ_one]

end Foliation.EquivariantResolution
