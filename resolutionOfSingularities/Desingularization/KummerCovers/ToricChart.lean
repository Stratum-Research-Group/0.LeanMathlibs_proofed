import Desingularization.ToricNormalizationOfLogResolution

open AlgebraicGeometry CategoryTheory Limits TensorProduct

universe u
namespace Desingularization.SemistableModelConstruction.ToricModels.KummerCovers

noncomputable abbrev bcY {O : Type u} [CommRing O] {X W : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of O)) (π : W ⟶ X)
    (O' : Type u) [CommRing O'] [Algebra O O'] : Scheme.{u} :=
  pullback (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap O O')))

noncomputable abbrev BaseChangeToSpec {O : Type u} [CommRing O] {X W : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of O)) (π : W ⟶ X)
    (O' : Type u) [CommRing O'] [Algebra O O'] : bcY f π O' ⟶ Spec (CommRingCat.of O') :=
  pullback.snd _ _

def specialFiberCompl {O' : Type u} [CommRing O'] [IsLocalRing O'] {Y : Scheme.{u}} (p : Y ⟶ Spec (CommRingCat.of O')) :
    Y.Opens :=
  ⟨{y | p y ≠ IsLocalRing.closedPoint O'},
    (((PrimeSpectrum.isClosed_singleton_iff_isMaximal (IsLocalRing.closedPoint O')).2
      (IsLocalRing.maximalIdeal.isMaximal O')).preimage p.base.hom.continuous).isOpen_compl⟩

noncomputable abbrev awayPullbackFst {O' : Type u} [CommRing O'] {Y : Scheme.{u}} (p : Y ⟶ Spec (CommRingCat.of O')) (ϖ' : O') :
    pullback p (Spec.map (CommRingCat.ofHom (algebraMap O' (Localization.Away ϖ')))) ⟶ Y :=
  pullback.fst _ _

noncomputable abbrev awayNormalization {O : Type u} [CommRing O] {X W : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of O)) (π : W ⟶ X)
    (O' : Type u) [CommRing O'] [Algebra O O'] (ϖ' : O') : Scheme.{u} :=
  (awayPullbackFst (Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.BaseChangeToSpec f π O') ϖ').normalization

noncomputable abbrev fromAwayNormalization {O : Type u} [CommRing O] {X W : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of O)) (π : W ⟶ X)
    (O' : Type u) [CommRing O'] [Algebra O O'] (ϖ' : O') : awayNormalization f π O' ϖ' ⟶ bcY f π O' :=
  (awayPullbackFst (Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.BaseChangeToSpec f π O') ϖ').fromNormalization

noncomputable def globalSection {R : Type u} [CommRing R] {V : Scheme.{u}} (g : V ⟶ Spec (CommRingCat.of R)) (r : R) :
    Γ(V, ⊤) :=
  g.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r)

noncomputable def sectionOver {R : Type u} [CommRing R] {V : Scheme.{u}} (g : V ⟶ Spec (CommRingCat.of R)) (U : V.Opens) :
    R →+* Γ(V, U) :=
  (V.presheaf.map (homOfLE le_top).op).hom.comp (g.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom)

def IsMonomialAt {O : Type u} [CommRing O] {W : Scheme.{u}} (g : W ⟶ Spec (CommRingCat.of O)) (ϖ : O) (m : ℕ) (w : W) :
    Prop :=
  ∃ (n : ℕ) (x : Fin n → W.presheaf.stalk w) (a : Fin n → ℕ) (e : (W.presheaf.stalk w)ˣ),
    Desingularization.IsRegularSystemOfParameters (W.presheaf.stalk w) n x ∧ (∀ i, a i = 0 ∨ a i ∣ m) ∧
      (W.presheaf.germ ⊤ w trivial).hom (globalSection g ϖ) = e * ∏ i, x i ^ a i

def ToricChartAt (O' : Type u) [CommRing O'] {V : Scheme.{u}} (g : V ⟶ Spec (CommRingCat.of O')) (v : V) : Prop :=
  ∃ (U : V.Opens) (n k s : ℕ) (nr : Fin k → (Fin n → ℤ) →+ ℤ) (q₀ : Fin n → ℤ) (hq : ∀ i, nr i q₀ = 1) (ϖ : O')
    (h : (U : Scheme.{u}) ⟶ Spec (CommRingCat.of (ToricModel O' (monomialCone nr) ⟨q₀, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one hq⟩ s ϖ))),
    v ∈ U ∧ (∀ a, (∀ i, nr i a = 0) → a = 0) ∧ Irreducible ϖ ∧ Etale h ∧
    h ≫ Spec.map (CommRingCat.ofHom (algebraMap O' (ToricModel O' (monomialCone nr) ⟨q₀, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one hq⟩ s ϖ))) =
      U.ι ≫ g

theorem isLocallyToric_iff_forall_toricChartAt (O' : Type u) [CommRing O'] {V : Scheme.{u}} (g : V ⟶ Spec (CommRingCat.of O')) :
    IsLocallyToric O' g ↔ ∀ v, ToricChartAt O' g v := Iff.rfl

abbrev ModelPoly (O : Type u) [CommRing O] (r s : ℕ) : Type u := MvPolynomial (Fin r ⊕ Fin s) O

noncomputable def modelRel {O : Type u} [CommRing O] {r : ℕ} (s d : ℕ) (a' : Fin r → ℕ) (ϖ : O) : ModelPoly O r s :=
  (∏ i, MvPolynomial.X (Sum.inl i) ^ (d * a' i)) - MvPolynomial.C ϖ

abbrev KummerCover {A : Type u} [CommRing A] (d : ℕ) (u : Aˣ) : Type u :=
  AdjoinRoot (Polynomial.X ^ d - Polynomial.C (u : A))

noncomputable def chartMap {O A : Type u} [CommRing O] [CommRing A] (σ : O →+* A) {r s d : ℕ} (u : Aˣ)
    (x : Fin r → A) (y : Fin s → A) (v : Fin r → (KummerCover d u)ˣ) : ModelPoly O r s →+* KummerCover d u :=
  MvPolynomial.eval₂Hom ((AdjoinRoot.of _).comp σ)
    (Sum.elim (fun i => (v i : KummerCover d u) * AdjoinRoot.of _ (x i)) (fun j => AdjoinRoot.of _ (y j)))

def ChartData {O A : Type u} [CommRing O] [CommRing A] (σ : O →+* A) (ϖ : O) (m : ℕ) {r s d : ℕ} (a' : Fin r → ℕ)
    (u : Aˣ) (x : Fin r → A) (y : Fin s → A) (v : Fin r → (KummerCover d u)ˣ) : Prop :=
  0 < r ∧ 0 < d ∧ (∀ i, 0 < a' i ∧ d * a' i ∣ m) ∧ (∃ c : Fin r → ℤ, ∑ i, c i * (a' i : ℤ) = 1) ∧
    σ ϖ = u * ∏ i, x i ^ (d * a' i) ∧
    ∏ i, (v i : KummerCover d u) ^ a' i = AdjoinRoot.root _ ∧
    ∃ hφ : ∀ p ∈ Ideal.span {modelRel s d a' ϖ}, chartMap σ u x y v p = 0,
      (Ideal.Quotient.lift (Ideal.span {modelRel s d a' ϖ}) (chartMap σ u x y v) hφ).Etale

def ExistsUniformizerRootExtension : Prop :=
  ∀ (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O], CharZero (IsLocalRing.ResidueField O) →
    ∀ ϖ : O, Irreducible ϖ → ∀ m : ℕ, 0 < m →
      ∃ (O' : Type u) (_ : CommRing O') (_ : IsDomain O') (_ : IsDiscreteValuationRing O') (_ : Algebra O O')
        (ϖ' : O'), Irreducible ϖ' ∧ algebraMap O O' ϖ = ϖ' ^ m ∧ Module.Finite O O'

def ExistsMultiplicityBoundOnSpecialFiber : Prop :=
  ∀ (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O], CharZero (IsLocalRing.ResidueField O) →
    ∀ (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of O)), IsFlatModelWithSmoothGenericFiber f →
      ∀ B : TopologicalSpace.Closeds X, (B : Set X) = specialFiber f →
      ∀ (J : X.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ X), Desingularization.IsStrictLogResolution B J π →
      ∀ ϖ : O, Irreducible ϖ → ∃ m : ℕ, 0 < m ∧
        ∀ w : W, (π ≫ f) w = IsLocalRing.closedPoint O → IsMonomialAt (π ≫ f) ϖ m w

def ExistsLocalKummerChart : Prop :=
  ∀ (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O], CharZero (IsLocalRing.ResidueField O) →
    ∀ (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of O)), IsFlatModelWithSmoothGenericFiber f →
      ∀ B : TopologicalSpace.Closeds X, (B : Set X) = specialFiber f →
      ∀ (J : X.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ X), Desingularization.IsStrictLogResolution B J π →
      ∀ ϖ : O, Irreducible ϖ → ∀ m : ℕ, 0 < m →
      ∀ w : W, (π ≫ f) w = IsLocalRing.closedPoint O → IsMonomialAt (π ≫ f) ϖ m w →
        ∃ (U : W.affineOpens) (_ : w ∈ U.1) (r s d : ℕ) (a' : Fin r → ℕ) (u : Γ(W, U.1)ˣ)
          (x : Fin r → Γ(W, U.1)) (y : Fin s → Γ(W, U.1)) (v : Fin r → (KummerCover d u)ˣ),
          ChartData (sectionOver (π ≫ f) U.1) ϖ m a' u x y v

def IntegralClosureFiniteAndEtaleOverToric : Prop :=
  ∀ (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O], CharZero (IsLocalRing.ResidueField O) →
  ∀ (O' : Type u) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra O O'] (ϖ : O) (ϖ' : O') (m : ℕ),
    0 < m → Irreducible ϖ → Irreducible ϖ' → algebraMap O O' ϖ = ϖ' ^ m → Module.Finite O O' →
  ∀ (A : Type u) [CommRing A] [Algebra O A],
  ∀ (r s d : ℕ) (a' : Fin r → ℕ) (u : Aˣ) (x : Fin r → A) (y : Fin s → A) (v : Fin r → (KummerCover d u)ˣ),
    ChartData (algebraMap O A) ϖ m a' u x y v →
    ∃ (C : Type u) (_ : CommRing C) (_ : Algebra (A ⊗[O] O') C)
      (_ : Algebra C (Localization.Away ((1 : A) ⊗ₜ[O] ϖ')))
      (_ : IsScalarTower (A ⊗[O] O') C (Localization.Away ((1 : A) ⊗ₜ[O] ϖ'))),
      Module.Finite (A ⊗[O] O') C ∧ IsIntegralClosure C (A ⊗[O] O') (Localization.Away ((1 : A) ⊗ₜ[O] ϖ')) ∧
      ∃ (n k s' : ℕ) (nr : Fin k → (Fin n → ℤ) →+ ℤ) (q₀ : Fin n → ℤ) (hq : ∀ i, nr i q₀ = 1)
        (ψ : ToricModel O' (monomialCone nr) ⟨q₀, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one hq⟩ s' ϖ' →+* C),
        (∀ a, (∀ i, nr i a = 0) → a = 0) ∧ ψ.Etale ∧
        ψ.comp (algebraMap O' _) =
          (algebraMap (A ⊗[O] O') C).comp Algebra.TensorProduct.includeRight.toRingHom

def ToricChartsOverClosedPoint : Prop :=
  ∀ (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O], CharZero (IsLocalRing.ResidueField O) →
    ∀ (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of O)), IsFlatModelWithSmoothGenericFiber f →
      ∀ B : TopologicalSpace.Closeds X, (B : Set X) = specialFiber f →
      ∀ (J : X.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ X), Desingularization.IsStrictLogResolution B J π →
      ∀ (m : ℕ) (O' : Type u) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra O O']
        (ϖ : O) (ϖ' : O'), 0 < m → Irreducible ϖ → Irreducible ϖ' → algebraMap O O' ϖ = ϖ' ^ m →
        Module.Finite O O' → (∀ w : W, (π ≫ f) w = IsLocalRing.closedPoint O → IsMonomialAt (π ≫ f) ϖ m w) →
        ∀ v : awayNormalization f π O' ϖ', (fromAwayNormalization f π O' ϖ' ≫ Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.BaseChangeToSpec f π O') v = IsLocalRing.closedPoint O' →
          ToricChartAt O' (fromAwayNormalization f π O' ϖ' ≫ Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.BaseChangeToSpec f π O') v

def ToricChartsAwayFromClosedPoint : Prop :=
  ∀ (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O], CharZero (IsLocalRing.ResidueField O) →
    ∀ (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of O)), IsFlatModelWithSmoothGenericFiber f →
      ∀ B : TopologicalSpace.Closeds X, (B : Set X) = specialFiber f →
      ∀ (J : X.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ X), Desingularization.IsStrictLogResolution B J π →
      ∀ (m : ℕ) (O' : Type u) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra O O']
        (ϖ : O) (ϖ' : O'), 0 < m → Irreducible ϖ → Irreducible ϖ' → algebraMap O O' ϖ = ϖ' ^ m →
        Module.Finite O O' →
        IsIso (fromAwayNormalization f π O' ϖ' ∣_ specialFiberCompl (Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.BaseChangeToSpec f π O')) ∧
        ∀ v : awayNormalization f π O' ϖ', (fromAwayNormalization f π O' ϖ' ≫ Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.BaseChangeToSpec f π O') v ≠ IsLocalRing.closedPoint O' →
          ToricChartAt O' (fromAwayNormalization f π O' ϖ' ≫ Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.BaseChangeToSpec f π O') v

def KummerNormalizationIsFinite : Prop :=
  ∀ (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O], CharZero (IsLocalRing.ResidueField O) →
    ∀ (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of O)), IsFlatModelWithSmoothGenericFiber f →
      ∀ B : TopologicalSpace.Closeds X, (B : Set X) = specialFiber f →
      ∀ (J : X.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ X), Desingularization.IsStrictLogResolution B J π →
      ∀ (m : ℕ) (O' : Type u) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra O O']
        (ϖ : O) (ϖ' : O'), 0 < m → Irreducible ϖ → Irreducible ϖ' → algebraMap O O' ϖ = ϖ' ^ m →
        Module.Finite O O' → (∀ w : W, (π ≫ f) w = IsLocalRing.closedPoint O → IsMonomialAt (π ≫ f) ϖ m w) →
        IsFinite (fromAwayNormalization f π O' ϖ')

def NormalOfLocallyToric : Prop :=
  ∀ (O' : Type u) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] (V : Scheme.{u})
    (g : V ⟶ Spec (CommRingCat.of O')), IsLocallyToric O' g →
      ∀ v : V, IsDomain (V.presheaf.stalk v) ∧ IsIntegrallyClosed (V.presheaf.stalk v)

def FlatOfLocallyToric : Prop :=
  ∀ (O' : Type u) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] (V : Scheme.{u})
    (g : V ⟶ Spec (CommRingCat.of O')), IsLocallyToric O' g → Flat g

def ReducedSpecialFiberOfLocallyToric : Prop :=
  ∀ (O' : Type u) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] (V : Scheme.{u})
    (g : V ⟶ Spec (CommRingCat.of O')), IsLocallyToric O' g →
      IsReduced (pullback g (Spec.map (CommRingCat.ofHom (IsLocalRing.residue O'))))

theorem kummerNormal_of_toricCharts (h1 : ExistsUniformizerRootExtension.{u}) (h2 : ExistsMultiplicityBoundOnSpecialFiber.{u}) (hS : ToricChartsOverClosedPoint.{u})
    (hG : ToricChartsAwayFromClosedPoint.{u}) (hF : KummerNormalizationIsFinite.{u}) (hN : NormalOfLocallyToric.{u}) (hFl : FlatOfLocallyToric.{u})
    (hR : ReducedSpecialFiberOfLocallyToric.{u}) : ExistsKummerNormalizedBaseChange.{u} := by
  intro O _ _ _ h0 X f hf B hB J W π hπ
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨m, hm, hmono⟩ := h2 O h0 X f hf B hB J W π hπ ϖ hϖ
  obtain ⟨O', _, _, _, _, ϖ', hϖ', he, hfin⟩ := h1 O h0 ϖ hϖ m hm
  have hT : IsLocallyToric O' (fromAwayNormalization f π O' ϖ' ≫ Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.BaseChangeToSpec f π O') := fun v => by
    by_cases hv : (fromAwayNormalization f π O' ϖ' ≫ Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.BaseChangeToSpec f π O') v = IsLocalRing.closedPoint O'
    · exact hS O h0 X f hf B hB J W π hπ m O' ϖ ϖ' hm hϖ hϖ' he hfin hmono v hv
    · exact (hG O h0 X f hf B hB J W π hπ m O' ϖ ϖ' hm hϖ hϖ' he hfin).2 v hv
  refine ⟨m, O', inferInstance, inferInstance, inferInstance, inferInstance, ϖ, ϖ', awayNormalization f π O' ϖ',
    fromAwayNormalization f π O' ϖ', hm, hϖ, hϖ', he, hfin, hF O h0 X f hf B hB J W π hπ m O' ϖ ϖ' hm hϖ hϖ' he hfin hmono,
    hFl O' _ _ hT, hN O' _ _ hT, ⟨specialFiberCompl (Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.BaseChangeToSpec f π O'), fun _ => Iff.rfl,
      (hG O h0 X f hf B hB J W π hπ m O' ϖ ϖ' hm hϖ hϖ' he hfin).1⟩, hT, hR O' _ _ hT⟩

def NormalizationLocallyIntegralClosure : Prop :=
  ∀ (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (X W : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of O)) (π : W ⟶ X) (O' : Type u) [CommRing O'] [IsDomain O']
    [IsDiscreteValuationRing O'] [Algebra O O'] (ϖ' : O') (U : W.affineOpens),
    letI := (sectionOver (π ≫ f) U.1).toAlgebra
    ∀ (C : Type u) [CommRing C] [Algebra (Γ(W, U.1) ⊗[O] O') C]
      [Algebra C (Localization.Away ((1 : Γ(W, U.1)) ⊗ₜ[O] ϖ'))]
      [IsScalarTower (Γ(W, U.1) ⊗[O] O') C (Localization.Away ((1 : Γ(W, U.1)) ⊗ₜ[O] ϖ'))],
      Module.Finite (Γ(W, U.1) ⊗[O] O') C →
      IsIntegralClosure C (Γ(W, U.1) ⊗[O] O') (Localization.Away ((1 : Γ(W, U.1)) ⊗ₜ[O] ϖ')) →
      ∃ (Vo : (awayNormalization f π O' ϖ').Opens) (e : (Vo : Scheme.{u}) ≅ Spec (CommRingCat.of C)),
        (∀ v, v ∈ Vo ↔ pullback.fst (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap O O')))
          (fromAwayNormalization f π O' ϖ' v) ∈ U.1) ∧
        e.hom ≫ Spec.map (CommRingCat.ofHom
          ((algebraMap (Γ(W, U.1) ⊗[O] O') C).comp Algebra.TensorProduct.includeRight.toRingHom)) =
          Vo.ι ≫ fromAwayNormalization f π O' ϖ' ≫ Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.BaseChangeToSpec f π O' ∧
        IsFinite (fromAwayNormalization f π O' ϖ' ∣_ (pullback.fst (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap O O'))) ⁻¹ᵁ U.1))

def ToricChartsOverClosedPointOfLocalCharts : Prop := ExistsLocalKummerChart.{u} → IntegralClosureFiniteAndEtaleOverToric.{u} → NormalizationLocallyIntegralClosure.{u} → ToricChartsOverClosedPoint.{u}

def KummerNormalizationIsFiniteOfCharts : Prop :=
  ExistsLocalKummerChart.{u} → IntegralClosureFiniteAndEtaleOverToric.{u} → NormalizationLocallyIntegralClosure.{u} → ToricChartsAwayFromClosedPoint.{u} → KummerNormalizationIsFinite.{u}

theorem kummerNormal_of_localCharts_and_links (h1 : ExistsUniformizerRootExtension.{u}) (h2 : ExistsMultiplicityBoundOnSpecialFiber.{u}) (h3 : ExistsLocalKummerChart.{u})
    (h4 : IntegralClosureFiniteAndEtaleOverToric.{u}) (h5 : NormalizationLocallyIntegralClosure.{u}) (hG : ToricChartsAwayFromClosedPoint.{u}) (hN : NormalOfLocallyToric.{u})
    (hFl : FlatOfLocallyToric.{u}) (hR : ReducedSpecialFiberOfLocallyToric.{u}) (lS : ToricChartsOverClosedPointOfLocalCharts.{u}) (lF : KummerNormalizationIsFiniteOfCharts.{u}) :
    ExistsKummerNormalizedBaseChange.{u} :=
  Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.kummerNormal_of_toricCharts h1 h2 (lS h3 h4 h5) hG (lF h3 h4 h5 hG) hN hFl hR

end Desingularization.SemistableModelConstruction.ToricModels.KummerCovers
