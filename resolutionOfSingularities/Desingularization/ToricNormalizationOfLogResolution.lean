import Desingularization.Statements

open AlgebraicGeometry CategoryTheory

universe u
namespace Desingularization.LogResolution.ModelsOverDVR.ResidueCharZero

def _root_.Desingularization.SemistableModelConstruction.ToricModels.IsFlatModelWithSmoothGenericFiber {O : Type u} [CommRing O] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of O)) : Prop :=
  IsSeparated f ∧ LocallyOfFiniteType f ∧ QuasiCompact f ∧ Flat f ∧
    Smooth (Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O)))))

def _root_.Desingularization.SemistableModelConstruction.ToricModels.specialFiber {O : Type u} [CommRing O] [IsLocalRing O] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of O)) : Set X :=
  {x | f x = IsLocalRing.closedPoint O}

def _root_.Desingularization.SemistableModelConstruction.ToricModels.monomialCone {n k : ℕ} (nr : Fin k → (Fin n → ℤ) →+ ℤ) : AddSubmonoid (Fin n → ℤ) where
  carrier := {a | ∀ i, 0 ≤ nr i a}
  zero_mem' := fun i => by simp
  add_mem' := fun ha hb i => by rw [map_add]; exact add_nonneg (ha i) (hb i)

theorem _root_.Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one {n k : ℕ} {nr : Fin k → (Fin n → ℤ) →+ ℤ} {q : Fin n → ℤ} (hq : ∀ i, nr i q = 1) :
    q ∈ Desingularization.SemistableModelConstruction.ToricModels.monomialCone nr := fun i => by rw [hq i]; exact zero_le_one

abbrev _root_.Desingularization.SemistableModelConstruction.ToricModels.ToricModel (O' : Type u) [CommRing O'] {n : ℕ} (Q : AddSubmonoid (Fin n → ℤ)) (q₀ : Q) (s : ℕ) (ϖ : O') : Type u :=
  MvPolynomial (Fin s) (AddMonoidAlgebra O' Q ⧸
    Ideal.span {AddMonoidAlgebra.single q₀ (1 : O') - algebraMap O' (AddMonoidAlgebra O' Q) ϖ})

def _root_.Desingularization.SemistableModelConstruction.ToricModels.IsLocallyToric (O' : Type u) [CommRing O'] {V : Scheme.{u}} (g : V ⟶ Spec (CommRingCat.of O')) : Prop :=
  ∀ v : V, ∃ (U : V.Opens) (n k s : ℕ) (nr : Fin k → (Fin n → ℤ) →+ ℤ) (q₀ : Fin n → ℤ) (hq : ∀ i, nr i q₀ = 1) (ϖ : O')
    (h : (U : Scheme.{u}) ⟶ Spec (CommRingCat.of (Desingularization.SemistableModelConstruction.ToricModels.ToricModel O' (Desingularization.SemistableModelConstruction.ToricModels.monomialCone nr) ⟨q₀, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one hq⟩ s ϖ))),
    v ∈ U ∧ (∀ a, (∀ i, nr i a = 0) → a = 0) ∧ Irreducible ϖ ∧ Etale h ∧
    h ≫ Spec.map (CommRingCat.ofHom (algebraMap O' (Desingularization.SemistableModelConstruction.ToricModels.ToricModel O' (Desingularization.SemistableModelConstruction.ToricModels.monomialCone nr) ⟨q₀, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one hq⟩ s ϖ))) =
      U.ι ≫ g

def _root_.Desingularization.SemistableModelConstruction.ToricModels.NoetherianQuasiExcellentOfResidueCharZero : Prop :=
  ∀ (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O], CharZero (IsLocalRing.ResidueField O) →
    ∀ (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of O)), Desingularization.SemistableModelConstruction.ToricModels.IsFlatModelWithSmoothGenericFiber f →
      IsNoetherian X ∧ Desingularization.IsQuasiExcellent X

def _root_.Desingularization.SemistableModelConstruction.ToricModels.LogResolutionHypothesesOfSpecialFiber : Prop :=
  ∀ (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O], CharZero (IsLocalRing.ResidueField O) →
    ∀ (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of O)), Desingularization.SemistableModelConstruction.ToricModels.IsFlatModelWithSmoothGenericFiber f →
      ∀ B : TopologicalSpace.Closeds X, (B : Set X) = Desingularization.SemistableModelConstruction.ToricModels.specialFiber f →
        IsReduced X ∧ Desingularization.singularLocus X ⊆ B ∧ interior (B : Set X) = ∅ ∧
          ∀ x ∈ (B : Set X), Desingularization.HasFFiniteResidueFieldAt X x

def _root_.Desingularization.SemistableModelConstruction.ToricModels.ExistsStrictLogResolutionOfSpecialFiber : Prop :=
  ∀ (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O], CharZero (IsLocalRing.ResidueField O) →
    ∀ (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of O)), Desingularization.SemistableModelConstruction.ToricModels.IsFlatModelWithSmoothGenericFiber f →
      ∀ B : TopologicalSpace.Closeds X, (B : Set X) = Desingularization.SemistableModelConstruction.ToricModels.specialFiber f →
        ∃ (J : X.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ X), Desingularization.IsStrictLogResolution B J π

theorem _root_.Desingularization.SemistableModelConstruction.ToricModels.logResolution_of_strictLogResolutionTheorem (h1 : Desingularization.SemistableModelConstruction.ToricModels.NoetherianQuasiExcellentOfResidueCharZero.{u}) (h2 : Desingularization.StrictLogResolutionTheorem.{u}) (h3 : Desingularization.SemistableModelConstruction.ToricModels.LogResolutionHypothesesOfSpecialFiber.{u}) :
    Desingularization.SemistableModelConstruction.ToricModels.ExistsStrictLogResolutionOfSpecialFiber.{u} := by
  intro O _ _ _ h0 X f hf B hB
  obtain ⟨hN, hQ⟩ := h1 O h0 X f hf
  obtain ⟨hr, hs, hi, hF⟩ := h3 O h0 X f hf B hB
  exact @h2 X hN hQ hr B hs hi hF

def _root_.Desingularization.SemistableModelConstruction.ToricModels.IsToricKummerModel {O : Type u} [CommRing O] {X W : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of O)) (π : W ⟶ X) (m : ℕ)
    (O' : Type u) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra O O'] (ϖ : O) (ϖ' : O')
    (V' : Scheme.{u}) (ν : V' ⟶ Limits.pullback (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap O O')))) : Prop :=
  0 < m ∧ Irreducible ϖ ∧ Irreducible ϖ' ∧ algebraMap O O' ϖ = ϖ' ^ m ∧ Module.Finite O O' ∧ IsFinite ν ∧
    Flat (ν ≫ Limits.pullback.snd (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap O O')))) ∧
    (∀ v : V', IsDomain (V'.presheaf.stalk v) ∧ IsIntegrallyClosed (V'.presheaf.stalk v)) ∧
    (∃ U : (Limits.pullback (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap O O')))).Opens,
      (∀ x, x ∈ U ↔ Limits.pullback.snd (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap O O'))) x ≠
        IsLocalRing.closedPoint O') ∧ IsIso (ν ∣_ U)) ∧
    Desingularization.SemistableModelConstruction.ToricModels.IsLocallyToric O' (ν ≫ Limits.pullback.snd (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap O O')))) ∧
    IsReduced (Limits.pullback (ν ≫ Limits.pullback.snd (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap O O'))))
      (Spec.map (CommRingCat.ofHom (IsLocalRing.residue O'))))

def _root_.Desingularization.SemistableModelConstruction.ToricModels.ExistsKummerNormalizedBaseChange : Prop :=
  ∀ (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O], CharZero (IsLocalRing.ResidueField O) →
    ∀ (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of O)), Desingularization.SemistableModelConstruction.ToricModels.IsFlatModelWithSmoothGenericFiber f →
      ∀ B : TopologicalSpace.Closeds X, (B : Set X) = Desingularization.SemistableModelConstruction.ToricModels.specialFiber f →
      ∀ (J : X.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ X), Desingularization.IsStrictLogResolution B J π →
        ∃ (m : ℕ) (O' : Type u) (_ : CommRing O') (_ : IsDomain O') (_ : IsDiscreteValuationRing O') (_ : Algebra O O')
          (ϖ : O) (ϖ' : O') (V' : Scheme.{u})
          (ν : V' ⟶ Limits.pullback (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap O O')))),
          Desingularization.SemistableModelConstruction.ToricModels.IsToricKummerModel f π m O' ϖ ϖ' V' ν

noncomputable abbrev _root_.Desingularization.SemistableModelConstruction.ToricModels.baseChangeMap {O : Type u} [CommRing O] {X W : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of O)) (π : W ⟶ X)
    (O' : Type u) [CommRing O'] [Algebra O O'] :
    Limits.pullback (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap O O'))) ⟶
      Limits.pullback f (Spec.map (CommRingCat.ofHom (algebraMap O O'))) :=
  Limits.pullback.map (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap O O'))) f
    (Spec.map (CommRingCat.ofHom (algebraMap O O'))) π (𝟙 _) (𝟙 _) (by simp) (by simp)

def _root_.Desingularization.SemistableModelConstruction.ToricModels.KummerNormalizationIsBlowup : Prop :=
  ∀ (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O], CharZero (IsLocalRing.ResidueField O) →
    ∀ (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of O)), Desingularization.SemistableModelConstruction.ToricModels.IsFlatModelWithSmoothGenericFiber f →
      ∀ B : TopologicalSpace.Closeds X, (B : Set X) = Desingularization.SemistableModelConstruction.ToricModels.specialFiber f →
      ∀ (J : X.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ X), Desingularization.IsStrictLogResolution B J π →
      ∀ (m : ℕ) (O' : Type u) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra O O']
        (ϖ : O) (ϖ' : O') (V' : Scheme.{u})
        (ν : V' ⟶ Limits.pullback (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap O O')))),
        Desingularization.SemistableModelConstruction.ToricModels.IsToricKummerModel f π m O' ϖ ϖ' V' ν →
        ∃ 𝔞 : (Limits.pullback f (Spec.map (CommRingCat.ofHom (algebraMap O O')))).IdealSheafData,
          (∀ x ∈ 𝔞.support, Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O O'))) x =
            IsLocalRing.closedPoint O') ∧
          Desingularization.IsBlowup (ν ≫ Desingularization.SemistableModelConstruction.ToricModels.baseChangeMap f π O') 𝔞

def _root_.Desingularization.SemistableModelConstruction.ToricModels.ExistsLocallyToricModelSchemeForm : Prop :=
  ∀ (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O], CharZero (IsLocalRing.ResidueField O) →
    ∀ (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of O)), Desingularization.SemistableModelConstruction.ToricModels.IsFlatModelWithSmoothGenericFiber f →
      ∃ (B : TopologicalSpace.Closeds X) (J : X.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ X),
        (B : Set X) = Desingularization.SemistableModelConstruction.ToricModels.specialFiber f ∧ Desingularization.IsStrictLogResolution B J π ∧
        ∃ (m : ℕ) (O' : Type u) (_ : CommRing O') (_ : IsDomain O') (_ : IsDiscreteValuationRing O') (_ : Algebra O O')
          (ϖ : O) (ϖ' : O') (V' : Scheme.{u})
          (ν : V' ⟶ Limits.pullback (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap O O')))),
          Desingularization.SemistableModelConstruction.ToricModels.IsToricKummerModel f π m O' ϖ ϖ' V' ν

theorem _root_.Desingularization.SemistableModelConstruction.ToricModels.schemeForm_of_logResolution_of_kummerNormal (h0 : Desingularization.SemistableModelConstruction.ToricModels.ExistsStrictLogResolutionOfSpecialFiber.{u}) (hK : Desingularization.SemistableModelConstruction.ToricModels.ExistsKummerNormalizedBaseChange.{u}) : Desingularization.SemistableModelConstruction.ToricModels.ExistsLocallyToricModelSchemeForm.{u} := by
  intro O _ _ _ h00 X f hf
  obtain ⟨B, hB'⟩ : ∃ B : TopologicalSpace.Closeds X, (B : Set X) = Desingularization.SemistableModelConstruction.ToricModels.specialFiber f :=
    ⟨⟨Desingularization.SemistableModelConstruction.ToricModels.specialFiber f, ((PrimeSpectrum.isClosed_singleton_iff_isMaximal (IsLocalRing.closedPoint O)).2
      (IsLocalRing.maximalIdeal.isMaximal O)).preimage f.base.hom.continuous⟩, rfl⟩
  obtain ⟨J, W, π, hπ⟩ := h0 O h00 X f hf B hB'
  exact ⟨B, J, W, π, hB', hπ, hK O h00 X f hf B hB' J W π hπ⟩

def _root_.Desingularization.SemistableModelConstruction.ToricModels.ExistsLocallyToricModelBlowupForm : Prop :=
  ∀ (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O], CharZero (IsLocalRing.ResidueField O) →
    ∀ (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of O)), Desingularization.SemistableModelConstruction.ToricModels.IsFlatModelWithSmoothGenericFiber f →
      ∃ (m : ℕ) (O' : Type u) (_ : CommRing O') (_ : IsDomain O') (_ : IsDiscreteValuationRing O') (_ : Algebra O O')
        (ϖ : O) (ϖ' : O') (V : Scheme.{u}) (π' : V ⟶ Limits.pullback f (Spec.map (CommRingCat.ofHom (algebraMap O O'))))
        (𝔞 : (Limits.pullback f (Spec.map (CommRingCat.ofHom (algebraMap O O')))).IdealSheafData),
        0 < m ∧ Irreducible ϖ ∧ Irreducible ϖ' ∧ algebraMap O O' ϖ = ϖ' ^ m ∧ Module.Finite O O' ∧
        (∀ x ∈ 𝔞.support, Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O O'))) x =
          IsLocalRing.closedPoint O') ∧
        Desingularization.IsBlowup π' 𝔞 ∧
        (∀ v : V, IsDomain (V.presheaf.stalk v) ∧ IsIntegrallyClosed (V.presheaf.stalk v)) ∧
        ∃ g : V ⟶ Spec (CommRingCat.of O'), π' ≫ Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O O'))) = g ∧
          Desingularization.SemistableModelConstruction.ToricModels.IsLocallyToric O' g ∧ IsReduced (Limits.pullback g (Spec.map (CommRingCat.ofHom (IsLocalRing.residue O'))))

theorem _root_.Desingularization.SemistableModelConstruction.ToricModels.baseChangeMap_comp_snd {O : Type u} [CommRing O] {X W : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of O)) (π : W ⟶ X)
    (O' : Type u) [CommRing O'] [Algebra O O'] :
    Desingularization.SemistableModelConstruction.ToricModels.baseChangeMap f π O' ≫ Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O O'))) =
      Limits.pullback.snd (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap O O'))) := by
  simp only [Desingularization.SemistableModelConstruction.ToricModels.baseChangeMap, Limits.pullback.map, Category.comp_id]
  exact Limits.pullback.lift_snd _ _ _

theorem _root_.Desingularization.SemistableModelConstruction.ToricModels.blowupForm_of_logResolution_of_kummerNormal (h0 : Desingularization.SemistableModelConstruction.ToricModels.ExistsStrictLogResolutionOfSpecialFiber.{u}) (hK : Desingularization.SemistableModelConstruction.ToricModels.ExistsKummerNormalizedBaseChange.{u}) (hB : Desingularization.SemistableModelConstruction.ToricModels.KummerNormalizationIsBlowup.{u}) : Desingularization.SemistableModelConstruction.ToricModels.ExistsLocallyToricModelBlowupForm.{u} := by
  intro O _ _ _ h00 X f hf
  obtain ⟨B, hB'⟩ : ∃ B : TopologicalSpace.Closeds X, (B : Set X) = Desingularization.SemistableModelConstruction.ToricModels.specialFiber f :=
    ⟨⟨Desingularization.SemistableModelConstruction.ToricModels.specialFiber f, ((PrimeSpectrum.isClosed_singleton_iff_isMaximal (IsLocalRing.closedPoint O)).2
      (IsLocalRing.maximalIdeal.isMaximal O)).preimage f.base.hom.continuous⟩, rfl⟩
  obtain ⟨J, W, π, hπ⟩ := h0 O h00 X f hf B hB'
  obtain ⟨m, O', _, _, _, _, ϖ, ϖ', V', ν, hK'⟩ := hK O h00 X f hf B hB' J W π hπ
  obtain ⟨𝔞, h𝔞, hbl⟩ := hB O h00 X f hf B hB' J W π hπ m O' ϖ ϖ' V' ν hK'
  obtain ⟨hm, hϖ, hϖ', he, hfin, -, -, hnor, -, htor, hred⟩ := hK'
  have e : (ν ≫ Desingularization.SemistableModelConstruction.ToricModels.baseChangeMap f π O') ≫ Limits.pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap O O'))) =
      ν ≫ Limits.pullback.snd (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap O O'))) := by
    rw [Category.assoc, Desingularization.SemistableModelConstruction.ToricModels.baseChangeMap_comp_snd]
  refine ⟨m, O', inferInstance, inferInstance, inferInstance, inferInstance, ϖ, ϖ', V', ν ≫ Desingularization.SemistableModelConstruction.ToricModels.baseChangeMap f π O', 𝔞,
    hm, hϖ, hϖ', he, hfin, h𝔞, hbl, hnor, _, e, htor, hred⟩

end Desingularization.LogResolution.ModelsOverDVR.ResidueCharZero
