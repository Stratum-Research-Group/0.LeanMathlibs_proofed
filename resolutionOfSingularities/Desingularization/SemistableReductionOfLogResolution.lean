import Desingularization.Statements
import Desingularization.KnudsenMumfordWatermanTheorem

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace Desingularization.ResidueCharZero

noncomputable def specialFibre {O : Type u} [CommRing O] [IsLocalRing O] {W : Scheme.{u}} (h : W ⟶ Spec (CommRingCat.of O)) :
    TopologicalSpace.Closeds W :=
  ⟨h.base ⁻¹' {IsLocalRing.closedPoint O},
    (IsLocalRing.isClosed_singleton_closedPoint O).preimage h.base.hom.continuous⟩

def HasSmoothGenericFibre {O : Type u} [CommRing O] [IsDomain O] {W : Scheme.{u}} (h : W ⟶ Spec (CommRingCat.of O)) :
    Prop :=
  Smooth (pullback.snd h (Spec.map (CommRingCat.ofHom (algebraMap O (FractionRing O)))))

def IsSncModel {O : Type u} [CommRing O] [IsDomain O] [IsLocalRing O] {W : Scheme.{u}}
    (h : W ⟶ Spec (CommRingCat.of O)) : Prop :=
  IsSeparated h ∧ LocallyOfFiniteType h ∧ QuasiCompact h ∧ Flat h ∧ IsRegular W ∧ HasSmoothGenericFibre h ∧
    IsStrictNormalCrossings (Scheme.IdealSheafData.vanishingIdeal (specialFibre h))

def QuasiExcellentOfFiniteType : Prop :=
  ∀ (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O],
    CharZero (IsLocalRing.ResidueField O) →
    ∀ (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of O)) [LocallyOfFiniteType f], IsQuasiExcellent X

def LogResolutionHypotheses : Prop :=
  ∀ (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O],
    CharZero (IsLocalRing.ResidueField O) →
    ∀ (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of O))
      [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] [Flat f],
      HasSmoothGenericFibre f →
      IsNoetherian X ∧ IsReduced X ∧ singularLocus X ⊆ (specialFibre f : Set X) ∧
        interior (specialFibre f : Set X) = ∅ ∧ ∀ x ∈ (specialFibre f : Set X), HasFFiniteResidueFieldAt X x

def LogResolutionIsSncModel : Prop :=
  ∀ (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O],
    CharZero (IsLocalRing.ResidueField O) →
    ∀ (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of O))
      [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] [Flat f],
      HasSmoothGenericFibre f →
      ∀ (J : X.IdealSheafData) (W : Scheme.{u}) (g : W ⟶ X),
        IsStrictLogResolution (specialFibre f) J g → IsSncModel (g ≫ f)

def ToroidalReduction : Prop :=
  ∀ (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O],
    CharZero (IsLocalRing.ResidueField O) →
    ∀ (W : Scheme.{u}) (h : W ⟶ Spec (CommRingCat.of O)), IsSncModel h →
    ∃ c : ℕ, 1 ≤ c ∧
      ∀ (O' : Type u) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra O O'] (ϖ : O) (ϖ' : O'),
        Irreducible ϖ → Irreducible ϖ' → ϖ' ^ c = algebraMap O O' ϖ →
        ∃ (b : (pullback h (Spec.map (CommRingCat.ofHom (algebraMap O O')))).IdealSheafData) (V : Scheme.{u})
          (ρ : V ⟶ pullback h (Spec.map (CommRingCat.ofHom (algebraMap O O')))),
          IsBlowup ρ b ∧
          (∀ y, y ∈ b.support →
            pullback.snd h (Spec.map (CommRingCat.ofHom (algebraMap O O'))) y = IsLocalRing.closedPoint O') ∧
          IsRegularSemistable (ρ ≫ pullback.snd h (Spec.map (CommRingCat.ofHom (algebraMap O O')))) ∧
          IsLocallyStandardSemistable O' (ρ ≫ pullback.snd h (Spec.map (CommRingCat.ofHom (algebraMap O O'))))

def RamifiedExtension : Prop :=
  ∀ (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O], CharZero (IsLocalRing.ResidueField O) →
    ∀ (ϖ : O) (c : ℕ), Irreducible ϖ → 1 ≤ c →
    ∃ (E : Type u) (_ : Field E) (_ : Algebra O E) (_ : Algebra (FractionRing O) E)
      (_ : IsScalarTower O (FractionRing O) E) (_ : FiniteDimensional (FractionRing O) E)
      (M : Ideal (integralClosure O E)) (_ : M.IsMaximal)
      (_ : IsDiscreteValuationRing (Localization.AtPrime M)),
      Flat (Spec.map (CommRingCat.ofHom (algebraMap O (Localization.AtPrime M)))) ∧
      (∀ y : Spec (CommRingCat.of (Localization.AtPrime M)),
        Spec.map (CommRingCat.ofHom (algebraMap O (Localization.AtPrime M))) y = IsLocalRing.closedPoint O →
          y = IsLocalRing.closedPoint (Localization.AtPrime M)) ∧
      ∃ ϖ' : Localization.AtPrime M, Irreducible ϖ' ∧ ϖ' ^ c = algebraMap O (Localization.AtPrime M) ϖ

def BlowupFlatBaseChange : Prop :=
  ∀ (S S' X W : Scheme.{u}) (f : X ⟶ S) (q : S' ⟶ S) [Flat q] (g : W ⟶ X) (J : X.IdealSheafData),
    IsBlowup g J →
    IsBlowup (pullback.map (g ≫ f) q f q g (𝟙 S') (𝟙 S) (by simp) (by simp)) (J.comap (pullback.fst f q))

def CompositeOfBlowups : Prop :=
  ∀ (X X₁ X₂ : Scheme.{u}) [IsNoetherian X] (π₁ : X₁ ⟶ X) (π₂ : X₂ ⟶ X₁) (J₁ : X.IdealSheafData)
    (J₂ : X₁.IdealSheafData), IsBlowup π₁ J₁ → IsBlowup π₂ J₂ →
    ∃ K : X.IdealSheafData, IsBlowup (π₂ ≫ π₁) K ∧
      (K.support : Set X) ⊆ (J₁.support : Set X) ∪ π₁.base '' (J₂.support : Set X₁)

def BlowupIsProper : Prop :=
  ∀ (X W : Scheme.{u}) [IsNoetherian X] (π : W ⟶ X) (J : X.IdealSheafData), IsBlowup π J → IsProper π

def BlowupIsoAwayFromCentre : Prop :=
  ∀ (X X' : Scheme.{u}) (π : X' ⟶ X) (I : X.IdealSheafData), IsBlowup π I →
    ∀ U : X.Opens, (∀ x ∈ (I.support : Set X), x ∉ U) → IsIso (π ∣_ U)

def NoetherianOfFiniteType : Prop :=
  ∀ (R : Type u) [CommRing R] [IsNoetherianRing R] (Y : Scheme.{u}) (p : Y ⟶ Spec (CommRingCat.of R))
    [LocallyOfFiniteType p] [QuasiCompact p], IsNoetherian Y

theorem residueField_charZero_of_algebra (O O' : Type u) [CommRing O] [IsLocalRing O] [CommRing O'] [IsLocalRing O']
    [Algebra O O'] (h0 : CharZero (IsLocalRing.ResidueField O)) : CharZero (IsLocalRing.ResidueField O') := by
  refine charZero_of_inj_zero fun n hn => ?_
  by_contra hne
  have hu : IsUnit (n : O) := by
    by_contra hnu
    have hm : (n : O) ∈ IsLocalRing.maximalIdeal O := (IsLocalRing.mem_maximalIdeal _).2 hnu
    rw [← IsLocalRing.residue_eq_zero_iff, map_natCast] at hm
    exact hne (by exact_mod_cast hm)
  have hu' : IsUnit (n : O') := by simpa using hu.map (algebraMap O O')
  have hne' : (n : IsLocalRing.ResidueField O') ≠ 0 := by
    rw [← map_natCast (IsLocalRing.residue O')]
    exact (hu'.map _).ne_zero
  exact hne' hn

def ToroidalRegularSemistable : Prop :=
  ∀ (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O],
    CharZero (IsLocalRing.ResidueField O) →
    ∀ (W : Scheme.{u}) (h : W ⟶ Spec (CommRingCat.of O)), IsSncModel h →
    ∃ c : ℕ, 1 ≤ c ∧
      ∀ (O' : Type u) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra O O'] (ϖ : O) (ϖ' : O'),
        Irreducible ϖ → Irreducible ϖ' → ϖ' ^ c = algebraMap O O' ϖ →
        ∃ (b : (pullback h (Spec.map (CommRingCat.ofHom (algebraMap O O')))).IdealSheafData) (V : Scheme.{u})
          (ρ : V ⟶ pullback h (Spec.map (CommRingCat.ofHom (algebraMap O O')))),
          IsBlowup ρ b ∧
          (∀ y, y ∈ b.support →
            pullback.snd h (Spec.map (CommRingCat.ofHom (algebraMap O O'))) y = IsLocalRing.closedPoint O') ∧
          IsRegularSemistable (ρ ≫ pullback.snd h (Spec.map (CommRingCat.ofHom (algebraMap O O')))) ∧
          LocallyOfFiniteType (ρ ≫ pullback.snd h (Spec.map (CommRingCat.ofHom (algebraMap O O')))) ∧
          HasSmoothGenericFibre (ρ ≫ pullback.snd h (Spec.map (CommRingCat.ofHom (algebraMap O O'))))

def StandardChartsOfRegularSemistable : Prop :=
  ∀ (A : Type u) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A],
    CharZero (IsLocalRing.ResidueField A) →
    ∀ (V : Scheme.{u}) (h : V ⟶ Spec (CommRingCat.of A)), LocallyOfFiniteType h → HasSmoothGenericFibre h →
      IsRegularSemistable h → IsLocallyStandardSemistable A h

theorem toroidalReduction_of (hR : ToroidalRegularSemistable.{u}) (hS : StandardChartsOfRegularSemistable.{u}) :
    ToroidalReduction.{u} := by
  intro O _ _ _ h0 W h hW
  obtain ⟨c, hc, H⟩ := hR O h0 W h hW
  refine ⟨c, hc, fun O' _ _ _ _ ϖ ϖ' hϖ hϖ' hpow => ?_⟩
  obtain ⟨b, V, ρ, hρ, hb, hreg, hft, hsm⟩ := H O' ϖ ϖ' hϖ hϖ' hpow
  have h0' : CharZero (IsLocalRing.ResidueField O') := residueField_charZero_of_algebra O O' h0
  exact ⟨b, V, ρ, hρ, hb, hreg, hS O' h0' V _ hft hsm hreg⟩

def FiniteBirationalIsBlowup : Prop :=
  ∀ (Z Z' : Scheme.{u}) [IsNoetherian Z] (ν : Z' ⟶ Z) [IsFinite ν] (t : Γ(Z, ⊤)),
    (∀ z : Z, Z.presheaf.germ ⊤ z trivial t ∈ nonZeroDivisors (Z.presheaf.stalk z)) →
    (∀ z' : Z', Z'.presheaf.germ ⊤ z' trivial (ν.appTop t) ∈ nonZeroDivisors (Z'.presheaf.stalk z')) →
    IsIso (ν ∣_ Z.basicOpen t) →
    ∃ 𝔠 : Z.IdealSheafData, IsBlowup ν 𝔠 ∧ ∀ z, z ∈ 𝔠.support → z ∉ Z.basicOpen t

def RegularSemistableDescent : Prop :=
  ∀ (R R' : Type u) [CommRing R] [CommRing R'] [IsLocalRing R] [IsLocalRing R'] [IsNoetherianRing R]
    [IsNoetherianRing R'] [Algebra R R'] [IsLocalHom (algebraMap R R')] [Module.Flat R R'],
    (IsLocalRing.maximalIdeal R).map (algebraMap R R') = IsLocalRing.maximalIdeal R' →
    Algebra.IsSeparable (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField R') →
    IsRegularLocalRing R' →
    ∀ (ϖ : R) (m : ℕ) (w : Fin m → R') (I : Finset (Fin m)) (e' : R'ˣ),
      I.Nonempty → IsRegularSystemOfParameters R' m w → algebraMap R R' ϖ = e' * ∏ i ∈ I, w i →
      (∀ i ∈ I, ∀ j ∈ I, (Ideal.span {w i}).comap (algebraMap R R') =
        (Ideal.span {w j}).comap (algebraMap R R') → i = j) →
      IsRegularLocalRing R ∧ ∃ (n : ℕ) (z : Fin n → R) (J : Finset (Fin n)) (e : Rˣ),
        J.Nonempty ∧ IsRegularSystemOfParameters R n z ∧ ϖ = e * ∏ i ∈ J, z i

theorem snd_base_eq_of_fst {S S' X : Scheme.{u}} (f : X ⟶ S) (q : S' ⟶ S) (x : ↥(pullback f q)) :
    q (pullback.snd f q x) = f (pullback.fst f q x) := by
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.condition]

theorem semistableReductionResidueCharZero_of
    (hLR : StrictLogResolutionTheorem.{u}) (hDilatedUnimodularRefinement : ConeComplex.KnudsenMumfordWaterman)
    (hQE : QuasiExcellentOfFiniteType.{u}) (hHyp : LogResolutionHypotheses.{u})
    (hSnc : LogResolutionIsSncModel.{u}) (hTor : ConeComplex.KnudsenMumfordWaterman → ToroidalRegularSemistable.{u})
    (hStd : StandardChartsOfRegularSemistable.{u})
    (hExt : RamifiedExtension.{u}) (hBC : BlowupFlatBaseChange.{u}) (hComp : CompositeOfBlowups.{u})
    (hProp : BlowupIsProper.{u}) (hIso : BlowupIsoAwayFromCentre.{u}) (hNoeth : NoetherianOfFiniteType.{u}) :
    SemistableReductionResidueCharZero.{u} := by
  intro O _ _ _ h0 X f _ _ _ _ hsm
  obtain ⟨hXn, hXr, hsing, hint, hff⟩ := hHyp O h0 X f hsm
  obtain ⟨J, W, g, hres⟩ := @hLR X hXn (hQE O h0 X f) hXr (specialFibre f) hsing hint hff
  obtain ⟨c, hc, hT⟩ := toroidalReduction_of (hTor hDilatedUnimodularRefinement) hStd O h0 W (g ≫ f) (hSnc O h0 X f hsm J W g hres)
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨E, _, _, _, _, _, M, _, _, hflat, hclosed, ϖ', hϖ', hpow⟩ := hExt O h0 ϖ c hϖ hc
  obtain ⟨b, V, ρ, hρ, hbsupp, hreg, hstd⟩ := hT (Localization.AtPrime M) ϖ ϖ' hϖ hϖ' hpow
  set q := Spec.map (CommRingCat.ofHom (algebraMap O (Localization.AtPrime M))) with hq
  have : Flat q := hflat
  have hβ := hBC _ _ X W f q g J hres.2.1
  set β := pullback.map (g ≫ f) q f q g (𝟙 _) (𝟙 _) (by simp) (by simp) with hβdef
  have hN'' : IsNoetherian (pullback f q) := hNoeth (Localization.AtPrime M) (pullback f q) (pullback.snd f q)
  obtain ⟨K, hK, hKsupp⟩ := hComp (pullback f q) (pullback (g ≫ f) q) V β ρ (J.comap (pullback.fst f q)) b hβ hρ
  have hβsnd : β ≫ pullback.snd f q = pullback.snd (g ≫ f) q := by
    simp only [hβdef, pullback.map, pullback.lift_snd, Category.comp_id]
  have hsnd : (ρ ≫ β) ≫ pullback.snd f q = ρ ≫ pullback.snd (g ≫ f) q := by
    rw [Category.assoc, hβsnd]
  let U : (pullback f q).Opens :=
    ⟨(pullback.snd f q).base ⁻¹' {IsLocalRing.closedPoint (Localization.AtPrime M)}ᶜ,
      (IsLocalRing.isClosed_singleton_closedPoint _).isOpen_compl.preimage
        (pullback.snd f q).base.hom.continuous⟩
  have hSupportDisjointOpen : ∀ x : ↥(pullback f q), x ∈ K.support → x ∉ U := by
    intro x hx hxU
    apply hxU
    show pullback.snd f q x = IsLocalRing.closedPoint (Localization.AtPrime M)
    rcases hKsupp hx with h1 | ⟨y, hy, rfl⟩
    · rw [Scheme.IdealSheafData.support_comap] at h1
      have h2 : f (pullback.fst f q x) = IsLocalRing.closedPoint O := hres.1 h1
      exact hclosed _ ((snd_base_eq_of_fst f q x).trans h2)
    · rw [← Scheme.Hom.comp_apply]
      rw [hβsnd]
      exact hbsupp y hy
  refine ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, M, inferInstance,
    inferInstance, K, V, ρ ≫ β, U, fun x => Iff.rfl, hK, hSupportDisjointOpen, @hProp _ _ hN'' _ K hK, hIso _ _ _ K hK U hSupportDisjointOpen, ?_, ?_⟩
  · rw [hsnd]; exact hreg
  · rw [hsnd]; exact hstd

end Desingularization.ResidueCharZero
