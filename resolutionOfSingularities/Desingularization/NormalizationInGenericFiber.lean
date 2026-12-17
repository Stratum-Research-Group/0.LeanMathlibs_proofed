import Desingularization.SemistableReductionOfLogResolution

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace Desingularization.ResidueCharZero

def IsNormalScheme (V : Scheme.{u}) : Prop :=
  ∀ v : V, IsDomain (V.presheaf.stalk v) ∧ IsIntegrallyClosed (V.presheaf.stalk v)

noncomputable def genericFibre {A : Type u} [CommRing A] [IsLocalRing A] {Y : Scheme.{u}} (h : Y ⟶ Spec (CommRingCat.of A)) :
    Y.Opens :=
  ⟨h.base ⁻¹' {IsLocalRing.closedPoint A}ᶜ,
    (IsLocalRing.isClosed_singleton_closedPoint A).isOpen_compl.preimage h.base.hom.continuous⟩

def IsNormalisationInGenericFibre {A : Type u} [CommRing A] [IsLocalRing A] {Y V : Scheme.{u}}
    (h : Y ⟶ Spec (CommRingCat.of A)) (ν : V ⟶ Y) : Prop :=
  IsFinite ν ∧ IsNormalScheme V ∧ Flat (ν ≫ h) ∧ IsIso (ν ∣_ genericFibre h)

def NormalisationIsBlowup : Prop :=
  ∀ (A : Type u) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    (Y : Scheme.{u}) (h : Y ⟶ Spec (CommRingCat.of A)) [LocallyOfFiniteType h] [QuasiCompact h] [Flat h]
    (V : Scheme.{u}) (ν : V ⟶ Y), IsNormalisationInGenericFibre h ν →
      ∃ 𝔠 : Y.IdealSheafData, IsBlowup ν 𝔠 ∧ ∀ y, y ∈ 𝔠.support → h y = IsLocalRing.closedPoint A

def MonomialResolution : Prop :=
  ∀ (O : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O],
    CharZero (IsLocalRing.ResidueField O) →
    ∀ (W : Scheme.{u}) (h : W ⟶ Spec (CommRingCat.of O)), IsSncModel h →
    ∃ c : ℕ, 1 ≤ c ∧
      ∀ (O' : Type u) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] [Algebra O O'] (ϖ : O) (ϖ' : O'),
        Irreducible ϖ → Irreducible ϖ' → ϖ' ^ c = algebraMap O O' ϖ →
        ∃ (V' : Scheme.{u}) (ν : V' ⟶ pullback h (Spec.map (CommRingCat.ofHom (algebraMap O O')))),
          IsNormalisationInGenericFibre (pullback.snd h (Spec.map (CommRingCat.ofHom (algebraMap O O')))) ν ∧
          ∃ (𝔟 : V'.IdealSheafData) (V'' : Scheme.{u}) (β : V'' ⟶ V'),
            IsBlowup β 𝔟 ∧
            (∀ v, v ∈ 𝔟.support →
              (ν ≫ pullback.snd h (Spec.map (CommRingCat.ofHom (algebraMap O O')))) v =
                IsLocalRing.closedPoint O') ∧
            IsRegularSemistable (β ≫ ν ≫ pullback.snd h (Spec.map (CommRingCat.ofHom (algebraMap O O'))))

def SmoothGenericFibreBaseChange : Prop :=
  ∀ (O O' : Type u) [CommRing O] [IsDomain O] [CommRing O'] [IsDomain O'] [Algebra O O'],
    Function.Injective (algebraMap O O') →
    ∀ (W : Scheme.{u}) (h : W ⟶ Spec (CommRingCat.of O)), HasSmoothGenericFibre h →
      HasSmoothGenericFibre (pullback.snd h (Spec.map (CommRingCat.ofHom (algebraMap O O'))))

def SmoothGenericFibreOfIso : Prop :=
  ∀ (A : Type u) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] (Y V : Scheme.{u}) (h : Y ⟶ Spec (CommRingCat.of A))
    (ρ : V ⟶ Y), IsIso (ρ ∣_ genericFibre h) → HasSmoothGenericFibre h → HasSmoothGenericFibre (ρ ≫ h)

def RegularSemistableDescentEtale : Prop :=
  ∀ (R S : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [CommRing S] [Algebra R S] [Algebra.Etale R S]
    (P : Ideal S) [P.IsPrime], P.comap (algebraMap R S) = IsLocalRing.maximalIdeal R →
    IsRegularLocalRing (Localization.AtPrime P) →
    ∀ (ϖ : R) (m : ℕ) (w : Fin m → Localization.AtPrime P) (I : Finset (Fin m)) (e' : (Localization.AtPrime P)ˣ),
      I.Nonempty → IsRegularSystemOfParameters (Localization.AtPrime P) m w →
      algebraMap R (Localization.AtPrime P) ϖ = e' * ∏ i ∈ I, w i →
      (∀ i ∈ I, ∀ j ∈ I, (Ideal.span {w i}).comap (algebraMap R (Localization.AtPrime P)) =
        (Ideal.span {w j}).comap (algebraMap R (Localization.AtPrime P)) → i = j) →
      IsRegularLocalRing R ∧ ∃ (n : ℕ) (z : Fin n → R) (J : Finset (Fin n)) (e : Rˣ),
        J.Nonempty ∧ IsRegularSystemOfParameters R n z ∧ ϖ = e * ∏ i ∈ J, z i

theorem injective_algebraMap_of_irreducible (O O' : Type u) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [CommRing O'] [IsDomain O'] [Algebra O O'] (ϖ : O) (hϖ : Irreducible ϖ) (h : algebraMap O O' ϖ ≠ 0) :
    Function.Injective (algebraMap O O') := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  by_contra hx0
  obtain ⟨n, v, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx0 hϖ
  rw [map_mul, map_pow] at hx
  exact (mul_ne_zero ((v.isUnit.map (algebraMap O O')).ne_zero) (pow_ne_zero n h)) hx

theorem toroidalRegularSemistable_of (hDilatedUnimodularRefinement : ConeComplex.KnudsenMumfordWaterman)
    (hMon : ConeComplex.KnudsenMumfordWaterman → MonomialResolution.{u})
    (hNB : NormalisationIsBlowup.{u}) (hComp : CompositeOfBlowups.{u})
    (hNoeth : NoetherianOfFiniteType.{u}) (hProp : BlowupIsProper.{u}) (hIso : BlowupIsoAwayFromCentre.{u})
    (hBC : SmoothGenericFibreBaseChange.{u}) (hSI : SmoothGenericFibreOfIso.{u}) :
    ToroidalRegularSemistable.{u} := by
  intro O _ _ _ h0 W h hW
  obtain ⟨c, hc, H⟩ := hMon hDilatedUnimodularRefinement O h0 W h hW
  obtain ⟨hsep, hlft, hqc, hfl, -, hsm, -⟩ := hW
  refine ⟨c, hc, fun O' _ _ _ _ ϖ ϖ' hϖ hϖ' hpow => ?_⟩
  set q := Spec.map (CommRingCat.ofHom (algebraMap O O')) with hq
  set p := pullback.snd h q with hp
  have h0' : CharZero (IsLocalRing.ResidueField O') := residueField_charZero_of_algebra O O' h0
  have hinj : Function.Injective (algebraMap O O') := by
    refine injective_algebraMap_of_irreducible O O' ϖ hϖ ?_
    rw [← hpow]
    exact pow_ne_zero _ hϖ'.ne_zero
  have hsmY : HasSmoothGenericFibre p := hBC O O' hinj W h hsm
  obtain ⟨V', ν, hν, 𝔟, V'', β, hβ, h𝔟, hregV⟩ := H O' ϖ ϖ' hϖ hϖ' hpow
  obtain ⟨𝔠, hνbl, h𝔠⟩ := hNB O' (pullback h q) p V' ν hν
  have hYN : IsNoetherian (pullback h q) := hNoeth O' (pullback h q) p
  obtain ⟨K, hK, hKs⟩ := hComp (pullback h q) V' V'' ν β 𝔠 𝔟 hνbl hβ
  have hKsupp : ∀ y, y ∈ K.support → p y = IsLocalRing.closedPoint O' := by
    intro y hy
    rcases hKs hy with h1 | ⟨v, hv, rfl⟩
    · exact h𝔠 y h1
    · rw [← Scheme.Hom.comp_apply]
      exact h𝔟 v hv
  have hνf : IsFinite ν := hν.1
  have hV'N : IsNoetherian V' := hNoeth O' V' (ν ≫ p)
  have hβp : IsProper β := hProp V' V'' β 𝔟 hβ
  refine ⟨K, V'', β ≫ ν, hK, hKsupp, by rw [Category.assoc]; exact hregV, inferInstance, ?_⟩
  refine hSI O' (pullback h q) V'' p (β ≫ ν) (hIso _ _ _ K hK _ fun y hy hyU => hyU (hKsupp y hy)) hsmY

end Desingularization.ResidueCharZero
