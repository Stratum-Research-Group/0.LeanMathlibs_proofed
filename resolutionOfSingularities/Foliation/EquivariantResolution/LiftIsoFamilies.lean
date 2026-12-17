import Mathlib
import Foliation.EquivariantResolution.MaxOrderReductionStatements
import Foliation.EquivariantResolution.DerivationSheaf
import Foliation.EquivariantResolution.MarkedPreservation
import Foliation.EquivariantResolution.EquivariantHypothesisOfSteps

universe u

open AlgebraicGeometry CategoryTheory Opposite

namespace Foliation.EquivariantResolution

open Statement Hironaka

variable {k : Type u} [Field k]

theorem isLift_id_self {X : Scheme.{u}} {q : X ⟶ Spec (CommRingCat.of k)} (θ : SchemeDerivation k X q) :
    θ.IsLift (𝟙 X) θ := fun U V h a => isLift_derivationIdComp_id q θ U V h a

theorem der_eq_of_isLift_id {X : Scheme.{u}} {p q : X ⟶ Spec (CommRingCat.of k)}
    (θ' : SchemeDerivation k X q) (θ : SchemeDerivation k X p) (h : θ'.IsLift (𝟙 X) θ) :
    θ'.der = θ.der := by
  funext U a
  have hUU : U.1 ≤ (𝟙 X) ⁻¹ᵁ U.1 := le_refl U.1
  have e : (𝟙 X : X ⟶ X).appLE U.1 U.1 hUU = X.presheaf.map (homOfLE (le_refl U.1)).op := by
    simp only [Scheme.Hom.appLE, Scheme.Hom.id_app]
    rfl
  have := h U U hUU a
  rw [e, presheafMap_homOfLE_self, presheafMap_homOfLE_self] at this
  exact this

theorem isLift_congr_der_left {X Y : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)} {q q' : Y ⟶ Spec (CommRingCat.of k)}
    (f : Y ⟶ X) (θ : SchemeDerivation k X p) (η : SchemeDerivation k Y q) (η' : SchemeDerivation k Y q')
    (hd : η'.der = η.der) (h : η.IsLift f θ) : η'.IsLift f θ := by
  intro U V hV a
  rw [hd]
  exact h U V hV a

theorem isLift_congr_der_right {X Y : Scheme.{u}} {p p' : X ⟶ Spec (CommRingCat.of k)} {q : Y ⟶ Spec (CommRingCat.of k)}
    (f : Y ⟶ X) (θ : SchemeDerivation k X p) (θ' : SchemeDerivation k X p') (η : SchemeDerivation k Y q)
    (hd : θ'.der = θ.der) (h : η.IsLift f θ) : η.IsLift f θ' := by
  intro U V hV a
  rw [hd]
  exact h U V hV a

theorem preserves_congr_der'' {X : Scheme.{u}} {p p' : X ⟶ Spec (CommRingCat.of k)}
    (θ : SchemeDerivation k X p) (θ' : SchemeDerivation k X p') (hd : θ'.der = θ.der)
    (I : X.IdealSheafData) (h : θ.Preserves I) : θ'.Preserves I := by
  intro U a ha
  rw [hd]
  exact h U a ha

theorem exists_isLift_iso {A B : Scheme.{u}} (e : A ≅ B) {pA : A ⟶ Spec (CommRingCat.of k)}
    {pB : B ⟶ Spec (CommRingCat.of k)} (hp : pA = e.hom ≫ pB) (θB : SchemeDerivation k B pB) :
    ∃ θA : SchemeDerivation k A pA, θA.IsLift e.hom θB ∧ θB.IsLift e.inv θA := by
  obtain ⟨θ1, h1, -⟩ := existsUniqueLiftOpenImmersion k B A pB e.hom θB
  let θA : SchemeDerivation k A pA := withStructMap hp θ1
  have hA : θA.IsLift e.hom θB := h1
  refine ⟨θA, hA, ?_⟩
  obtain ⟨θ2, h2, -⟩ := existsUniqueLiftOpenImmersion k A B pA e.inv θA
  have hc : θ2.IsLift (e.inv ≫ e.hom) θB := derivationLiftComp k B A B pB pA _ e.hom e.inv θB θA θ2 hA h2
  rw [e.inv_hom_id] at hc
  have hd := der_eq_of_isLift_id θ2 θB hc
  exact isLift_congr_der_left e.inv θA θ2 θB hd.symm h2

theorem isLift_iso_inv {A B : Scheme.{u}} (e : A ≅ B) {pA : A ⟶ Spec (CommRingCat.of k)}
    {pB : B ⟶ Spec (CommRingCat.of k)} (θA : SchemeDerivation k A pA) (θB : SchemeDerivation k B pB)
    (h : θA.IsLift e.hom θB) : θB.IsLift e.inv θA := by
  obtain ⟨θ2, h2, -⟩ := existsUniqueLiftOpenImmersion k A B pA e.inv θA
  have hc : θ2.IsLift (e.inv ≫ e.hom) θB := derivationLiftComp k B A B pB pA _ e.hom e.inv θB θA θ2 h h2
  rw [e.inv_hom_id] at hc
  have hd := der_eq_of_isLift_id θ2 θB hc
  exact isLift_congr_der_left e.inv θA θ2 θB hd.symm h2

noncomputable def liftAlongIso {A B : Scheme.{u}} (e : A ≅ B) {pA : A ⟶ Spec (CommRingCat.of k)}
    {pB : B ⟶ Spec (CommRingCat.of k)} (hp : pA = e.hom ≫ pB) (θB : SchemeDerivation k B pB) :
    SchemeDerivation k A pA :=
  Classical.choose (exists_isLift_iso e hp θB)

theorem liftAlongIso_isLift {A B : Scheme.{u}} (e : A ≅ B) {pA : A ⟶ Spec (CommRingCat.of k)}
    {pB : B ⟶ Spec (CommRingCat.of k)} (hp : pA = e.hom ≫ pB) (θB : SchemeDerivation k B pB) :
    (liftAlongIso e hp θB).IsLift e.hom θB :=
  (Classical.choose_spec (exists_isLift_iso e hp θB)).1

theorem isLift_inv_liftAlongIso {A B : Scheme.{u}} (e : A ≅ B) {pA : A ⟶ Spec (CommRingCat.of k)}
    {pB : B ⟶ Spec (CommRingCat.of k)} (hp : pA = e.hom ≫ pB) (θB : SchemeDerivation k B pB) :
    θB.IsLift e.inv (liftAlongIso e hp θB) :=
  (Classical.choose_spec (exists_isLift_iso e hp θB)).2

theorem isLift_eqToHom_family {F : ℕ → Scheme.{u}} {q : ∀ j, F j ⟶ Spec (CommRingCat.of k)}
    (θ : ∀ j, SchemeDerivation k (F j) (q j)) {j j' : ℕ} (h : j = j') :
    (θ j).IsLift (eqToHom (congrArg F h)) (θ j') := by
  subst h
  exact isLift_id_self (θ j)

theorem isLift_comp_of_isLift {X Y Z : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
    {q : Y ⟶ Spec (CommRingCat.of k)} {r : Z ⟶ Spec (CommRingCat.of k)} {f : Y ⟶ X} {g : Z ⟶ Y}
    {θX : SchemeDerivation k X p} {θY : SchemeDerivation k Y q} {θZ : SchemeDerivation k Z r}
    (hZ : θZ.IsLift g θY) (hY : θY.IsLift f θX) : θZ.IsLift (g ≫ f) θX :=
  derivationLiftComp k X Y Z p q r f g θX θY θZ hY hZ

theorem preserves_comap_of_isLift {X Y : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}
    {q : Y ⟶ Spec (CommRingCat.of k)} {f : Y ⟶ X} {θX : SchemeDerivation k X p}
    {θY : SchemeDerivation k Y q} (h : θY.IsLift f θX) {I : X.IdealSheafData} (hI : θX.Preserves I) :
    θY.Preserves (I.comap f) :=
  preservesComapOfLift k X Y p q f θX θY I h hI

def IsLiftFamilyAlongBlowupData {X : Scheme.{u}} (d : BlowupData X) (p : X ⟶ Spec (CommRingCat.of k))
    (θ : SchemeDerivation k X p) (θs : ∀ i : ℕ, SchemeDerivation k (d.obj i) (BlowupData.proj d i ≫ p)) : Prop :=
  (θs 0).IsLift d.isoZero.hom θ ∧
    ∀ i, i < d.length → (θs i).Preserves (d.center i) ∧ (θs (i + 1)).IsLift (d.map i) (θs i)

theorem liftsAlongBlowupSeq_toSeq_iff {X : Scheme.{u}} (d : BlowupData X) (p : X ⟶ Spec (CommRingCat.of k))
    (θ : SchemeDerivation k X p) :
    LiftsAlongBlowupSeq d.toSeq p θ ↔ ∃ θs, IsLiftFamilyAlongBlowupData d p θ θs := by
  have hs : ∀ i, d.toSeq.structMap i ≫ p = BlowupData.proj d i ≫ p := fun i =>
    congrArg (· ≫ p) (BlowupData.toSeq_structMap d i)
  constructor
  · rintro ⟨θs, h0, hst⟩
    refine ⟨fun i => withStructMap (hs i).symm (θs i), h0, fun i hi => ?_⟩
    obtain ⟨h1, h2⟩ := hst i hi
    refine ⟨h1, ?_⟩
    have := h2
    rw [BlowupData.toSeq_blowupMap] at this
    exact this
  · rintro ⟨θs, h0, hst⟩
    refine ⟨fun i => withStructMap (hs i) (θs i), h0, fun i hi => ?_⟩
    obtain ⟨h1, h2⟩ := hst i hi
    refine ⟨h1, ?_⟩
    rw [BlowupData.toSeq_blowupMap]
    exact h2

end Foliation.EquivariantResolution
