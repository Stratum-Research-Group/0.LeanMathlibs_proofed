import Desingularization.SemistableReduction.FamilyLocalUniformization.FamiliesOverCurves.SimultaneousSemistableReductionDefs
import Desingularization.SemistableReduction.FamiliesOverCurves.IntegralClosureFiniteness
open AlgebraicGeometry CategoryTheory
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr
open Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

def IsStrictSemistableAt {W S : Scheme.{u}} (g : W ⟶ S) (w : W) : Prop :=
  IsRegularLocalRing (W.presheaf.stalk w) ∧
    ∀ ϖ : S.presheaf.stalk (g w), Irreducible ϖ →
      ∃ (m : ℕ) (z : Fin m → W.presheaf.stalk w) (I : Finset (Fin m)) (e : (W.presheaf.stalk w)ˣ),
        I.Nonempty ∧ Ideal.span (Set.range z) = IsLocalRing.maximalIdeal (W.presheaf.stalk w) ∧
        ringKrullDim (W.presheaf.stalk w) = m ∧
        (g.stalkMap w).hom ϖ = (e : W.presheaf.stalk w) * ∏ i ∈ I, z i

def HasSemistableModel {X S : Scheme.{u}} (f : X ⟶ S) (O' : CommRingCat.{u}) [IsLocalRing O'] (γ : Spec O' ⟶ S) : Prop :=
  ∃ (a : (Limits.pullback f γ).IdealSheafData) (W : Scheme.{u}) (π : W ⟶ Limits.pullback f γ),
    Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong π a ∧ (∀ x ∈ a.support, Limits.pullback.snd f γ x = IsLocalRing.closedPoint O') ∧
    Desingularization.SemistableReduction.KnudsenMumfordWaterman.IsStrictlySemistable (π ≫ Limits.pullback.snd f γ)

noncomputable def constantsToStalk {k : Type u} [Field k] {S : Scheme.{u}} (σ : S ⟶ Spec (CommRingCat.of k)) (s : S) : k →+* S.presheaf.stalk s :=
  ((S.presheaf.germ ⊤ s trivial).hom.comp σ.appTop.hom).comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom

noncomputable def specExtensionToGenericPoint (S : Scheme.{u}) [IsIntegral S] (E' : Type u) [Field E'] [Algebra S.functionField E'] : Spec (CommRingCat.of E') ⟶ S :=
  Spec.map (CommRingCat.ofHom (algebraMap S.functionField E')) ≫ S.fromSpecStalk (genericPoint S)

noncomputable def normalizationInField (S : Scheme.{u}) [IsIntegral S] (E' : Type u) [Field E'] [Algebra S.functionField E'] : Scheme.{u} :=
  (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.specExtensionToGenericPoint S E').normalization

noncomputable def fromNormalizationInField (S : Scheme.{u}) [IsIntegral S] (E' : Type u) [Field E'] [Algebra S.functionField E'] : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.normalizationInField S E' ⟶ S :=
  (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.specExtensionToGenericPoint S E').fromNormalization

instance instIsIntegralNormalizationInField (S : Scheme.{u}) [IsIntegral S] (E' : Type u) [Field E'] [Algebra S.functionField E'] : IsIntegral (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.normalizationInField S E') :=
  inferInstanceAs (IsIntegral (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.specExtensionToGenericPoint S E').normalization)

def ExistsExtensionWithSemistableModelsOverCurve : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [IsAlgClosed k] [CharP k p]
    (S X : Scheme.{u}) (σ : S ⟶ Spec (CommRingCat.of k)) (f : X ⟶ S)
    [IsIntegral S] [IsSeparated σ] [LocallyOfFiniteType σ] [QuasiCompact σ]
    [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] [Flat f],
    (∀ s : S, IsRegularLocalRing (S.presheaf.stalk s) ∧ ringKrullDim (S.presheaf.stalk s) ≤ 1) →
    ∀ U₀ : S.Opens, (U₀ : Set S).Nonempty → Smooth (f ∣_ U₀) →
    ∃ (E' : Type u) (_ : Field E') (_ : Algebra S.functionField E') (_ : FiniteDimensional S.functionField E'),
      ∀ s : S, s ∉ U₀ → ∀ (O' : Type u) [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O']
        (ρ : S.presheaf.stalk s →+* O') (e : O' →+* E'),
        Function.Injective e → (∀ x : E', ∃ a b : O', b ≠ 0 ∧ x = e a / e b) →
        (∀ a, e (ρ a) = algebraMap S.functionField E' (algebraMap (S.presheaf.stalk s) S.functionField a)) → IsLocalHom ρ →
        Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.HasSemistableModel f (CommRingCat.of O') (Spec.map (CommRingCat.ofHom ρ) ≫ S.fromSpecStalk s)

def SimultaneousModelsOverCurveOfLocal : Prop := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.SimultaneousSemistableReduction.{u} → Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.ExistsExtensionWithSemistableModelsOverCurve.{u}

def NormalizationIsFiniteSurjective : Prop :=
  Desingularization.SemistableReduction.SemistableModelsOverDvr.FiniteIntegralClosure.{u} → ∀ (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [IsAlgClosed k] [CharP k p]
    (S : Scheme.{u}) (σ : S ⟶ Spec (CommRingCat.of k)) [IsIntegral S] [IsSeparated σ] [LocallyOfFiniteType σ] [QuasiCompact σ]
    (E' : Type u) [Field E'] [Algebra S.functionField E'] [FiniteDimensional S.functionField E'],
    IsFinite (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.fromNormalizationInField S E') ∧ Surjective (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.fromNormalizationInField S E') ∧ IsNoetherian (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.normalizationInField S E') ∧ (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.normalizationInField S E').IsSeparated

def NormalizationStalkRegularDimLeOne : Prop :=
  Desingularization.SemistableReduction.SemistableModelsOverDvr.FiniteIntegralClosure.{u} → ∀ (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [IsAlgClosed k] [CharP k p]
    (S : Scheme.{u}) (σ : S ⟶ Spec (CommRingCat.of k)) [IsIntegral S] [IsSeparated σ] [LocallyOfFiniteType σ] [QuasiCompact σ]
    (E' : Type u) [Field E'] [Algebra S.functionField E'] [FiniteDimensional S.functionField E'],
    (∀ s : S, IsRegularLocalRing (S.presheaf.stalk s) ∧ ringKrullDim (S.presheaf.stalk s) ≤ 1) →
    (∀ t : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.normalizationInField S E', IsRegularLocalRing ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.normalizationInField S E').presheaf.stalk t) ∧ ringKrullDim ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.normalizationInField S E').presheaf.stalk t) ≤ 1) ∧
    ∃ e : ∀ t : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.normalizationInField S E', (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.normalizationInField S E').presheaf.stalk t →+* E', (∀ t, Function.Injective (e t)) ∧
      (∀ t (x : E'), ∃ a b : (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.normalizationInField S E').presheaf.stalk t, b ≠ 0 ∧ x = e t a / e t b) ∧
      ∀ t (a : S.presheaf.stalk (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.fromNormalizationInField S E' t)), e t (((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.fromNormalizationInField S E').stalkMap t).hom a) =
        algebraMap S.functionField E' (algebraMap (S.presheaf.stalk (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.fromNormalizationInField S E' t)) S.functionField a)

def IsFieldOrDvrOfRegularDimLeOne : Prop :=
  ∀ (R : Type u) [CommRing R] [IsDomain R] [IsRegularLocalRing R], ringKrullDim R ≤ 1 → IsField R ∨ IsDiscreteValuationRing R

def IsDiscreteValuationRingStalkOffOpen : Prop :=
  ∀ (B : Scheme.{u}) [IsIntegral B], (∀ b : B, IsRegularLocalRing (B.presheaf.stalk b) ∧ ringKrullDim (B.presheaf.stalk b) ≤ 1) →
    ∀ V : B.Opens, (V : Set B).Nonempty → ∀ t : B, t ∉ V → IsDiscreteValuationRing (B.presheaf.stalk t)

def IsDiscreteValuationRingStalkOffOpenOfRegularDvr : Prop := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.IsFieldOrDvrOfRegularDimLeOne.{u} → Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.IsDiscreteValuationRingStalkOffOpen.{u}

def SmoothOnOpenPullbackSnd : Prop :=
  ∀ (X S S' : Scheme.{u}) (f : X ⟶ S) (q : S' ⟶ S) (U₀ : S.Opens), Smooth (f ∣_ U₀) →
    Smooth (Limits.pullback.snd f q ∣_ (q ⁻¹ᵁ U₀))

def HasSemistableModelCompIffPullback : Prop :=
  ∀ (X S S' : Scheme.{u}) (f : X ⟶ S) (q : S' ⟶ S) (O' : CommRingCat.{u}) [IsLocalRing O'] (γ : Spec O' ⟶ S'),
    Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.HasSemistableModel f O' (γ ≫ q) ↔ Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.HasSemistableModel (Limits.pullback.snd f q) O' γ

def ExistsSemistableBlowupOfLocalModels : Prop :=
  ∀ (B Y : Scheme.{u}) (h : Y ⟶ B) [IsIntegral B] [IsNoetherian B] [B.IsSeparated] [LocallyOfFiniteType h] [QuasiCompact h],
    (∀ b : B, IsRegularLocalRing (B.presheaf.stalk b) ∧ ringKrullDim (B.presheaf.stalk b) ≤ 1) →
    ∀ V : B.Opens, (V : Set B).Nonempty → Smooth (h ∣_ V) →
    (∀ t : B, t ∉ V → Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.HasSemistableModel h (B.presheaf.stalk t) (B.fromSpecStalk t)) →
    ∃ (a : Y.IdealSheafData) (W : Scheme.{u}) (π : W ⟶ Y),
      Desingularization.SingleBlowup.BlowupResolutions.IsBlowupAlong π a ∧ IsProper π ∧ IsIso (π ∣_ (h ⁻¹ᵁ V)) ∧ Desingularization.SemistableReduction.KnudsenMumfordWaterman.IsStrictlySemistable (π ≫ h)

theorem semistableReductionFamilyOverCurve_of_semistableBlowup (h0 : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.SimultaneousSemistableReduction.{u}) (hIC : Desingularization.SemistableReduction.SemistableModelsOverDvr.FiniteIntegralClosure.{u}) (hA : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.SimultaneousModelsOverCurveOfLocal.{u}) (hN1 : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationIsFiniteSurjective.{u}) (hN2 : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.NormalizationStalkRegularDimLeOne.{u}) (hD : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.IsDiscreteValuationRingStalkOffOpen.{u})
    (hB : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.SmoothOnOpenPullbackSnd.{u}) (hP : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.HasSemistableModelCompIffPullback.{u}) (hG : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.ExistsSemistableBlowupOfLocalModels.{u}) : Desingularization.SemistableReduction.KnudsenMumfordWaterman.SemistableReductionFamilyOverCurve.{u} := by
  intro p _ k _ _ _ S X σ f _ _ _ _ _ _ _ _ hreg hU
  obtain ⟨U₀, hne, hsm⟩ := hU
  obtain ⟨E', i1, i2, i3, hE⟩ := hA h0 p k S X σ f hreg U₀ hne hsm
  obtain ⟨hfin, hsur, hnoe, hsep⟩ := hN1 hIC p k S σ E'
  obtain ⟨hreg', e, he1, he2, he3⟩ := hN2 hIC p k S σ E' hreg
  have hne' : (((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.fromNormalizationInField S E') ⁻¹ᵁ U₀ : (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.normalizationInField S E').Opens) : Set (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.normalizationInField S E')).Nonempty := by
    obtain ⟨s, hs⟩ := hne
    obtain ⟨t, rfl⟩ := hsur.surj s
    exact ⟨t, hs⟩
  have hloc : ∀ t : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.normalizationInField S E', t ∉ (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.fromNormalizationInField S E') ⁻¹ᵁ U₀ →
      Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.HasSemistableModel (Limits.pullback.snd f (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.fromNormalizationInField S E')) ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.normalizationInField S E').presheaf.stalk t) ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.normalizationInField S E').fromSpecStalk t) := by
    intro t ht
    have := hD (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.normalizationInField S E') hreg' _ hne' t ht
    have h1 := hE (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.fromNormalizationInField S E' t) ht ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.normalizationInField S E').presheaf.stalk t) ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.fromNormalizationInField S E').stalkMap t).hom (e t) (he1 t) (he2 t) (he3 t) inferInstance
    refine (hP X S (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.normalizationInField S E') f (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.fromNormalizationInField S E') _ _).1 ?_
    have h2 : Spec.map (CommRingCat.ofHom ((Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.fromNormalizationInField S E').stalkMap t).hom) ≫ S.fromSpecStalk (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.fromNormalizationInField S E' t) =
        (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.normalizationInField S E').fromSpecStalk t ≫ Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.fromNormalizationInField S E' := Scheme.SpecMap_stalkMap_fromSpecStalk (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.fromNormalizationInField S E')
    rw [← h2]; exact h1
  obtain ⟨a, W, π, ha, hpr, hiso, hss⟩ := hG (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.normalizationInField S E') _ (Limits.pullback.snd f (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.fromNormalizationInField S E')) hreg' _ hne' (hB X S _ f _ U₀ hsm) hloc
  exact ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.normalizationInField S E', Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.fromNormalizationInField S E', a, W, π, (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.fromNormalizationInField S E') ⁻¹ᵁ U₀, inferInstance, hfin, hsur, fun s => (hreg' s).1, hne', ha, hpr, hiso, hss⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr
