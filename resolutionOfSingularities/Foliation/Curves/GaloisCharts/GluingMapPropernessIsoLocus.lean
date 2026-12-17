import Mathlib
import Foliation.Curves.GaloisCharts.ChartsAndBridges

open AlgebraicGeometry CategoryTheory

universe u

namespace Foliation.Curves.GaloisCharts

open Statement CompleteModels GaloisCharts

noncomputable def stalkImageVia {K : Type u} [Field K] {W : Scheme.{u}} [AlgebraicGeometry.IsIntegral W] (φ : W.functionField →+* K) (w : W) : Set K :=
  Set.range (fun a : W.presheaf.stalk w => φ (algebraMap (W.presheaf.stalk w) W.functionField a))

def IsGluedSchemeOfModel (k : Type u) {K : Type u} [Field k] [Field K] [Algebra k K] {s : ℕ} (A : Fin s → Subalgebra k K)
    (W : Scheme.{u}) [AlgebraicGeometry.IsIntegral W] (ι : ∀ j, Spec (.of (A j)) ⟶ W) (pW : W ⟶ Spec (.of k))
    (φ : W.functionField →+* K) : Prop :=
  (∀ j, IsOpenImmersion (ι j)) ∧ (∀ w : W, ∃ j, w ∈ Set.range ⇑(ι j)) ∧
  (∀ (j j' : Fin s) (y : Spec (.of (A j))) (y' : Spec (.of (A j'))),
      localizationSet k (A j) y.asIdeal = localizationSet k (A j') y'.asIdeal → ι j y = ι j' y') ∧
  (∀ j, ι j ≫ pW = Spec.map (CommRingCat.ofHom (algebraMap k (A j)))) ∧
  LocallyOfFiniteType pW ∧ QuasiCompact pW ∧ IsSeparated pW ∧
  (∀ j (y : Spec (.of (A j))), stalkImageVia φ (ι j y) = localizationSet k (A j) y.asIdeal) ∧
  (∀ j, letI := specFunctionFieldAlgebra (A j)
    ∃ ε : K →+* (Spec (.of (A j))).functionField,
      (∀ a : A j, ε (a : K) = algebraMap (A j) (Spec (.of (A j))).functionField a) ∧
      ∀ (U : W.Opens) [Nonempty U] [Nonempty (ι j ⁻¹ᵁ U)] (t : Γ(W, U)),
        ε (φ (W.germToFunctionField U t)) = (Spec (.of (A j))).germToFunctionField (ι j ⁻¹ᵁ U) ((ι j).app U t))

def ModelGluesToScheme : Prop :=
  ∀ (k K : Type u) [Field k] [Field K] [Algebra k K] (s : ℕ) (A : Fin s → Subalgebra k K),
    IsModelData k A → IsSeparatedModel k A →
    ∃ (W : Scheme.{u}) (_ : AlgebraicGeometry.IsIntegral W) (ι : ∀ j, Spec (.of (A j)) ⟶ W) (pW : W ⟶ Spec (.of k))
      (φ : W.functionField →+* K), IsGluedSchemeOfModel k A W ι pW φ

def GluedModelMapsToScheme : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k)) [AlgebraicGeometry.IsIntegral X] [IsProper f],
  letI := functionFieldAlgebra f
  ∀ (sX : ℕ) (AX : Fin sX → Subalgebra k X.functionField),
    (∀ R : Subalgebra k X.functionField,
      IsLocalRingOfModel k AX R ↔ ∃ x : X, (R : Set X.functionField) = stalkImage x) →
  ∀ (s : ℕ) (A : Fin s → Subalgebra k X.functionField), IsModelData k A → ModelDominates k A AX →
  ∀ (W : Scheme.{u}) [AlgebraicGeometry.IsIntegral W] (ι : ∀ j, Spec (.of (A j)) ⟶ W) (pW : W ⟶ Spec (.of k))
    (φ : W.functionField →+* X.functionField), IsGluedSchemeOfModel k A W ι pW φ →
  ∃ π : W ⟶ X, π ≫ f = pW ∧
    (∀ (U : X.Opens) [Nonempty U] [Nonempty (π ⁻¹ᵁ U)] (t : Γ(X, U)),
      φ (W.germToFunctionField (π ⁻¹ᵁ U) (π.app U t)) = X.germToFunctionField U t) ∧
    (∀ w : W, RingDominates (stalkImage (π w)) (stalkImageVia φ w)) ∧
    ∀ (w : W) (x : X), RingDominates (stalkImage x) (stalkImageVia φ w) → π w = x

def GluedCompleteModelUniversallyClosed : Prop :=
  ∀ (k K : Type u) [Field k] [Field K] [Algebra k K] (s : ℕ) (A : Fin s → Subalgebra k K),
    IsCompleteModel k A →
  ∀ (W : Scheme.{u}) [AlgebraicGeometry.IsIntegral W] (ι : ∀ j, Spec (.of (A j)) ⟶ W) (pW : W ⟶ Spec (.of k))
    (φ : W.functionField →+* K), IsGluedSchemeOfModel k A W ι pW φ → UniversallyClosed pW

def ProperBirationalIsoNearEqualStalks : Prop :=
  ∀ (X W : Scheme.{u}) [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral W] (π : W ⟶ X) [IsProper π]
    (φ : W.functionField →+* X.functionField),
    (∀ (U : X.Opens) [Nonempty U] [Nonempty (π ⁻¹ᵁ U)] (t : Γ(X, U)),
      φ (W.germToFunctionField (π ⁻¹ᵁ U) (π.app U t)) = X.germToFunctionField U t) →
    ∃ V : X.Opens, IsIso (π ∣_ V) ∧ ∀ w : W, stalkImageVia φ w = stalkImage (π w) → π w ∈ V

theorem ringDominates_refl {K : Type u} [Field K] (S : Set K) : RingDominates S S :=
  ⟨subset_rfl, fun _ _ => Iff.rfl⟩

theorem stalkImage_genericPoint (X : Scheme.{u}) [AlgebraicGeometry.IsIntegral X] : stalkImage (genericPoint X) = Set.univ := by
  refine Set.eq_univ_of_forall fun z => ⟨z, ?_⟩
  change (X.presheaf.stalkSpecializes _).hom z = z
  rw [TopCat.Presheaf.stalkSpecializes_refl]
  rfl

theorem localizationSet_bot_eq_univ (k : Type u) {K : Type u} [Field k] [Field K] [Algebra k K] (A : Subalgebra k K)
    (hA : ∀ x : K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b) : localizationSet k A ⊥ = Set.univ := by
  refine Set.eq_univ_of_forall fun z => ?_
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA z
  refine ⟨⟨a, ha⟩, ⟨b, hb⟩, ?_, rfl⟩
  rw [Ideal.mem_bot]
  intro h
  exact hb0 (congrArg Subtype.val h)

theorem existsSchemeOfCompleteModel_of_gluing (hG : ModelGluesToScheme.{u}) (hM : GluedModelMapsToScheme.{u}) (hP : GluedCompleteModelUniversallyClosed.{u}) (hI : ProperBirationalIsoNearEqualStalks.{u}) :
    ExistsSchemeOfCompleteModel.{u} := by
  intro k _ X f _ _
  let := functionFieldAlgebra f
  intro sX AX hAX sW AW hW hdom
  obtain ⟨hmd, hsep, hcpl⟩ := hW
  obtain ⟨W, hWi, ι, pW, φ, hgl⟩ := hG k X.functionField sW AW hmd hsep
  obtain ⟨π, hπf, hπc, hπd, hπu⟩ := hM k X f sX AX hAX sW AW hmd hdom W ι pW φ hgl
  have hUC : UniversallyClosed pW := hP k X.functionField sW AW ⟨hmd, hsep, hcpl⟩ W ι pW φ hgl
  obtain ⟨hoi, hcov, hsame, hk, hlft, hqc, hsepW, hpt, hε⟩ := hgl
  have hprW : IsProper (π ≫ f) := by
    rw [hπf]
    exact { toIsSeparated := hsepW, toUniversallyClosed := hUC, toLocallyOfFiniteType := hlft }
  have hprπ : IsProper π := IsProper.of_comp π f
  obtain ⟨V, hVi, hVmem⟩ := hI X W π φ hπc

  let j0 : Fin sW := ⟨0, hmd.1⟩
  let y0 : Spec (.of (AW j0)) := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (AW j0))
  have h0 : stalkImageVia φ (ι j0 y0) = Set.univ := (hpt j0 y0).trans (localizationSet_bot_eq_univ k (AW j0) ((hmd.2 j0).2))
  have hπ0 : π (ι j0 y0) = genericPoint X :=
    hπu _ _ (by rw [stalkImage_genericPoint, h0]; exact ringDominates_refl _)
  have hV0 : π (ι j0 y0) ∈ V := hVmem _ (by rw [h0, hπ0, stalkImage_genericPoint])
  refine ⟨W, π, ι, V, hprπ, hoi, hcov, hsame, fun j => by rw [hπf]; exact hk j, ?_, ⟨_, hV0⟩, hVi, ?_, ?_⟩
  · intro j
    obtain ⟨ε, hε1, hε2⟩ := hε j
    refine ⟨ε, hε1, ?_⟩
    intro U _ hne t
    have : Nonempty (π ⁻¹ᵁ U) := by
      obtain ⟨y⟩ := hne
      exact ⟨⟨ι j y.1, y.2⟩⟩
    rw [← hπc U t]
    exact @hε2 (π ⁻¹ᵁ U) _ hne (π.app U t)
  · exact (π ⁻¹ᵁ V).2.dense ⟨_, hV0⟩
  · rintro x ⟨R, ⟨j, P, hP, hR⟩, hRx⟩ -
    let y : Spec (.of (AW j)) := (⟨P, hP⟩ : PrimeSpectrum (AW j))
    have hy : stalkImageVia φ (ι j y) = stalkImage x := (hpt j y).trans (hR.symm.trans hRx)
    have hπx : π (ι j y) = x := hπu _ x (by rw [hy]; exact ringDominates_refl _)
    have := hVmem (ι j y) (by rw [hπx]; exact hy)
    rwa [hπx] at this

end Foliation.Curves.GaloisCharts
