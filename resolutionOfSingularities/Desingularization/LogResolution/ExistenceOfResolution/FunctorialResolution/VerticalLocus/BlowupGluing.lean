import Desingularization.HironakaResolution.Blowup.BlowupCoproduct
import Desingularization.HironakaResolution.Blowup.BlowupCoproductSupplement
import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CompositeBlowups
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.CanonicalResolutionInCharZero
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.HorizontalAndVerticalParts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.SingularLocusPullbacks
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.VarietiesOverPrimeFields
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.BlowupGluing
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.coprod_point_cases {A B : Scheme.{u}} (x : (A ⨿ B : Scheme.{u})) :
    (∃ a : A, (coprod.inl : A ⟶ A ⨿ B) a = x) ∨ (∃ b : B, (coprod.inr : B ⟶ A ⨿ B) b = x) := by
  obtain ⟨(a | b), rfl⟩ := (coprodMk A B).surjective x
  · exact Or.inl ⟨a, (coprodMk_inl A B a).symm⟩
  · exact Or.inr ⟨b, (coprodMk_inr A B b).symm⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.normal_stalk_iff_of_isIso_stalkMap {A B : Scheme.{u}} (f : A ⟶ B) (a : A) [IsIso (f.stalkMap a)] :
    (IsDomain (B.presheaf.stalk (f a)) ∧ IsIntegrallyClosed (B.presheaf.stalk (f a))) ↔
      (IsDomain (A.presheaf.stalk a) ∧ IsIntegrallyClosed (A.presheaf.stalk a)) := by
  let e := (asIso (f.stalkMap a)).commRingCatIsoToRingEquiv
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨e.symm.toMulEquiv.isDomain, IsIntegrallyClosed.of_equiv e⟩
  · rintro ⟨h1, h2⟩
    exact ⟨e.toMulEquiv.isDomain, IsIntegrallyClosed.of_equiv e.symm⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.regular_target_of_isIso_stalkMap {A B : Scheme.{u}} (f : A ⟶ B) (a : A) [IsIso (f.stalkMap a)]
    (h : IsRegularLocalRing (A.presheaf.stalk a)) : IsRegularLocalRing (B.presheaf.stalk (f a)) :=
  IsRegularLocalRing.of_ringEquiv (asIso (f.stalkMap a)).commRingCatIsoToRingEquiv.symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.regular_source_of_isIso_stalkMap {A B : Scheme.{u}} (f : A ⟶ B) (a : A) [IsIso (f.stalkMap a)]
    (h : IsRegularLocalRing (B.presheaf.stalk (f a))) : IsRegularLocalRing (A.presheaf.stalk a) :=
  IsRegularLocalRing.of_ringEquiv (asIso (f.stalkMap a)).commRingCatIsoToRingEquiv

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.isNormal_coprod {A B : Scheme.{u}} (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme A) (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme B) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalScheme (A ⨿ B : Scheme.{u}) := by
  intro x
  rcases _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.coprod_point_cases x with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.normal_stalk_iff_of_isIso_stalkMap (coprod.inl : A ⟶ A ⨿ B) a).2 (hA a)
  · exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.normal_stalk_iff_of_isIso_stalkMap (coprod.inr : B ⟶ A ⨿ B) b).2 (hB b)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.isBlowup_glue_of_trivial_on_complement {X U V W : Scheme.{u}} (e : U ⨿ V ⟶ X) [IsIso e] (J : X.IdealSheafData)
    (π : W ⟶ U) (h₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π (J.comap (coprod.inl ≫ e))) (h₂ : J.comap (coprod.inr ≫ e) = ⊤) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong (coprod.map π (𝟙 V) ≫ e) J := by
  have h : _root_.Desingularization.Blowup.IsBlowupAlongIdealSheaf (coprod.map π (𝟙 V)) (J.comap e) := by
    refine _root_.Desingularization.Blowup.IsBlowupAlongIdealSheaf.coprod ?_ ?_
    · rw [← Scheme.IdealSheafData.comap_comp]; exact h₁
    · rw [← Scheme.IdealSheafData.comap_comp, h₂]; exact _root_.Desingularization.Blowup.isBlowupAlongIdealSheaf_id_top V
  exact _root_.Desingularization.Blowup.IsBlowupAlongIdealSheaf.comp_isIso h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.exists_blowup_of_tower_with_centers_over_nowhere_dense (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CompositeOfBlowupsIsBlowup.{u}) (X : Scheme.{u}) [IsNoetherian X] [IsReduced X] (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerOfBlowups X)
    (n : ℕ) (N : Set X) (hN : IsClosed N) (hNd : IsNowhereDense N) (hq : ∀ i, QuasiCompact (T.p i))
    (hc : ∀ i, IsNowhereDense ((T.c i).support : Set (T.Y i)))
    (hcN : ∀ i, ((T.c i).support : Set (T.Y i)) ⊆ T.p i ⁻¹' N) :
    ∃ d : ℕ → ℕ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong (T.p n) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.towerIdeal T d n) ∧ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.towerIdeal T d n).support : Set X) ⊆ N := by
  have hs : ∀ d i, ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.towerIdeal T d i).support : Set X) ⊆ N := fun d i =>
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.towerIdeal_support_subset T d i (fun k _ => hq k)).trans (by
      simp only [Set.iUnion_subset_iff]
      intro k _
      exact closure_minimal (Set.image_subset_iff.mpr (hcN k)) hN)
  have key : ∀ n, ∃ d : ℕ → ℕ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong (T.p n) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.towerIdeal T d n) := by
    intro n
    induction n with
    | zero => have := T.p_zero; exact ⟨fun _ => 0, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.isBlowupAlong_top_of_isIso _⟩
    | succ i ih =>
      obtain ⟨d, hb⟩ := ih
      obtain ⟨d₀, hd₀⟩ := hB X (T.Y i) (T.Y (i + 1)) (T.p i) (T.π i) _ (T.c i) inferInstance
        (hNd.mono (hs d i)) (hc i) hb (T.blowup i)
      have e : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.towerIdeal T (Function.update d i d₀) i = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.towerIdeal T d i :=
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.towerIdeal_congr T _ _ i (fun k hk => Function.update_of_ne (by omega) _ _)
      refine ⟨Function.update d i d₀, ?_⟩
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.towerIdeal, e, Function.update_self, ← T.π_p i]; exact hd₀ d₀ le_rfl
  obtain ⟨d, hd⟩ := key n
  exact ⟨d, hd, hs d n⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.VerticalLocus.BlowupGluing
