import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.BlowupConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IdealSheafCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.IdealSheafCorrespondenceSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.NoetherianCenters
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.comap_map_of_isClosedImmersion {X P : Scheme.{u}} (i : X ⟶ P) [IsClosedImmersion i]
    (J : X.IdealSheafData) : (J.map i).comap i = J := by
  have hpb : IsPullback J.subschemeι (𝟙 _) i (J.subschemeι ≫ i) :=
    IsPullback.of_vert_isIso_mono ⟨by simp⟩
  have hker := Scheme.IdealSheafData.ker_fst_of_isClosedImmersion (J.subschemeι ≫ i) i
  have hfst : pullback.fst i (J.subschemeι ≫ i) = hpb.isoPullback.inv ≫ J.subschemeι := by
    rw [Iso.eq_inv_comp, hpb.isoPullback_hom_fst]
  rw [Scheme.IdealSheafData.map, ← hker, hfst, Scheme.Hom.ker_comp_of_isIso]
  simp

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.comap_self_eq_bot {X : Scheme.{u}} (I : X.IdealSheafData) : I.comap I.subschemeι = ⊥ := by
  have hI : (⊥ : I.subscheme.IdealSheafData).map I.subschemeι = I := by
    rw [Scheme.IdealSheafData.map_bot, Scheme.IdealSheafData.ker_subschemeι]
  calc I.comap I.subschemeι
      = ((⊥ : I.subscheme.IdealSheafData).map I.subschemeι).comap I.subschemeι := by rw [hI]
    _ = ⊥ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.comap_map_of_isClosedImmersion _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.support_pow_le {X : Scheme.{u}} (I : X.IdealSheafData) (n : ℕ) :
    (I ^ n).support ≤ I.support := by
  cases n with
  | zero => simp
  | succ n => rw [Scheme.IdealSheafData.support_pow_succ]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.regular_of_iso {S T : Scheme.{u}} (e : S ⟶ T) [IsIso e]
    (hT : ∀ t : T, IsRegularLocalRing (T.presheaf.stalk t)) (s : S) :
    IsRegularLocalRing (S.presheaf.stalk s) := by
  have := ((isIso_iff_isIso_stalkMap e).mp inferInstance).2 s
  have := hT (e s)
  exact IsRegularLocalRing.of_ringEquiv (asIso (e.stalkMap s)).commRingCatIsoToRingEquiv

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.regular_of_isBlowup_of_isBlowup {X B₁ B₂ : Scheme.{u}} {π₁ : B₁ ⟶ X} {π₂ : B₂ ⟶ X}
    {I : X.IdealSheafData} (h₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π₁ I) (h₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π₂ I)
    (hreg : ∀ b : B₁, IsRegularLocalRing (B₁.presheaf.stalk b)) (b : B₂) :
    IsRegularLocalRing (B₂.presheaf.stalk b) := by
  obtain ⟨u, hu, -⟩ := h₁.2 B₂ π₂ h₂.1
  obtain ⟨v, hv, -⟩ := h₂.2 B₁ π₁ h₁.1
  obtain ⟨w₂, _, hu2⟩ := h₂.2 B₂ π₂ h₂.1
  obtain ⟨w₁, _, hv1⟩ := h₁.2 B₁ π₁ h₁.1
  have e1 : u ≫ v = 𝟙 _ := (hu2 _ (by show (u ≫ v) ≫ π₂ = π₂; rw [Category.assoc, hv, hu])).trans
    (hu2 _ (Category.id_comp _)).symm
  have e2 : v ≫ u = 𝟙 _ := (hv1 _ (by show (v ≫ u) ≫ π₁ = π₁; rw [Category.assoc, hu, hv])).trans
    (hv1 _ (Category.id_comp _)).symm
  have : IsIso u := ⟨⟨v, e1, e2⟩⟩
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.regular_of_iso u hreg b

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.support_map_subset {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f] (K : X.IdealSheafData) (S : Set Y)
    (hS : IsClosed S) (h : ∀ x ∈ (K.support : Set X), f x ∈ S) :
    ((K.map f).support : Set Y) ⊆ S := by
  rw [Scheme.IdealSheafData.support_map, TopologicalSpace.Closeds.coe_closure]
  exact closure_minimal (by rintro _ ⟨x, hx, rfl⟩; exact h x hx) hS

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.isNoetherian_of_locallyOfFiniteType {X Y : Scheme.{u}} (f : X ⟶ Y) [IsNoetherian Y] [LocallyOfFiniteType f] [QuasiCompact f] :
    IsNoetherian X := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  exact {}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.isNoetherian_ambient {p : ℕ} [Fact p.Prime] (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) : IsNoetherian E.EE := by
  have : IsNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.isNoetherianRing_intLocalizationAtPrime p
  have := E.lft
  have := E.qc
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.isNoetherian_of_locallyOfFiniteType E.s

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.isNoetherian_centerSubscheme {p : ℕ} [Fact p.Prime] (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) : IsNoetherian E.I.subscheme := by
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.isNoetherian_ambient E
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.isNoetherian_of_locallyOfFiniteType E.I.subschemeι

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.isNoetherian_of_isNormalizedBlowup {S W : Scheme.{u}} [IsNoetherian S] {π : W ⟶ S} {I : S.IdealSheafData}
    (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup π I) : IsNoetherian W := by
  obtain ⟨B, b, ν, hb, hνb, hfin, -⟩ := h
  have : LocallyOfFiniteType b :=
    _root_.Desingularization.Blowup.locallyOfFiniteType_of_isBlowupAlongIdealSheaf (show _root_.Desingularization.Blowup.IsBlowupAlongIdealSheaf b I from hb)
  have : IsProper b := _root_.Desingularization.Blowup.isProper_of_isBlowupAlongIdealSheaf (I := I) hb
  have : IsFinite ν := hfin
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.isNoetherian_of_locallyOfFiniteType (ν ≫ b)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupAsBlowup.NoetherianCenters
