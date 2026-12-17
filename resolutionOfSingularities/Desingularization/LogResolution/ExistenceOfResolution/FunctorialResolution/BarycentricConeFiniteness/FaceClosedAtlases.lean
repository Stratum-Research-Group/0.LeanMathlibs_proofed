import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidalRules
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.FaceClosedAtlases
open scoped BigOperators

universe u

section

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.onesVector (A : Finset ℕ) : ℕ → ℚ := fun j => if j ∈ A then 1 else 0

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.onesVector_mem_lattice_inter_positive (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.onesVector c.support ∈ c.dualLattice ∩ c.positiveOrthant := by
  classical
  refine ⟨⟨fun j hj => by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.onesVector, hj], fun l _ => ⟨∑ j ∈ c.support, l j, ?_⟩⟩, fun j hj => by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.onesVector, hj],
    fun j => by unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.onesVector; split_ifs <;> norm_num⟩
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.onesVector
  push_cast
  exact Finset.sum_congr rfl fun j hj => by simp [hj]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.onesVector_pos (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone) : ∀ j ∈ c.support, 0 < _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.onesVector c.support j := fun j hj => by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.onesVector, hj]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.barycentricNatural_of_naturalWithCardinality {Bary : ∀ (M : Type u) [CommMonoid M], _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas M} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.IsNaturalBarycentricAtlas Bary) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.IsNaturalBarycentric Bary :=
  ⟨fun M _ hM => ⟨(h.1 M hM).1.1, (h.1 M hM).2⟩, h.2.1, h.2.2⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.forall_mem_atlasCones_valid (Bary : ∀ (M : Type u) [CommMonoid M], _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas M) (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.IsNaturalBarycentric Bary) (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidClass.{u}) :
    ∀ c ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.conesOfType Bary T, c.IsAdmissible := by
  rintro c ⟨M, _, _, hM, s, hs, rfl⟩
  exact ((hB.1 M hM).1.2.1 s hs).1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.exists_loc_eq_chart_onesVector {M : Type u} [CommMonoid M] (B : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas M) (hB : B.IsAdmissible) (s : Finset (Submonoid M)) (hs : s ∈ B.charts) :
    ∃ u : M →* Multiplicative ℕ, B.locate u = (s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.onesVector (B.cone s).support) :=
  hB.2.2.2.2.2.2.2 s hs _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.onesVector_mem_lattice_inter_positive _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.onesVector_pos _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.atlasCones_finite (Bary : ∀ (M : Type u) [CommMonoid M], _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas M) (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.IsNaturalBarycentric Bary) (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidClass.{u})
    (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.HasFinitelyManyTypes T) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.conesOfType Bary T).Finite := by
  classical
  obtain ⟨L, hL⟩ := hT
  let S : CommMonCat.{u} → Set _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone := fun P =>
    if h : ∃ X : CommMonCat.{u}, T X ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsToricMonoid X ∧ Nonempty (X ≃* P) then (Bary h.choose).cone '' (Bary h.choose).charts
    else ∅
  have hS : ∀ P, (S P).Finite := by
    intro P
    by_cases h : ∃ X : CommMonCat.{u}, T X ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsToricMonoid X ∧ Nonempty (X ≃* P)
    · simp only [S, dif_pos h]
      exact ((hB.1 _ h.choose_spec.2.1).1.1).image _
    · simp only [S, dif_neg h]
      exact Set.finite_empty
  refine ((L.finite_toSet).biUnion fun P _ => hS P).subset ?_
  rintro c ⟨M, _, hTM, hM, s, hs, rfl⟩
  obtain ⟨P, hP, ⟨e1⟩⟩ := hL M hTM
  have h : ∃ X : CommMonCat.{u}, T X ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.IsToricMonoid X ∧ Nonempty (X ≃* P) := ⟨CommMonCat.of M, hTM, hM, ⟨e1⟩⟩
  refine Set.mem_biUnion (x := P) hP ?_
  simp only [S, dif_pos h]
  obtain ⟨hTX, hX, ⟨e2⟩⟩ := h.choose_spec
  obtain ⟨u, hu⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.exists_loc_eq_chart_onesVector (Bary M) (hB.1 M hM).1 s hs
  have hn := (hB.2.1 _ M hX hM (e2.trans e1.symm) u).2
  rw [hu] at hn
  exact ⟨_, ((hB.1 _ hX).1.2.2.2.2.2.1 _).1, hn.symm⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.face_mem_atlasCones (Bary : ∀ (M : Type u) [CommMonoid M], _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas M) (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.IsNaturalBarycentricAtlas Bary) (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidClass.{u}) :
    ∀ c ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.conesOfType Bary T, ∀ B ⊆ c.support, c.face B ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.conesOfType Bary T := by
  classical
  rintro c ⟨M, _, hTM, hM, s, hs, rfl⟩ B hBA
  have hOK := (hB.1 M hM).1.1
  have hcard := (hB.1 M hM).1.2 s hs
  have hsub := hOK.2.2.1 s hs
  let f : (s' : Finset (Submonoid M)) → s' ∈ s.powerset → Finset ℕ :=
    fun s' h => (hsub s' (Finset.mem_powerset.1 h)).2.choose
  have hf : ∀ s' (h : s' ∈ s.powerset), f s' h ⊆ ((Bary M).cone s).support ∧
      (Bary M).cone s' = ((Bary M).cone s).face (f s' h) ∧ ∀ m, Multiplicative.toAdd ((Bary M).evaluation s' m) =
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.restrict (f s' h) (Multiplicative.toAdd ((Bary M).evaluation s m)) :=
    fun s' h => (hsub s' (Finset.mem_powerset.1 h)).2.choose_spec
  have hinj : ∀ a₁ a₂ (h₁ : a₁ ∈ s.powerset) (h₂ : a₂ ∈ s.powerset), f a₁ h₁ = f a₂ h₂ → a₁ = a₂ := by
    intro a₁ a₂ h₁ h₂ he
    have hl : (Bary M).cone a₁ = (Bary M).cone a₂ := by rw [(hf a₁ h₁).2.1, (hf a₂ h₂).2.1, he]
    have hev : ∀ m, (Bary M).rationalEvaluation a₁ m = (Bary M).rationalEvaluation a₂ m := by
      intro m; funext j
      simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlas.rationalEvaluation, (hf a₁ h₁).2.2 m, (hf a₂ h₂).2.2 m, he]
    have ha₁ : a₁ ∈ (Bary M).charts := (hsub a₁ (Finset.mem_powerset.1 h₁)).1
    have ha₂ : a₂ ∈ (Bary M).charts := (hsub a₂ (Finset.mem_powerset.1 h₂)).1
    obtain ⟨u, hu⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.exists_loc_eq_chart_onesVector (Bary M) hOK a₁ ha₁
    have hloc := (hOK.2.2.2.2.2.1 u).2.2.2
    simp only [hu] at hloc
    have key := hOK.2.2.2.2.2.2.1 u a₂ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.onesVector ((Bary M).cone a₁).support) ha₂ (hl ▸ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.onesVector_mem_lattice_inter_positive _).2)
      (by rw [← hl]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.onesVector_pos _) (fun m => by rw [hloc m, hl, hev m])
    rw [hu] at key
    exact (Prod.mk.inj key).1
  obtain ⟨s', hs', hBeq⟩ := Finset.surj_on_of_inj_on_of_card_le f (fun a ha => Finset.mem_powerset.2 (hf a ha).1) hinj
    (by rw [Finset.card_powerset, Finset.card_powerset, hcard]) B (Finset.mem_powerset.2 hBA)
  exact ⟨M, inferInstance, hTM, hM, s', (hsub s' (Finset.mem_powerset.1 hs')).1, by rw [(hf s' hs').2.1, ← hBeq]⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.atlas_cones_finite_face_closed : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.AtlasConesFiniteFaceClosed.{u} := fun Bary hB T hT =>
  ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.atlasCones_finite Bary (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.barycentricNatural_of_naturalWithCardinality hB) T hT, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.forall_mem_atlasCones_valid Bary (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.barycentricNatural_of_naturalWithCardinality hB) T, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.face_mem_atlasCones Bary hB T⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BarycentricConeFiniteness.FaceClosedAtlases
