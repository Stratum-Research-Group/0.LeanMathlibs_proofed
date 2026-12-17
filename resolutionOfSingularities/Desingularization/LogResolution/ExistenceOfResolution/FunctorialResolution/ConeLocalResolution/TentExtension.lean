import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.CellularExtension
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.CompatibleResolution
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.PositiveSpans
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.BarycentricAtlases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.TentExtension
section

open scoped Classical

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.cellular_piecewise_linear_zero_of_empty (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone) (hA : c.support = ∅) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.IsCellularPiecewiseLinear c (fun _ => 0) := by
  have hPos : ∀ t, t ∈ c.positiveOrthant ↔ t = 0 := by
    intro t
    constructor
    · intro ht; funext j; exact ht.1 j (by simp [hA])
    · rintro rfl; exact ⟨fun _ _ => rfl, fun _ => le_refl _⟩
  refine ⟨fun _ _ => le_refl _, {0}, Finset.singleton_nonempty _, fun t _ => by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm, hA], fun l _ => ?_⟩
  refine ⟨∅, ⟨by simp [hA], by simp, linearIndependent_empty_type⟩, ?_, ?_⟩
  · ext t
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨ht, _⟩
      exact ⟨fun _ => 0, by simp, by rw [(hPos t).mp ht]; simp⟩
    · rintro ⟨a, _, rfl⟩
      exact ⟨(hPos _).mpr (by simp), by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm, hA]⟩
  · rintro R' _ ⟨k, hk, _⟩
    simp [hA] at hk

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.tent_extension : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.TentExtension := by
  intro c hc ψ hres hcomp
  rcases Finset.eq_empty_or_nonempty c.support with hA | hA
  · exact ⟨fun _ => 0, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.cellular_piecewise_linear_zero_of_empty c hA, fun B hB => absurd (hA ▸ hB) (Finset.not_ssubset_empty B)⟩
  set bd : (ℕ → ℚ) → ℚ := fun t => ψ (c.face (c.support.filter (fun j => t j ≠ 0))) t with hbd
  have hsuppF : ∀ t ∈ c.positiveOrthant, ∀ i ∉ c.support.filter (fun j => t j ≠ 0), t i = 0 := by
    intro t ht i hi
    by_cases hiA : i ∈ c.support
    · by_contra hne; exact hi (Finset.mem_filter.mpr ⟨hiA, hne⟩)
    · exact ht.1 i hiA
  have hfiltB : ∀ t : ℕ → ℚ, ∀ B : Finset ℕ, (∀ j ∉ B, t j = 0) → c.support.filter (fun j => t j ≠ 0) ⊆ B := by
    intro t B hB i hi
    by_contra hiB
    exact (Finset.mem_filter.mp hi).2 (hB i hiB)
  have hbdB : ∀ B ⊂ c.support, ∀ t ∈ c.positiveOrthant, (∀ j ∉ B, t j = 0) → bd t = ψ (c.face B) t := fun B hB t ht hs =>
    (hcomp B hB _ (hfiltB t B hs) t ht (hsuppF t ht)).symm
  have hsuppj : ∀ j ∈ c.support, ∀ b ∈ c.positiveOrthant, b j = 0 → ∀ i ∉ c.support.erase j, b i = 0 := by
    intro j _ b hb hbj i hi
    by_cases hij : i = j
    · rw [hij]; exact hbj
    · exact hb.1 i (fun h => hi (Finset.mem_erase.mpr ⟨hij, h⟩))
  have hbdj : ∀ j ∈ c.support, ∀ b ∈ c.positiveOrthant, b j = 0 → bd b = ψ (c.face (c.support.erase j)) b := fun j hj b hb hbj =>
    hbdB _ (Finset.erase_ssubset hj) b hb (hsuppj j hj b hb hbj)
  have hbP : ∀ j ∈ c.support, ∀ b ∈ c.positiveOrthant, b j = 0 → b ∈ (c.face (c.support.erase j)).positiveOrthant := fun j hj b hb hbj =>
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.mem_face_positive_iff c (Finset.erase_subset j c.support) b).mpr ⟨hb, hsuppj j hj b hb hbj⟩
  have hR1 : ∀ j ∈ c.support, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.IsUnimodularPiecewiseLinear (c.face (c.support.erase j)) (ψ (c.face (c.support.erase j))) :=
    fun j hj => hres _ (Finset.erase_ssubset hj)
  have hdata : ∀ j ∈ c.support, ∃ F : Finset (ℕ → ℚ), F.Nonempty ∧
      (∀ t ∈ (c.face (c.support.erase j)).positiveOrthant, ∀ l ∈ F, ψ (c.face (c.support.erase j)) t ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm (c.support.erase j) l t) ∧
      (∀ t ∈ (c.face (c.support.erase j)).positiveOrthant, ∃ l ∈ F, ψ (c.face (c.support.erase j)) t = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm (c.support.erase j) l t) ∧
      ∀ l ∈ F, ∃ R, (c.face (c.support.erase j)).IsUnimodularBasis R ∧
        {t | t ∈ (c.face (c.support.erase j)).positiveOrthant ∧ ψ (c.face (c.support.erase j)) t = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm (c.support.erase j) l t} = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.positiveSpan R := by
    intro j hj
    obtain ⟨_, F, hF, hmin, hdom⟩ := hR1 j hj
    refine ⟨F, hF, fun t ht l hl => ?_, fun t ht => ?_, hdom⟩
    · rw [hmin t ht]; exact Finset.inf'_le _ hl
    · obtain ⟨l, hl, e⟩ := Finset.exists_mem_eq_inf' hF (fun l => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LatticeCone.linearForm (c.support.erase j) l t)
      exact ⟨l, hl, (hmin t ht).trans e⟩
  choose! F hFne hle hex hdom using hdata
  choose! R hRU hRd using hdom
  obtain ⟨g, hg, hgb⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.exists_cellular_extension_of_boundary (bd := bd) (F := F) (R := R) hA hFne
    (fun b hb ⟨j, hj, hbj⟩ => by rw [hbdj j hj b hb hbj]; exact (hR1 j hj).1 b (hbP j hj b hb hbj))
    (fun j hj l hl b hb hbj => by rw [hbdj j hj b hb hbj]; exact hle j hj b (hbP j hj b hb hbj) l hl)
    (fun j hj b hb hbj => by rw [hbdj j hj b hb hbj]; exact hex j hj b (hbP j hj b hb hbj))
    (fun j hj l hl b hb hbj => by
      rw [hbdj j hj b hb hbj, ← hRd j hj l hl]
      exact ⟨fun h => ⟨hbP j hj b hb hbj, h⟩, fun h => h.2⟩)
    hRU
  refine ⟨g, hg, fun B hB t ht hs => ?_⟩
  obtain ⟨k, hkA, hkB⟩ := Finset.exists_of_ssubset hB
  rw [hgb t ht ⟨k, hkA, hs k hkB⟩]
  exact hbdB B hB t ht hs

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.local_resolution_of_interior_refinement (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.InteriorUnimodularRefinement) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.BarycentricFans.LocalResolutionExists := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.local_resolution_of_tent_and_refinement _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.tent_extension hI

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ConeLocalResolution.TentExtension
