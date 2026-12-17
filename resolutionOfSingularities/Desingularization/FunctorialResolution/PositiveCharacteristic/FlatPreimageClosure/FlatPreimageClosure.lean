import Desingularization.FunctorialResolution.BlowupFlatPullback
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.FaithfulLocalMaps
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.PositiveCharacteristic.FlatPreimageClosure.FlatPreimageClosure
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.FlatPreimageClosure.exists_specializes_of_mem_closure_inter {T : Type*} [TopologicalSpace T] [TopologicalSpace.NoetherianSpace T]
    [QuasiSober T] {F U : Set T} (hF : IsClosed F) (hU : IsOpen U) {x : T} (hx : x ∈ closure (F ∩ U)) :
    ∃ a ∈ F ∩ U, a ⤳ x := by
  obtain ⟨S, hSf, hSc, hSi, hS⟩ := TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible hF
  have hcl : closure (F ∩ U) ⊆ ⋃ t ∈ {t ∈ S | (t ∩ U).Nonempty}, t := by
    apply closure_minimal
    · rintro a ⟨haF, haU⟩
      rw [hS] at haF
      obtain ⟨t, ht, hat⟩ := Set.mem_sUnion.mp haF
      exact Set.mem_biUnion (x := t) ⟨ht, a, hat, haU⟩ hat
    · exact (hSf.subset (Set.sep_subset _ _)).isClosed_biUnion fun t ht => hSc t ht.1
  obtain ⟨t, ⟨htS, htU⟩, hxt⟩ := Set.mem_iUnion₂.mp (hcl hx)
  obtain ⟨η, hη⟩ := QuasiSober.sober (hSi t htS) (hSc t htS)
  refine ⟨η, ⟨?_, (hη.mem_open_set_iff hU).mpr htU⟩, hη.specializes hxt⟩
  rw [hS]
  exact Set.mem_sUnion.mpr ⟨t, htS, hη.mem⟩

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.FlatPreimageClosure.preimage_closure_inter_open {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f] [TopologicalSpace.NoetherianSpace Y]
    {F U : Set Y} (hF : IsClosed F) (hU : IsOpen U) :
    f ⁻¹' closure (F ∩ U) = closure (f ⁻¹' (F ∩ U)) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨a, ha, hax⟩ := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.FlatPreimageClosure.exists_specializes_of_mem_closure_inter hF hU hx
    obtain ⟨x', hx'x, hfx'⟩ := Flat.generalizingMap f hax
    have hx' : x' ∈ f ⁻¹' (F ∩ U) := by
      show f x' ∈ F ∩ U
      rw [hfx']
      exact ha
    exact hx'x.mem_closed isClosed_closure (subset_closure hx')
  · exact closure_minimal (Set.preimage_mono subset_closure) (isClosed_closure.preimage f.continuous)

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.FlatPreimageClosure.isPullback_comp_mono {C : Type*} [Category C] {P A B Z W : C} {a : P ⟶ A} {b : P ⟶ B} {c : A ⟶ Z}
    {d : B ⟶ Z} (h : IsPullback a b c d) (m : Z ⟶ W) [Mono m] : IsPullback a b (c ≫ m) (d ≫ m) := by
  have w : CommSq a b (c ≫ m) (d ≫ m) := ⟨by rw [← Category.assoc, h.w, Category.assoc]⟩
  refine IsPullback.of_isLimit' w (PullbackCone.IsLimit.mk _
    (fun s => h.lift s.fst s.snd (by rw [← cancel_mono m, Category.assoc, Category.assoc]; exact s.condition))
    (fun s => h.lift_fst _ _ _) (fun s => h.lift_snd _ _ _) (fun s l h1 h2 => h.hom_ext ?_ ?_))
  · exact h1.trans (h.lift_fst _ _ _).symm
  · exact h2.trans (h.lift_snd _ _ _).symm

lemma _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.FlatPreimageClosure.isPullback_blowup_lift_of_flat {L L' B B' : Scheme.{u}} (β : L' ⟶ L) [Flat β]
    (J : L.IdealSheafData) (π : B ⟶ L) (hπ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π J) (π' : B' ⟶ L') (hπ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π' (J.comap β))
    (l : B' ⟶ B) (hl : l ≫ π = π' ≫ β) : IsPullback l π' π β := by
  have hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong (pullback.snd π β) (J.comap β) := _root_.Desingularization.FunctorialResolution.isBlowup_pullback_of_flat L L' B π J β hπ
  obtain ⟨ψ, hψ, -⟩ := hπ'.2 _ (pullback.snd π β) hP.1
  let φ : B' ⟶ pullback π β := pullback.lift l π' hl
  have hid : ψ ≫ φ = 𝟙 _ := by
    obtain ⟨_, -, hu⟩ := hP.2 _ (pullback.snd π β) hP.1
    have e1 : (ψ ≫ φ) ≫ pullback.snd π β = pullback.snd π β := by
      rw [Category.assoc, pullback.lift_snd, hψ]
    exact (hu _ e1).trans (hu _ (Category.id_comp _)).symm
  have hid' : φ ≫ ψ = 𝟙 _ := by
    obtain ⟨_, -, hu⟩ := hπ'.2 _ π' hπ'.1
    have e1 : (φ ≫ ψ) ≫ π' = π' := by rw [Category.assoc, hψ, pullback.lift_snd]
    exact (hu _ e1).trans (hu _ (Category.id_comp _)).symm
  have : IsIso φ := ⟨⟨ψ, hid', hid⟩⟩
  exact IsPullback.of_iso_pullback ⟨hl⟩ (asIso φ) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)

end

end Desingularization.FunctorialResolution.PositiveCharacteristic.FlatPreimageClosure.FlatPreimageClosure
