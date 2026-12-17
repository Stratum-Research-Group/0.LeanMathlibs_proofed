import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.SequenceConditions
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.IdealPrincipalization.MarkedOrderReduction.SequenceOfBlowupsPullback
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.ResolutionOfSingularities
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.PullbackTransitivity.PullbackTransitivity

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.PullbackTransitivity.exists_point_of_isPullback {P X Y Z : Scheme.{u}} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z}
    {g : Y ⟶ Z} (h : IsPullback fst snd f g) (x : X) (y : Y) (hxy : f.base x = g.base y) :
    ∃ p : P, fst.base p = x ∧ snd.base p = y := by
  obtain ⟨z, hz1, hz2⟩ := Scheme.Pullback.exists_preimage_pullback x y hxy
  refine ⟨h.isoPullback.inv.base z, ?_, ?_⟩
  · rw [← Scheme.Hom.comp_apply, IsPullback.isoPullback_inv_fst, hz1]
  · rw [← Scheme.Hom.comp_apply, IsPullback.isoPullback_inv_snd, hz2]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.PullbackTransitivity.comparison_of_isPullbackSeq {X X' : Scheme.{u}} {φ : X' ⟶ X} {s' : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups X'} {s : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups X}
    (h : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.IsPullbackBlowupSequence φ s' s) : Nonempty (_root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowupsPullback φ s' s) := by
  obtain ⟨r, e, h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨{
    idx := r
    map := fun j hj => (e j hj).hom ≫ pullback.snd φ (s.projectionToBase (r j))
    idx_length := h3
    idx_lt := h1
    idx_strictMono := fun j hj => h2 j (j + 1) hj (Nat.lt_succ_self j)
    isPullback := fun j hj => by
      refine (IsPullback.of_hasPullback φ (s.projectionToBase (r j))).flip.of_iso (e j hj).symm
        (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_ <;> simp [← h5 j hj]
    step := fun j hj => by
      have hs := h6 j hj (h2 j (j + 1) hj (Nat.lt_succ_self j)).le
      rw [← Category.assoc, hs, Category.assoc, Category.assoc, _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups.pullbackTransitionMap.eq_def]
      congr 1
      exact pullback.lift_snd _ _ _
    center_comap := fun j hj => h7 j hj
    center_ne_top := fun j hj htop => by
      obtain ⟨x, hx⟩ := (h4 (r j) (h1 j hj)).2 ⟨j, hj, rfl⟩
      have hy : (e j hj.le).inv.base x ∈ (s'.center j).support := by
        rw [h7 j hj, _root_.AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap, ← Scheme.Hom.comp_apply,
          Iso.inv_hom_id_assoc]
        rwa [_root_.AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap] at hx
      rw [htop, Scheme.IdealSheafData.support_top] at hy
      exact hy
    omitted := fun i hi hnot z hz x' hx => by
      obtain ⟨j, hj, hji⟩ := (h4 i hi).1 (by
        obtain ⟨p, hp1, hp2⟩ := Scheme.Pullback.exists_preimage_pullback x' z hx
        exact ⟨p, by rw [_root_.AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap, hp2]; exact hz⟩)
      exact hnot j hj hji
  }⟩

section

variable {X X' X'' : Scheme.{u}} {φ : X' ⟶ X} {ψ : X'' ⟶ X'}

private lemma down_self' {Y : Scheme.{u}} (s : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups Y) {a : ℕ} (h : a ≤ a) : s.transitionMap h = 𝟙 _ := by
  rw [_root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups.transitionMap.eq_def]
  exact s.tower.map_id _

private lemma down_trans' {Y : Scheme.{u}} (s : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups Y) {a b c : ℕ} (h₁ : a ≤ b) (h₂ : b ≤ c) :
    s.transitionMap (h₁.trans h₂) = s.transitionMap h₂ ≫ s.transitionMap h₁ := by
  rw [_root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups.transitionMap.eq_def, _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups.transitionMap.eq_def, _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups.transitionMap.eq_def, ← Functor.map_comp]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.PullbackTransitivity.index_le {s' : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups X'} {s : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups X} (c : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowupsPullback φ s' s) {j : ℕ}
    (hj : j ≤ s'.length) : c.idx j ≤ s.length := by
  rcases hj.lt_or_eq with h | rfl
  · exact (c.idx_lt j h).le
  · exact c.idx_length.le

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.PullbackTransitivity.index_lt_index {s' : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups X'} {s : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups X} (c : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowupsPullback φ s' s) :
    ∀ i j : ℕ, j ≤ s'.length → i < j → c.idx i < c.idx j := by
  intro i j hj hij
  induction j with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with h | rfl
    · exact (ih (by omega) h).trans (c.idx_strictMono k (by omega))
    · exact c.idx_strictMono i (by omega)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.PullbackTransitivity.index_monotone {s' : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups X'} {s : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups X} (c : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowupsPullback φ s' s) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ s'.length) : c.idx i ≤ c.idx j := by
  rcases hij.lt_or_eq with h | rfl
  · exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.PullbackTransitivity.index_lt_index c i j hj h).le
  · exact le_rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.PullbackTransitivity.comparison_comm {s' : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups X'} {s : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups X} (c : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowupsPullback φ s' s) {a b : ℕ}
    (hab : a ≤ b) (hb : b ≤ s'.length) :
    s'.transitionMap hab ≫ c.map a (hab.trans hb) = c.map b hb ≫ s.transitionMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.PullbackTransitivity.index_monotone c hab hb) := by
  revert hb
  induction b, hab using Nat.le_induction with
  | base =>
    intro hb
    rw [down_self', down_self']
    simp
  | succ b hab ih =>
    intro hb
    have hst : s'.transitionMap (Nat.le_succ b) ≫ c.map b (by omega) =
        c.map (b + 1) hb ≫ s.transitionMap (c.idx_strictMono b (by omega)).le := c.step b (by omega)
    rw [down_trans' s' hab (Nat.le_succ b), Category.assoc, ih (by omega), ← Category.assoc, hst,
      Category.assoc, ← down_trans']

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.PullbackTransitivity.comparisonComp {t : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups X''} {s' : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups X'} {s : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups X}
    (c₁ : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowupsPullback φ s' s) (c₂ : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowupsPullback ψ t s') :
    _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowupsPullback (ψ ≫ φ) t s where
  idx j := c₁.idx (c₂.idx j)
  map j hj := c₂.map j hj ≫ c₁.map (c₂.idx j) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.PullbackTransitivity.index_le c₂ hj)
  idx_length := by rw [c₂.idx_length, c₁.idx_length]
  idx_lt j hj := c₁.idx_lt _ (c₂.idx_lt j hj)
  idx_strictMono j hj := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.PullbackTransitivity.index_lt_index c₁ _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.PullbackTransitivity.index_le c₂ (Nat.succ_le_of_lt hj)) (c₂.idx_strictMono j hj)
  isPullback j hj := (c₂.isPullback j hj).paste_horiz (c₁.isPullback (c₂.idx j) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.PullbackTransitivity.index_le c₂ hj))
  step j hj := by
    rw [← Category.assoc, c₂.step j hj, Category.assoc,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.PullbackTransitivity.comparison_comm c₁ (le_of_lt (c₂.idx_strictMono j hj)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.PullbackTransitivity.index_le c₂ (Nat.succ_le_of_lt hj))]
    simp only [Category.assoc]
  center_comap j hj := by
    rw [c₂.center_comap j hj, c₁.center_comap (c₂.idx j) (c₂.idx_lt j hj),
      Scheme.IdealSheafData.comap_comp]
  center_ne_top := c₂.center_ne_top
  omitted i hi hnot z hz x hx := by
    rw [Scheme.Hom.comp_apply] at hx
    by_cases hk : ∃ k, k < s'.length ∧ c₁.idx k = i
    · obtain ⟨k, hk, rfl⟩ := hk
      obtain ⟨w, hw1, hw2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.PullbackTransitivity.exists_point_of_isPullback (c₁.isPullback k hk.le) z (ψ.base x) hx.symm
      have hw : w ∈ (s'.center k).support := by
        rw [c₁.center_comap k hk, _root_.AlgebraicGeometry.Scheme.IdealSheafData.mem_support_comap, hw1]
        exact hz
      exact c₂.omitted k hk (fun j hj hjk => hnot j hj (by rw [hjk])) w hw x hw2.symm
    · push Not at hk
      exact c₁.omitted i hi hk z hz (ψ.base x) hx

end

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.isPullbackSeq_transitive : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.IsPullbackSeqTransitive.{u} := by
  intro X X' X'' φ ψ s s' t h₁ h₂
  obtain ⟨c₁⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.PullbackTransitivity.comparison_of_isPullbackSeq h₁
  obtain ⟨c₂⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.PullbackTransitivity.comparison_of_isPullbackSeq h₂
  exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.PullbackTransitivity.comparisonComp c₁ c₂).isPullbackSequenceOfBlowups

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HironakaTheorem.PullbackTransitivity.PullbackTransitivity
