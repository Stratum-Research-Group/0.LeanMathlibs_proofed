import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.CompositeCenters
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FlatBaseChangeSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.ResolutionOfSingularities
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.CompositeCenterPullbacks
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.map_eq_ker_subschemeι {Z X : Scheme.{u}} (B : Z.IdealSheafData) (f : Z ⟶ X) :
    B.map f = Scheme.Hom.ker (B.subschemeι ≫ f) := by
  rw [← Scheme.IdealSheafData.map_ker, Scheme.IdealSheafData.ker_subschemeι]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.compositeCenter_succ {X : Scheme.{u}} (s : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups X) (d : ℕ → ℕ) (n : ℕ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.compositeCenter s d (n + 1) = (((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.compositeCenter s d n).comap (s.projectionToBase n)) ^ d n * s.center n).map (s.projectionToBase n) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.compositeCenter.eq_2, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.map_eq_ker_subschemeι (((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.compositeCenter s d n).comap (s.projectionToBase n)) ^ d n * s.center n) (s.projectionToBase n)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.map_comap_eq_comap_map_of_isPullback (hK : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.KerFlatBaseChangeOfQcqs.{u}) {P Z X X' : Scheme.{u}} (q : P ⟶ Z) (p : P ⟶ X')
    (f : Z ⟶ X) (φ : X' ⟶ X) [Flat φ] [QuasiCompact f] [QuasiSeparated f] (h : IsPullback q p f φ)
    (B : Z.IdealSheafData) : (B.map f).comap φ = (B.comap q).map p := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.map_eq_ker_subschemeι, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.map_eq_ker_subschemeι, hK _ _ _ (B.subschemeι ≫ f) φ]
  have hP : IsPullback (pullback.snd q B.subschemeι) (pullback.fst q B.subschemeι ≫ p)
      (B.subschemeι ≫ f) φ := (IsPullback.of_hasPullback q B.subschemeι).flip.paste_vert h
  rw [← Scheme.IdealSheafData.comapIso_hom_fst B q, Category.assoc, Scheme.Hom.ker_comp_of_isIso,
    ← hP.isoPullback_hom_snd, Scheme.Hom.ker_comp_of_isIso]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.compositeCenterStep_comap_of_flat (hK : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.KerFlatBaseChangeOfQcqs.{u}) {X X' Y Y' : Scheme.{u}} (φ : X' ⟶ X) [Flat φ] (f : Y ⟶ X)
    [QuasiCompact f] [QuasiSeparated f] (e : Y' ≅ pullback φ f) (A : X.IdealSheafData)
    (C : Y.IdealSheafData) (k : ℕ) :
    (((A.comap φ).comap (e.hom ≫ pullback.fst φ f)) ^ k * C.comap (e.hom ≫ pullback.snd φ f)).map
        (e.hom ≫ pullback.fst φ f) = (((A.comap f) ^ k * C).map f).comap φ := by
  have hsq : IsPullback (e.hom ≫ pullback.snd φ f) (e.hom ≫ pullback.fst φ f) f φ :=
    (IsPullback.of_iso_pullback ⟨by simp [pullback.condition]⟩ e rfl rfl).flip
  have key : (A.comap φ).comap (e.hom ≫ pullback.fst φ f) = (A.comap f).comap (e.hom ≫ pullback.snd φ f) := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, Category.assoc,
      Category.assoc, pullback.condition]
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.map_comap_eq_comap_map_of_isPullback hK _ _ f φ hsq, _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul,
    _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow, key]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.eq_id_of_strictMono_of_surjective {L L' : ℕ} (r : ℕ → ℕ) (hlt : ∀ i, i < L' → r i < L)
    (hmono : ∀ i j, j ≤ L' → i < j → r i < r j) (htop : r L' = L)
    (hhit : ∀ i, i < L → ∃ j, j < L' ∧ r j = i) : L' = L ∧ ∀ i ≤ L', r i = i := by
  have hlow : ∀ i, i < L' → r i = i := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      have hge : i ≤ r i := by
        rcases Nat.eq_zero_or_pos i with h0 | hpos
        · omega
        · have h1 := ih (i - 1) (by omega) (by omega)
          have h2 := hmono (i - 1) i hi.le (by omega)
          omega
      by_contra hne
      have hgt : i < r i := lt_of_le_of_ne hge (Ne.symm hne)
      obtain ⟨j, hj, hrj⟩ := hhit i (lt_trans hgt (hlt i hi))
      rcases lt_trichotomy j i with hji | rfl | hji
      · have := ih j hji (by omega); omega
      · exact hne hrj
      · have := hmono i j hj.le hji; omega
  have hLL : L' = L := by
    rcases Nat.eq_zero_or_pos L' with h0 | hpos
    · subst h0
      rcases Nat.eq_zero_or_pos L with hL | hL
      · exact hL.symm
      · obtain ⟨j, hj, -⟩ := hhit 0 hL; omega
    · have h1 := hlow (L' - 1) (by omega)
      have h2 := hmono (L' - 1) L' le_rfl (by omega)
      by_contra hne
      obtain ⟨j, hj, hrj⟩ := hhit L' (by omega)
      have := hlow j hj; omega
  refine ⟨hLL, fun i hi => ?_⟩
  rcases Nat.lt_or_eq_of_le hi with hi | rfl
  · exact hlow i hi
  · omega

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.compositeCenter_comap_of_isPullbackSeq (hK : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.KerFlatBaseChangeOfQcqs.{u}) {X X' : Scheme.{u}} (φ : X' ⟶ X) [Flat φ]
    (s' : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups X') (s : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups X) (hP : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.IsPullbackBlowupSequence φ s' s)
    (hne : ∀ i < s.length, ∃ x, x ∈ ((s.center i).comap (pullback.snd φ (s.projectionToBase i))).support)
    (hqc : ∀ n < s.length, QuasiCompact (s.projectionToBase n) ∧ QuasiSeparated (s.projectionToBase n)) (d : ℕ → ℕ) :
    s'.length = s.length ∧ ∀ n ≤ s'.length, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.compositeCenter s' d n = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.compositeCenter s d n).comap φ := by
  obtain ⟨r, e, hlt, hmono, htop, hiff, hfst, -, hcen⟩ := hP
  obtain ⟨hL, hr⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.eq_id_of_strictMono_of_surjective r hlt hmono htop (fun i hi => (hiff i hi).1 (hne i hi))
  refine ⟨hL, fun n => ?_⟩
  induction n with
  | zero => intro _; exact (Scheme.IdealSheafData.comap_top φ).symm
  | succ n ih =>
    intro hn
    have hn' : n < s'.length := by omega
    have hrn : r n = n := hr n hn'.le
    obtain ⟨hq1, hq2⟩ := hqc (r n) (by omega)
    have hst := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.compositeCenterStep_comap_of_flat hK φ (s.projectionToBase (r n)) (e n hn'.le) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.compositeCenter s d n) (s.center (r n)) (d n)
    rw [hfst n hn'.le, ← hcen n hn'] at hst
    rw [hrn] at hst
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.compositeCenter_succ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.compositeCenter_succ, ih hn'.le]
    exact hst

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.CompositeCenterPullbacks
