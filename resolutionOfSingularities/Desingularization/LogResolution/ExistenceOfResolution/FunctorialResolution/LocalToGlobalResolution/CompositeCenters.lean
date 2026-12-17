import Desingularization.HironakaResolution.Blowup.BlowupIsoOffCenter
import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.HironakaResolution.Schemes.AffineOpens
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CompositeBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FlatBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.ResolutionOfSingularities
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.CompositeCenters
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

section

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.compositeCenter {X : Scheme.{u}} (s : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups X) (d : ℕ → ℕ) : ℕ → X.IdealSheafData
  | 0 => ⊤
  | n + 1 => Scheme.Hom.ker
      ((((compositeCenter s d n).comap (s.projectionToBase n)) ^ d n * s.center n).subschemeι ≫ s.projectionToBase n)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.compositeCenter_congr {X : Scheme.{u}} (s : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups X) {d d' : ℕ → ℕ} :
    ∀ n, (∀ m < n, d m = d' m) → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.compositeCenter s d n = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.compositeCenter s d' n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.compositeCenter]
    rw [compositeCenter_congr s n (fun m hm => h m (by omega)), h n (by omega)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.isBlowup_top_of_isIso {X X' : Scheme.{u}} (f : X' ⟶ X) [IsIso f] :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong f (⊤ : X.IdealSheafData) := by
  refine ⟨?_, fun W g _ => ⟨g ≫ inv f, by simp, fun h hh => by rw [← hh]; simp⟩⟩
  rw [Scheme.IdealSheafData.comap_top]
  intro x
  obtain ⟨U, hU⟩ := _root_.AlgebraicGeometry.Scheme.exists_affineOpens_mem x
  exact ⟨U, 1, hU, Submonoid.one_mem _, by simp⟩

instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.isIso_structMap_zero {X : Scheme.{u}} (s : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups X) :
    IsIso (s.projectionToBase 0) := by
  unfold _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups.projectionToBase _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups.transitionMap
  have : IsIso (homOfLE (Nat.zero_le 0)).op :=
    ⟨⟨(homOfLE (Nat.zero_le 0)).op, Quiver.Hom.unop_inj (Subsingleton.elim _ _),
      Quiver.Hom.unop_inj (Subsingleton.elim _ _)⟩⟩
  infer_instance

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.structMap_succ_eq_comp {X : Scheme.{u}} (s : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups X) (n : ℕ) :
    s.transitionMapSucc n ≫ s.projectionToBase n = s.projectionToBase (n + 1) :=
  s.transitionMap_comp_projectionToBase (Nat.le_succ n)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.support_compositeCenter_succ_subset {X : Scheme.{u}} [IsLocallyNoetherian X] (s : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups X)
    (d : ℕ → ℕ) (n : ℕ) (S : Set X) (hSc : IsClosed S) (hbl : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong (s.projectionToBase n) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.compositeCenter s d n))
    (hK : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.compositeCenter s d n).support : Set X) ⊆ S)
    (hC : ∀ x ∈ (s.center n).support, (s.projectionToBase n).base x ∈ S) :
    ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.compositeCenter s d (n + 1)).support : Set X) ⊆ S := by
  have hbl' : _root_.Desingularization.Blowup.IsBlowupAlongIdealSheaf (s.projectionToBase n) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.compositeCenter s d n) := hbl
  haveI := _root_.Desingularization.Blowup.quasiCompact_of_isBlowupAlongIdealSheaf hbl'
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.compositeCenter]
  rw [Scheme.Hom.support_ker]
  refine closure_minimal (Set.range_subset_iff.2 fun z => ?_) hSc
  rw [Scheme.Hom.comp_apply]
  have hz : (((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.compositeCenter s d n).comap (s.projectionToBase n)) ^ d n * s.center n).subschemeι z ∈
      ((((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.compositeCenter s d n).comap (s.projectionToBase n)) ^ d n * s.center n).support : Set (s.schemeAt n)) := by
    rw [← Scheme.IdealSheafData.range_subschemeι]; exact ⟨z, rfl⟩
  rw [Scheme.IdealSheafData.support_mul] at hz
  rcases hz with hz | hz
  · have hA : (((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.compositeCenter s d n).comap (s.projectionToBase n)) ^ d n).support ≤
        ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.compositeCenter s d n).comap (s.projectionToBase n)).support := by
      cases h : d n with
      | zero => simp [Scheme.IdealSheafData.support_top]
      | succ k => rw [Scheme.IdealSheafData.support_pow_succ]
    have := hA hz
    simp only [Scheme.IdealSheafData.support_comap] at this
    exact hK this
  · exact hC _ hz

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.exists_isBlowup_compositeCenter (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CompositeOfBlowupsIsBlowup.{u}) {X : Scheme.{u}} [IsNoetherian X] (hred : IsReduced X)
    (s : _root_.Desingularization.LogResolution.CharZeroEmbeddedResolution.SequenceOfBlowups X) (S : Set X) (hS : IsNowhereDense S) (hSc : IsClosed S)
    (hC : s.CentersLieOver S)
    (hCnd : ∀ i < s.length, IsNowhereDense ((s.center i).support : Set (s.schemeAt i))) :
    ∀ n ≤ s.length, ∃ d : ℕ → ℕ, ∀ m ≤ n,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong (s.projectionToBase m) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.compositeCenter s d m) ∧ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.compositeCenter s d m).support : Set X) ⊆ S := by
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨fun _ => 0, fun m hm => ?_⟩
    obtain rfl : m = 0 := by omega
    exact ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.isBlowup_top_of_isIso _, by simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.compositeCenter, Scheme.IdealSheafData.support_top]⟩
  | succ n ih =>
    intro hn
    obtain ⟨d, hd⟩ := ih (by omega)
    obtain ⟨hbl, hsupp⟩ := hd n le_rfl
    obtain ⟨d₀, hd₀⟩ := hB X (s.schemeAt n) (s.schemeAt (n + 1)) (s.projectionToBase n) (s.transitionMapSucc n) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.compositeCenter s d n)
      (s.center n) hred (hS.mono hsupp) (hCnd n (by omega)) hbl (s.isBlowup n (by omega))
    let d' : ℕ → ℕ := fun m => if m = n then d₀ else d m
    have hKn : ∀ m ≤ n, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.compositeCenter s d' m = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.compositeCenter s d m := fun m hm =>
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.compositeCenter_congr s m (fun k hk => by simp only [d']; rw [if_neg (by omega)])
    refine ⟨d', fun m hm => ?_⟩
    rcases Nat.lt_or_eq_of_le hm with hm | rfl
    · rw [hKn m (by omega)]; exact hd m (by omega)
    · have hK1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.compositeCenter s d' (n + 1) = Scheme.Hom.ker
          ((((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.compositeCenter s d n).comap (s.projectionToBase n)) ^ d₀ * s.center n).subschemeι ≫ s.projectionToBase n) := by
        simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.compositeCenter]; rw [hKn n le_rfl]; simp only [d']; rw [if_pos rfl]
      have hbl1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong (s.projectionToBase (n + 1)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.compositeCenter s d' (n + 1)) := by
        rw [hK1, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.structMap_succ_eq_comp]; exact hd₀ d₀ le_rfl
      refine ⟨hbl1, ?_⟩
      have hbln : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong (s.projectionToBase n) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.compositeCenter s d' n) := by rw [hKn n le_rfl]; exact hbl
      refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.support_compositeCenter_succ_subset s d' n S hSc hbln (by rw [hKn n le_rfl]; exact hsupp) ?_
      exact fun x hx => hC n (by omega) x hx

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalToGlobalResolution.CompositeCenters
