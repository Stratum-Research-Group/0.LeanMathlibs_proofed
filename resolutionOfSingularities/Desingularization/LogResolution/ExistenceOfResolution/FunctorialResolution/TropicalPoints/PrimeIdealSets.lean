import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichExponentModels
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeterminationConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.RegularStalksAndZeroLoci
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.PrimeIdealSets
open AlgebraicGeometry CategoryTheory Topology TopologicalSpace

universe u

section

section

section

variable {W : Scheme.{u}} {φ : W.IdealSheafData → ENNReal} (hφ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.IsTropicalHom φ)
include hφ

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.antitone_apply {A B : W.IdealSheafData} (h : A ≤ B) : φ B ≤ φ A := by
  have := hφ.1 A B
  rw [sup_eq_right.mpr h] at this
  rw [this]; exact min_le_left _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.apply_pow_succ_eq_top_iff (A : W.IdealSheafData) (n : ℕ) : φ (A ^ (n + 1)) = ⊤ ↔ φ A = ⊤ := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, hφ.2, ENNReal.add_eq_top, ih, or_self]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.apply_top_eq_zero {J : W.IdealSheafData} (hJ : φ J ≠ ⊤) : φ ⊤ = 0 := by
  have h1 : φ ⊤ ≠ ⊤ := ne_top_of_le_ne_top hJ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.antitone_apply hφ le_top)
  have h2 : φ ⊤ = φ ⊤ + φ ⊤ := by
    have := hφ.2 ⊤ ⊤
    rwa [← Scheme.IdealSheafData.one_eq_top, mul_one] at this
  by_contra hne
  have : φ ⊤ < φ ⊤ + φ ⊤ := ENNReal.lt_add_right h1 hne
  exact absurd h2 this.ne

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.mul_le_inf_idealSheaf {W : Scheme.{u}} (A B : W.IdealSheafData) : A * B ≤ A ⊓ B := by
  rw [Scheme.IdealSheafData.le_def]
  intro U
  rw [Scheme.IdealSheafData.ideal_mul, Scheme.IdealSheafData.ideal_inf]
  exact Ideal.mul_le_inf

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.exists_radical_pow_le {W : Scheme.{u}} [IsNoetherian W] (K : W.IdealSheafData) : ∃ n : ℕ, K.radical ^ (n + 1) ≤ K := by
  have hn : ∀ U : W.affineOpens, ∃ n : ℕ, (K.ideal U).radical ^ n ≤ K.ideal U := fun U => by
    have := IsLocallyNoetherian.component_noetherian (X := W) U
    exact Ideal.exists_radical_pow_le_of_fg _ (IsNoetherian.noetherian _)
  choose n hn using hn
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun U : W.affineOpens => ((U.1 : W.Opens) : Set W))
    (fun U => U.1.isOpen) (fun x _ => by
      obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
        W.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
      exact Set.mem_iUnion.mpr ⟨⟨U, hU⟩, hxU⟩)
  refine ⟨s.sup n, ?_⟩
  refine Scheme.IdealSheafData.le_of_iSup_eq_top (ι := s) (fun i => i.1) ?_ ?_
  · rw [eq_top_iff]
    intro x _
    obtain ⟨U, hU, hxU⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x))
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨U, hU⟩, hxU⟩
  · intro i
    rw [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply, Scheme.IdealSheafData.radical_ideal]
    exact (Ideal.pow_le_pow_right ((Finset.le_sup i.2).trans (Nat.le_succ _))).trans (hn i.1)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.apply_radical_eq_top_iff {W : Scheme.{u}} [IsNoetherian W] {φ : W.IdealSheafData → ENNReal} (hφ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.IsTropicalHom φ)
    (K : W.IdealSheafData) : φ K.radical = ⊤ ↔ φ K = ⊤ := by
  refine ⟨fun h => top_le_iff.mp (h ▸ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.antitone_apply hφ (Scheme.IdealSheafData.le_radical K)), fun h => ?_⟩
  obtain ⟨n, hn⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.exists_radical_pow_le K
  exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.apply_pow_succ_eq_top_iff hφ _ n).mp (top_le_iff.mp (h ▸ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.antitone_apply hφ hn))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.support_vanishingIdeal {W : Scheme.{u}} (Z : Closeds W) : (Scheme.IdealSheafData.vanishingIdeal Z).support = Z :=
  Closeds.ext (Scheme.IdealSheafData.coe_support_vanishingIdeal Z)

structure _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.IsPrimeIdealSet {W : Scheme.{u}} (S : Set W.IdealSheafData) : Prop where
  mem_of_le : ∀ {A B : W.IdealSheafData}, A ≤ B → B ∈ S → A ∈ S
  sup_mem : ∀ {A B : W.IdealSheafData}, A ∈ S → B ∈ S → A ⊔ B ∈ S
  mem_or_mem_of_mul_mem : ∀ {A B : W.IdealSheafData}, A * B ∈ S → A ∈ S ∨ B ∈ S
  radical_mem : ∀ {K : W.IdealSheafData}, K ∈ S → K.radical ∈ S
  bot_mem : (⊥ : W.IdealSheafData) ∈ S
  top_not_mem : (⊤ : W.IdealSheafData) ∉ S

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.supportSet {W : Scheme.{u}} (S : Set W.IdealSheafData) : Set (Closeds W) :=
  {Z | Scheme.IdealSheafData.vanishingIdeal Z ∈ S}

section

variable {W : Scheme.{u}} [IsNoetherian W] {S : Set W.IdealSheafData} (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.IsPrimeIdealSet S)
include hS

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.support_mem_supportSet {K : W.IdealSheafData} (hK : K ∈ S) : K.support ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.supportSet S := by
  show Scheme.IdealSheafData.vanishingIdeal K.support ∈ S
  rw [Scheme.IdealSheafData.vanishingIdeal_support]
  exact hS.radical_mem hK

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.inf_mem_supportSet {Z Z' : Closeds W} (h : Z ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.supportSet S) (h' : Z' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.supportSet S) : Z ⊓ Z' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.supportSet S := by
  have e : Z ⊓ Z' = (Scheme.IdealSheafData.vanishingIdeal Z ⊔ Scheme.IdealSheafData.vanishingIdeal Z').support := by
    rw [Scheme.IdealSheafData.support_sup, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.support_vanishingIdeal, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.support_vanishingIdeal]
  rw [e]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.support_mem_supportSet hS (hS.sup_mem h h')

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.exists_point_of_isPrimeIdealSet : ∃ w : W, ∀ K : W.IdealSheafData, K ∈ S ↔ w ∈ K.support := by
  have hWT : (⊤ : Closeds W) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.supportSet S := by
    show Scheme.IdealSheafData.vanishingIdeal ⊤ ∈ S
    rw [Scheme.IdealSheafData.vanishingIdeal_top, Scheme.nilradical]
    exact hS.radical_mem hS.bot_mem
  obtain ⟨Z0, hZ0, hmin⟩ := (wellFounded_lt (α := Closeds W)).has_min (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.supportSet S) ⟨⊤, hWT⟩
  have key : ∀ Z ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.supportSet S, Z ≤ Z0 → Z = Z0 := fun Z hZ hle => by
    by_contra hne
    exact hmin Z hZ (lt_of_le_of_ne hle hne)
  have hZ0' : Scheme.IdealSheafData.vanishingIdeal Z0 ∈ S := hZ0
  have hsub : ∀ K : W.IdealSheafData, K ∈ S → Z0 ≤ K.support := fun K hK => by
    have := key (Z0 ⊓ K.support) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.inf_mem_supportSet hS hZ0 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.support_mem_supportSet hS hK)) inf_le_left
    calc Z0 = Z0 ⊓ K.support := this.symm
      _ ≤ K.support := inf_le_right
  have hne : (Z0 : Set W).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have : Z0 = ⊥ := Closeds.ext (by rw [h]; rfl)
    rw [this, Scheme.IdealSheafData.vanishingIdeal_bot] at hZ0'
    exact hS.top_not_mem hZ0'
  have hirr : IsIrreducible (Z0 : Set W) := by
    refine ⟨hne, isPreirreducible_iff_isClosed_union_isClosed.mpr ?_⟩
    intro z1 z2 hz1 hz2 h12
    let C1 : Closeds W := Z0 ⊓ ⟨z1, hz1⟩
    let C2 : Closeds W := Z0 ⊓ ⟨z2, hz2⟩
    have hU : C1 ⊔ C2 = Z0 := by
      apply Closeds.ext
      ext x
      simp only [C1, C2, Closeds.coe_sup, Closeds.coe_inf, Closeds.coe_mk, Set.mem_union, Set.mem_inter_iff]
      constructor
      · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
      · intro hx
        rcases h12 hx with h | h
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hx, h⟩
    have hle : Scheme.IdealSheafData.vanishingIdeal C1 * Scheme.IdealSheafData.vanishingIdeal C2 ≤
        Scheme.IdealSheafData.vanishingIdeal Z0 := by
      rw [← hU, Scheme.IdealSheafData.vanishingIdeal_sup]
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.mul_le_inf_idealSheaf _ _
    rcases hS.mem_or_mem_of_mul_mem (hS.mem_of_le hle hZ0') with h | h
    · left
      have e := key C1 h inf_le_left
      intro x hx
      have hx' : x ∈ (C1 : Set W) := by rw [e]; exact hx
      exact hx'.2
    · right
      have e := key C2 h inf_le_left
      intro x hx
      have hx' : x ∈ (C2 : Set W) := by rw [e]; exact hx
      exact hx'.2
  have hw : closure {hirr.genericPoint} = (Z0 : Set W) := by
    have := hirr.isGenericPoint_genericPoint_closure
    rw [Z0.isClosed.closure_eq] at this
    exact this
  refine ⟨hirr.genericPoint, fun K => ⟨fun hK => ?_, fun hK => ?_⟩⟩
  · have : hirr.genericPoint ∈ (Z0 : Set W) := hw.subset (subset_closure (Set.mem_singleton _))
    exact hsub K hK this
  · have h1 : (Z0 : Set W) ⊆ K.support := by
      rw [← hw]
      exact closure_minimal (Set.singleton_subset_iff.mpr hK) K.support.isClosed
    have h2 := Scheme.IdealSheafData.vanishingIdeal_antimono (show Z0 ≤ K.support from h1)
    rw [Scheme.IdealSheafData.vanishingIdeal_support] at h2
    exact hS.mem_of_le (Scheme.IdealSheafData.le_radical K) (hS.mem_of_le h2 hZ0')

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.pow_succ_ne_zero_iff {W : Scheme.{u}} {φ : W.IdealSheafData → ENNReal} (hφ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.IsTropicalHom φ) (A : W.IdealSheafData) (n : ℕ) :
    φ (A ^ (n + 1)) ≠ 0 ↔ φ A ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, hφ.2, ne_eq, add_eq_zero, not_and_or, ← ne_eq, ← ne_eq, ih, or_self]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.isPrimeIdealSet_eq_top {W : Scheme.{u}} [IsNoetherian W] {φ : W.IdealSheafData → ENNReal} (hφ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.IsTropicalHom φ)
    (hbot : φ ⊥ = ⊤) (htop : φ ⊤ = 0) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.IsPrimeIdealSet {K : W.IdealSheafData | φ K = ⊤} where
  mem_of_le h hB := top_le_iff.mp (hB ▸ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.antitone_apply hφ h)
  sup_mem hA hB := by simp only [Set.mem_ofPred_eq] at *; rw [hφ.1, hA, hB, min_self]
  mem_or_mem_of_mul_mem h := by simp only [Set.mem_ofPred_eq] at *; rwa [hφ.2, ENNReal.add_eq_top] at h
  radical_mem h := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.apply_radical_eq_top_iff hφ _).mpr h
  bot_mem := hbot
  top_not_mem := by simp only [Set.mem_ofPred_eq, htop]; exact ENNReal.zero_ne_top

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.isPrimeIdealSet_ne_zero {W : Scheme.{u}} [IsNoetherian W] {φ : W.IdealSheafData → ENNReal} (hφ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.IsTropicalHom φ)
    (hbot : φ ⊥ ≠ 0) (htop : φ ⊤ = 0) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.IsPrimeIdealSet {K : W.IdealSheafData | φ K ≠ 0} where
  mem_of_le h hB := fun h0 => hB (le_antisymm (h0 ▸ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.antitone_apply hφ h) zero_le)
  sup_mem hA hB := by
    simp only [Set.mem_ofPred_eq] at *
    rw [hφ.1]
    exact (lt_min (pos_iff_ne_zero.mpr hA) (pos_iff_ne_zero.mpr hB)).ne'
  mem_or_mem_of_mul_mem h := by
    simp only [Set.mem_ofPred_eq] at *
    rw [hφ.2, ne_eq, add_eq_zero, not_and_or] at h
    exact h
  radical_mem {K} h := by
    obtain ⟨n, hn⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.exists_radical_pow_le K
    have : φ (K.radical ^ (n + 1)) ≠ 0 := fun h0 => h (le_antisymm (h0 ▸ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.antitone_apply hφ hn) zero_le)
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.pow_succ_ne_zero_iff hφ _ n).mp this
  bot_mem := hbot
  top_not_mem := by simp [htop]

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.isNoetherian_of_isModelMap {p : ℕ} [Fact p.Prime] (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) {W : Scheme.{u}} (ρ : W ⟶ E.EE)
    (hρ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ExponentModels.IsProperModelMap E ρ) : IsNoetherian W := by
  have : IsNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) :=
    IsLocalization.isNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intPrimeToSubmonoid.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm)
  have : IsLocallyNoetherian W := by
    have := E.lft
    have := hρ.1
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.isLocallyNoetherian_of_locallyOfFiniteType_noetherian (ρ ≫ E.s)
  have : CompactSpace W := by
    have := E.qc
    have := hρ.1
    have : CompactSpace E.EE := QuasiCompact.compactSpace_of_compactSpace E.s
    exact QuasiCompact.compactSpace_of_compactSpace ρ
  exact ⟨⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.tropical_point_exists (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPointExists.{u} p := by
  intro E W ρ hρ φ hφ hT hbot
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.isNoetherian_of_isModelMap E ρ hρ
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.exists_point_of_isPrimeIdealSet (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.isPrimeIdealSet_eq_top hφ hbot (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.apply_top_eq_zero hφ hT))

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.PrimeIdealSets
