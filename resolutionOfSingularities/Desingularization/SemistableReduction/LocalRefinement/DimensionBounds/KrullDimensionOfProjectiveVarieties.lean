import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.ProjectiveResolution.ProjectiveResolutionPrimeChar
import Desingularization.StatementDefinitionsSupplement
import Desingularization.Statements
open AlgebraicGeometry CategoryTheory Topology TopologicalSpace

universe u
namespace Desingularization.SemistableReduction.LocalRefinement
namespace DimensionBounds

attribute [local instance] MvPolynomial.gradedAlgebra

theorem topologicalKrullDim_le_of_forall_exists_isOpen {X : Type*} [TopologicalSpace X] (n : ℕ)
    (h : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ topologicalKrullDim U ≤ (n : WithBot ℕ∞)) :
    topologicalKrullDim X ≤ (n : WithBot ℕ∞) := by
  show Order.krullDim (TopologicalSpace.IrreducibleCloseds X) ≤ _
  refine iSup_le fun p => ?_
  obtain ⟨x, hx⟩ := (p 0).isIrreducible.nonempty
  obtain ⟨U, hU, hxU, hdim⟩ := h x
  have hmem : ∀ i, x ∈ (p i : Set X) := fun i => (p.monotone (Fin.zero_le i)) hx
  let g : Fin (p.length + 1) → TopologicalSpace.IrreducibleCloseds U := fun i =>
    ⟨Subtype.val ⁻¹' (p i : Set X),
      (p i).isIrreducible.preimage hU.isOpenEmbedding_subtypeVal ⟨x, hmem i, by simpa using hxU⟩,
      (p i).isClosed.preimage continuous_subtype_val⟩
  have hg : ∀ i : Fin p.length, g i.castSucc < g i.succ := by
    intro i
    have hlt : p i.castSucc < p i.succ := p.step i
    refine lt_of_le_of_ne (fun y hy => hlt.le hy) (fun heq => ?_)
    have hcl : (p i.succ : Set X) ⊆ closure ((p i.succ : Set X) ∩ U) :=
      subset_closure_inter_of_isPreirreducible_of_isOpen (p i.succ).isIrreducible.2 hU
        ⟨x, hmem _, hxU⟩
    have hsub : (p i.succ : Set X) ∩ U ⊆ (p i.castSucc : Set X) := by
      rintro y ⟨hy1, hy2⟩
      have hy : (⟨y, hy2⟩ : U) ∈ g i.succ := hy1
      rw [← heq] at hy
      exact hy
    have hle : p i.succ ≤ p i.castSucc := fun z hz =>
      closure_minimal hsub (p i.castSucc).isClosed (hcl hz)
    exact hlt.ne (le_antisymm hlt.le hle)
  have hq := Order.LTSeries.length_le_krullDim (⟨p.length, g, hg⟩ : LTSeries (TopologicalSpace.IrreducibleCloseds U))
  exact hq.trans hdim

theorem exists_ringKrullDim_le_of_finiteType (k : Type u) [Field k] (A : Type u) [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] : ∃ m : ℕ, ringKrullDim A ≤ (m : WithBot ℕ∞) := by
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp ‹Algebra.FiniteType k A›
  refine ⟨n, ?_⟩
  calc ringKrullDim A ≤ ringKrullDim (MvPolynomial (Fin n) k) :=
        ringKrullDim_le_of_surjective (f : MvPolynomial (Fin n) k →+* A) hf
    _ = (n : WithBot ℕ∞) := by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field,
        ENat.card_eq_coe_fintype_card, Fintype.card_fin, zero_add, WithBot.coe_natCast]

section
variable {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (CommRingCat.of k))

noncomputable def baseFieldToSections (U : X.Opens) : k →+* Γ(X, U) :=
  (s.appLE ⊤ U (by simp)).hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom

lemma baseFieldToSections_finiteType [LocallyOfFiniteType s] {U : X.Opens} (hU : IsAffineOpen U) :
    (Desingularization.SemistableReduction.LocalRefinement.DimensionBounds.baseFieldToSections s U).FiniteType := by
  refine RingHom.FiniteType.comp ?_ ?_
  · exact HasRingHomProperty.appLE @LocallyOfFiniteType s ‹_› ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ _
  · exact RingHom.FiniteType.of_surjective _
      (fun y => ⟨(Scheme.ΓSpecIso (CommRingCat.of k)).hom y, by simp⟩)

theorem exists_isOpen_mem_topologicalKrullDim_le [LocallyOfFiniteType s] (x : X) :
    ∃ (U : Set X) (m : ℕ), IsOpen U ∧ x ∈ U ∧ topologicalKrullDim U ≤ (m : WithBot ℕ∞) := by
  obtain ⟨V, hV, hxV, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) (by simp)
  letI := (baseFieldToSections s V).toAlgebra
  haveI : Algebra.FiniteType k Γ(X, V) := baseFieldToSections_finiteType s hV
  obtain ⟨m, hm⟩ := exists_ringKrullDim_le_of_finiteType k Γ(X, V)
  refine ⟨V, m, V.isOpen, hxV, ?_⟩
  calc topologicalKrullDim (V : Set X) = topologicalKrullDim (Spec Γ(X, V)) :=
        IsHomeomorph.topologicalKrullDim_eq _ (Scheme.homeoOfIso hV.isoSpec).isHomeomorph
    _ = ringKrullDim Γ(X, V) := PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _
    _ ≤ m := hm

theorem exists_topologicalKrullDim_le [LocallyOfFiniteType s] [QuasiCompact s] :
    ∃ n : ℕ, topologicalKrullDim X ≤ (n : WithBot ℕ∞) := by
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
  choose U m hU hxU hdim using exists_isOpen_mem_topologicalKrullDim_le s
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover U (fun x => (hU x).mem_nhds (hxU x))
  refine ⟨t.sup m, topologicalKrullDim_le_of_forall_exists_isOpen _ fun x => ?_⟩
  have hx : x ∈ ⋃ y ∈ t, U y := by rw [ht]; trivial
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp hx
  exact ⟨U y, hU y, hxy, (hdim y).trans (by exact_mod_cast Finset.le_sup (f := m) hy)⟩
end

section
variable (k : Type u) [Field k] (N : ℕ)

noncomputable def projectiveToPrimeSpectrum (y : ProjectiveSpectrum (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k)) :
    PrimeSpectrum (MvPolynomial (Fin (N + 1)) k) :=
  ⟨y.asHomogeneousIdeal.toIdeal, y.isPrime⟩

theorem isInducing_projectiveToPrimeSpectrum : IsInducing (Desingularization.SemistableReduction.LocalRefinement.DimensionBounds.projectiveToPrimeSpectrum k N) := by
  refine ⟨TopologicalSpace.ext_isClosed fun Z => ?_⟩
  rw [isClosed_induced_iff, ProjectiveSpectrum.isClosed_iff_zeroLocus]
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨PrimeSpectrum.zeroLocus s, (PrimeSpectrum.isClosed_iff_zeroLocus _).mpr ⟨s, rfl⟩,
      Set.ext fun y => Iff.rfl⟩
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨s, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus _).mp ht
    exact ⟨s, Set.ext fun y => Iff.rfl⟩

theorem topologicalKrullDim_projectiveSpace_le :
    topologicalKrullDim (Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k)) ≤
      ((N + 1 : ℕ) : WithBot ℕ∞) := by
  have h1 : topologicalKrullDim (Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k)) ≤
      topologicalKrullDim (PrimeSpectrum (MvPolynomial (Fin (N + 1)) k)) :=
    (isInducing_projectiveToPrimeSpectrum k N).topologicalKrullDim_le
  refine h1.trans (le_of_eq ?_)
  rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _, MvPolynomial.ringKrullDim_of_isNoetherianRing,
    ringKrullDim_eq_zero_of_field, ENat.card_eq_coe_fintype_card, Fintype.card_fin, zero_add, WithBot.coe_natCast]
end

end DimensionBounds

attribute [local instance] MvPolynomial.gradedAlgebra

open DimensionBounds in
theorem resolution_of_separated_finiteType_of_forall_charP (h : Desingularization.SemistableReduction.ForallFieldOfPrimeChar.{u} fun k _ _ n => Desingularization.ResolutionOfSeparatedFiniteTypeSchemes k n) :
    ∀ (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p]
      (X : AlgebraicGeometry.Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k)) [IsIntegral X]
      [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f],
      ∃ (W : Scheme.{u}) (π : W ⟶ X) (U : X.Opens), IsIntegral W ∧
        (∀ w : W, IsRegularLocalRing (W.presheaf.stalk w)) ∧ IsProper π ∧ (U : Set X).Nonempty ∧
        IsIso (π ∣_ U) ∧ ∀ x : X, x ∈ U ↔ IsRegularLocalRing (X.presheaf.stalk x) := by
  intro k _ _ p _ _ X f _ _ _ _
  obtain ⟨n, hn⟩ := exists_topologicalKrullDim_le f
  obtain ⟨W, π, U, ⟨h1, h2, h3, h4, h5⟩, hU⟩ := h k p n X f ‹_› ‹_› ‹_› ‹_› hn
  exact ⟨W, π, U, h1, h2, h3, h4, h5, hU⟩

open DimensionBounds in
theorem resolution_of_projective_of_strongProjectiveResolution (h : Desingularization.SemistableReduction.StrongProjectiveResolutionOfPrimeChar.{u}) :
    ∀ (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p]
      (X : AlgebraicGeometry.Scheme.{u}) [IsIntegral X] (N : ℕ)
      (i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k)) [IsClosedImmersion i],
      ∃ (W : Scheme.{u}) (π : W ⟶ X) (U : X.Opens), IsIntegral W ∧
        (∀ w : W, IsRegularLocalRing (W.presheaf.stalk w)) ∧ IsProper π ∧ (U : Set X).Nonempty ∧
        IsIso (π ∣_ U) ∧ ∀ x : X, x ∈ U ↔ IsRegularLocalRing (X.presheaf.stalk x) := by
  intro k _ _ p _ _ X _ N i _
  have hdim : topologicalKrullDim X ≤ ((N + 1 : ℕ) : WithBot ℕ∞) :=
    i.isClosedEmbedding.isInducing.topologicalKrullDim_le.trans
      (topologicalKrullDim_projectiveSpace_le k N)
  have hproj : Desingularization.IsProjectiveVariety k X := ⟨‹_›, N, i, ‹_›⟩
  obtain ⟨W, π, U, ⟨h1, h2, h3, h4, h5⟩, hU⟩ := h k p (N + 1) X hproj hdim
  exact ⟨W, π, U, h1, h2, h3, h4, h5, hU⟩

end Desingularization.SemistableReduction.LocalRefinement
