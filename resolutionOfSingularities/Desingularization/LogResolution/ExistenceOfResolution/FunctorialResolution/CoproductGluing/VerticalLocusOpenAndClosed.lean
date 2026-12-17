import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.HorizontalAndVerticalParts
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoproductGluing.VerticalLocusOpenAndClosed
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoproductGluing.germ_eq_zero_iff_exists_unit_mul {X : Scheme.{u}} (U : X.affineOpens) (y : X) (hy : y ∈ U.1) (a : Γ(X, U.1)) :
    X.presheaf.germ U.1 y hy a = 0 ↔
      ∃ m : Γ(X, U.1), IsUnit (X.presheaf.germ U.1 y hy m) ∧ m * a = 0 := by
  let := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨y, hy⟩ : U.1)
  have := U.2.isLocalization_stalk ⟨y, hy⟩
  have e : ∀ r : Γ(X, U.1), X.presheaf.germ U.1 y hy r = algebraMap Γ(X, U.1) _ r := fun r => rfl
  constructor
  · intro h
    rw [e, IsLocalization.map_eq_zero_iff (U.2.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl] at h
    obtain ⟨⟨m, hm⟩, hm0⟩ := h
    exact ⟨m, by rw [e]; exact IsLocalization.map_units _ ⟨m, hm⟩, hm0⟩
  · rintro ⟨m, hu, hm⟩
    have h1 := congrArg (X.presheaf.germ U.1 y hy) hm
    rw [map_mul, map_zero] at h1
    exact hu.mul_right_eq_zero.mp h1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoproductGluing.exists_affineOpen_mem {X : Scheme.{u}} (x : X) : ∃ U : X.affineOpens, x ∈ U.1 := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  exact ⟨⟨U, hU⟩, hxU⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoproductGluing.isOpen_vertical_locus (X : Scheme.{u}) (p : ℕ) : IsOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.fiberOverPrime X p) := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨U, hxU⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoproductGluing.exists_affineOpen_mem x
  have hx' : X.presheaf.germ U.1 x hxU (p : Γ(X, U.1)) = 0 := by rw [map_natCast]; exact hx
  obtain ⟨m, hmu, hm⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoproductGluing.germ_eq_zero_iff_exists_unit_mul U x hxU _).1 hx'
  refine ⟨X.basicOpen m, fun y hy => ?_, (X.basicOpen m).isOpen, (X.mem_basicOpen m x hxU).2 hmu⟩
  have hyU : y ∈ U.1 := X.basicOpen_le m hy
  have h := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoproductGluing.germ_eq_zero_iff_exists_unit_mul U y hyU (p : Γ(X, U.1))).2 ⟨m, (X.mem_basicOpen m y hyU).1 hy, hm⟩
  rw [map_natCast] at h
  exact h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoproductGluing.isClosed_vertical_locus (X : Scheme.{u}) [IsLocallyNoetherian X] (hdom : ∀ x : X, IsDomain (X.presheaf.stalk x))
    (p : ℕ) : IsClosed (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStageOverIntegers.fiberOverPrime X p) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨U, hxU⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoproductGluing.exists_affineOpen_mem x
  have : IsNoetherianRing Γ(X, U.1) := IsLocallyNoetherian.component_noetherian U
  let a : Ideal Γ(X, U.1) := (Submodule.span Γ(X, U.1) {(p : Γ(X, U.1))}).annihilator
  obtain ⟨G, hG⟩ := (IsNoetherian.noetherian a : a.FG)
  have hpx : X.presheaf.germ U.1 x hxU (p : Γ(X, U.1)) ≠ 0 := by rw [map_natCast]; exact hx
  have hch : ∀ g : G, ∃ m : Γ(X, U.1), IsUnit (X.presheaf.germ U.1 x hxU m) ∧ m * (g : Γ(X, U.1)) = 0 := by
    intro g
    apply (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoproductGluing.germ_eq_zero_iff_exists_unit_mul U x hxU _).1
    have hga : (g : Γ(X, U.1)) ∈ a := hG ▸ Submodule.subset_span g.2
    have h0 : (g : Γ(X, U.1)) * p = 0 := by
      have := (Submodule.mem_annihilator_span_singleton _ _).1 hga
      simpa using this
    have h1 := congrArg (X.presheaf.germ U.1 x hxU) h0
    rw [map_mul, map_zero] at h1
    haveI := hdom x
    exact (mul_eq_zero.mp h1).resolve_right hpx
  choose mm hmu hmm using hch
  refine ⟨(U.1 : Set X) ∩ ⋂ g : G, (X.basicOpen (mm g) : Set X), ?_, ?_,
    ⟨hxU, Set.mem_iInter.2 fun g => (X.mem_basicOpen _ x hxU).2 (hmu g)⟩⟩
  · rintro y ⟨hyU, hyI⟩ hyV
    rw [Set.mem_iInter] at hyI
    have hy0 : X.presheaf.germ U.1 y hyU (p : Γ(X, U.1)) = 0 := by rw [map_natCast]; exact hyV
    obtain ⟨m, hmu', hm⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoproductGluing.germ_eq_zero_iff_exists_unit_mul U y hyU _).1 hy0
    have hma : m ∈ a := (Submodule.mem_annihilator_span_singleton _ _).2 (by simpa using hm)
    have hker : a ≤ RingHom.ker (X.presheaf.germ U.1 y hyU).hom := by
      rw [← hG]
      apply Submodule.span_le.2
      intro g hg
      exact RingHom.mem_ker.2 ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoproductGluing.germ_eq_zero_iff_exists_unit_mul U y hyU g).2
        ⟨mm ⟨g, hg⟩, (X.mem_basicOpen _ y hyU).1 (hyI ⟨g, hg⟩), hmm ⟨g, hg⟩⟩)
    have h0 : X.presheaf.germ U.1 y hyU m = 0 := RingHom.mem_ker.1 (hker hma)
    rw [h0] at hmu'
    haveI := hdom y
    exact not_isUnit_zero hmu'
  · exact U.1.isOpen.inter (isOpen_iInter_of_finite fun g => (X.basicOpen (mm g)).isOpen)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoproductGluing.VerticalLocusOpenAndClosed
