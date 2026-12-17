import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LocalUniformization.ResolutionAndUniformization

open AlgebraicGeometry CategoryTheory Topology TopologicalSpace

universe u
namespace Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution
namespace TopologicalKrullDimension

theorem topologicalKrullDim_le_of_forall_exists_isOpen_nhds {X : Type*} [TopologicalSpace X] (n : ℕ)
    (h : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ topologicalKrullDim U ≤ (n : WithBot ℕ∞)) :
    topologicalKrullDim X ≤ (n : WithBot ℕ∞) := by
  unfold topologicalKrullDim Order.krullDim
  refine iSup_le fun p => ?_
  obtain ⟨x, hx⟩ := p.head.isIrreducible.nonempty
  obtain ⟨U, hU, hxU, hdim⟩ := h x
  let e := IrreducibleCloseds.orderIsoOfIsOpenEmbedding ((↑) : U → X) hU.isOpenEmbedding_subtypeVal
  have hne : ∀ i, (((↑) : U → X) ⁻¹' (p i : Set X)).Nonempty := fun i =>
    ⟨⟨x, hxU⟩, show x ∈ (p i : Set X) from
      (SetLike.coe_subset_coe.mpr (p.monotone (Fin.zero_le i))) hx⟩
  let q : LTSeries (IrreducibleCloseds U) :=
    ⟨p.length, fun i => e.symm ⟨p i, hne i⟩, fun i => e.symm.strictMono (Subtype.mk_lt_mk.mpr (p.step i))⟩
  calc ((p.length : ℕ∞) : WithBot ℕ∞) = ((q.length : ℕ∞) : WithBot ℕ∞) := rfl
    _ ≤ Order.krullDim (IrreducibleCloseds U) := Order.LTSeries.length_le_krullDim q
    _ ≤ n := hdim

theorem exists_ringKrullDim_le_of_finiteType (k : Type u) [Field k] (A : Type u) [CommRing A] [Algebra k A]
    [Algebra.FiniteType k A] : ∃ m : ℕ, ringKrullDim A ≤ (m : WithBot ℕ∞) := by
  obtain ⟨m, g, hg⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp (inferInstance : Algebra.FiniteType k A)
  refine ⟨m, (ringKrullDim_le_of_surjective g.toRingHom hg).trans ?_⟩
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
  simp

section
variable {k : Type u} [Field k] {X : Scheme.{u}} (s : X ⟶ Spec (CommRingCat.of k))

noncomputable def ringHomSections (U : X.Opens) : k →+* Γ(X, U) :=
  (s.appLE ⊤ U (by simp)).hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom

lemma finiteType_ringHomSections [LocallyOfFiniteType s] {U : X.Opens} (hU : IsAffineOpen U) : (ringHomSections s U).FiniteType := by
  refine RingHom.FiniteType.comp (s.finiteType_appLE (isAffineOpen_top _) hU _) ?_
  refine RingHom.FiniteType.of_surjective _ (fun x => ⟨(Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom x, ?_⟩)
  simp

theorem exists_isOpen_mem_topologicalKrullDim_le [LocallyOfFiniteType s] (x : X) :
    ∃ (U : Set X) (m : ℕ), IsOpen U ∧ x ∈ U ∧ topologicalKrullDim U ≤ (m : WithBot ℕ∞) := by
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : X.Opens) from trivial)
  let _ : Algebra k Γ(X, U) := (ringHomSections s U).toAlgebra
  have : Algebra.FiniteType k Γ(X, U) := RingHom.finiteType_algebraMap.mp (finiteType_ringHomSections s hU)
  obtain ⟨m, hm⟩ := exists_ringKrullDim_le_of_finiteType k Γ(X, U)
  refine ⟨U, m, U.isOpen, hxU, ?_⟩
  have hU' : topologicalKrullDim (U : Set X) = ringKrullDim Γ(X, U) := by
    rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim Γ(X, U)]
    exact IsHomeomorph.topologicalKrullDim_eq _ hU.isoSpec.hom.homeomorph.isHomeomorph
  rw [hU']
  exact hm

theorem exists_topologicalKrullDim_le_of_quasiCompact [LocallyOfFiniteType s] [QuasiCompact s] :
    ∃ n : ℕ, topologicalKrullDim X ≤ (n : WithBot ℕ∞) := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
  choose U m hUo hxU hUd using exists_isOpen_mem_topologicalKrullDim_le s
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hUo
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hxU x⟩)
  refine ⟨t.sup m, topologicalKrullDim_le_of_forall_exists_isOpen_nhds _ fun y => ?_⟩
  obtain ⟨x, hx, hy⟩ : ∃ x ∈ t, y ∈ U x := by simpa using ht (Set.mem_univ y)
  exact ⟨U x, hUo x, hy, (hUd x).trans (by exact_mod_cast Finset.le_sup (f := m) hx)⟩
end

end TopologicalKrullDimension

end Desingularization.LogResolution.FFiniteRings.PDegree.ReductionToToricResolution
