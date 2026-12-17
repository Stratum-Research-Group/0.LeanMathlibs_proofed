import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.EtaleDescentOfInjective
universe u
namespace Desingularization.SemistableReduction.LevelSubrings

open scoped IntermediateField.algebraAdjoinAdjoin

theorem exists_transcendental_isSeparable_adjoin_of_trdeg_eq_one (k E : Type u) [Field k] [PerfectField k] [Field E] [Algebra k E] [Algebra.EssFiniteType k E]
    (htr : Algebra.trdeg k E = 1) :
    ∃ x : E, Transcendental k x ∧ Algebra.IsSeparable (IntermediateField.adjoin k ({x} : Set E)) E := by
  obtain ⟨s, hs, hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField k E
  have h1 : Cardinal.mk s = 1 := by rw [hs.cardinalMk_eq_trdeg, htr]
  rw [Cardinal.mk_coe_finset] at h1
  have h2 : s.card = 1 := by exact_mod_cast h1
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 h2
  refine ⟨x, hs.1.transcendental ⟨x, Finset.mem_singleton_self x⟩, ?_⟩
  rwa [Finset.coe_singleton] at hsep

theorem etale_algebraMap_of_isSeparable (k E : Type u) [Field k] [Field E] [Algebra k E] [Algebra.EssFiniteType k E] (P : IntermediateField k E)
    [Algebra.IsSeparable P E] : (algebraMap P E).Etale := by
  rw [RingHom.etale_algebraMap]
  have : Algebra.EssFiniteType P E := Algebra.EssFiniteType.of_comp k P E
  have : Module.Finite P E := Algebra.finite_of_essFiniteType_of_isAlgebraic
  exact ⟨Algebra.FormallyEtale.of_isSeparable P E, Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩

theorem etale_inclusion_map {k E F : Type u} [Field k] [Field E] [Field F] [Algebra k E] [Algebra k F] (θ : E →ₐ[k] F)
    {A B : Subalgebra k E} (h : A ≤ B) (hE : (Subalgebra.inclusion h).toRingHom.Etale) :
    (Subalgebra.inclusion (Subalgebra.map_mono (f := θ) h)).toRingHom.Etale := by
  have hθ : Function.Injective θ := θ.toRingHom.injective
  let eA := A.equivMapOfInjective θ hθ
  let eB := B.equivMapOfInjective θ hθ
  have h1 : (eA.symm : A.map θ →+* A).Etale := RingHom.Etale.of_bijective eA.symm.bijective
  have h2 : (eB : B →+* B.map θ).Etale := RingHom.Etale.of_bijective eB.bijective
  have h3 := RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.stableUnderComposition _ _ h1 hE) h2
  convert h3 using 1
  ext y
  obtain ⟨a, rfl⟩ := eA.surjective y
  simp [eA, eB]

end Desingularization.SemistableReduction.LevelSubrings
