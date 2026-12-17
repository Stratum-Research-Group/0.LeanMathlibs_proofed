import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.CotangentHomologyValuationRing.Defs
open MvPolynomial Algebra
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.FormalSmoothness

theorem subsingleton_firstCotangentHomology_of_cover (A : Type*) (V : Type u) [CommRing A] [CommRing V] [Algebra A V]
    (h : ∀ S : Finset V, ∃ R : Subalgebra A V, (∀ a ∈ S, a ∈ R) ∧ Subsingleton (Algebra.H1Cotangent A R)) :
    Subsingleton (Algebra.H1Cotangent A V) := by
  rw [Extension.subsingleton_h1Cotangent, injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨⟨f, hf⟩, rfl⟩ := Extension.Cotangent.mk_surjective x
  change MvPolynomial V A at f
  obtain ⟨R, hR, hH⟩ := h f.vars
  obtain ⟨g, hg⟩ := exists_rename_eq_of_vars_subset_range f (Subtype.val : R → V) Subtype.val_injective
    (fun a ha => ⟨⟨a, hR a ha⟩, rfl⟩)
  have hev : ∀ q : MvPolynomial R A, ((aeval (Generators.self A R).val q : R) : V)
      = aeval (Generators.self A V).val (rename (Subtype.val : R → V) q) := by
    intro q
    rw [aeval_rename]
    change R.val (aeval _ q) = _
    rw [← AlgHom.comp_apply, comp_aeval]
    rfl
  have hfk : aeval (Generators.self A V).val f = 0 := by
    rw [← Generators.algebraMap_apply]; exact hf
  have hgk : g ∈ (Generators.self A R).toExtension.ker := by
    change algebraMap (Generators.self A R).Ring R g = 0
    rw [Generators.algebraMap_apply]
    apply Subtype.val_injective
    rw [hev, hg, hfk]; rfl
  have hc : (Generators.self A R).toExtension.cotangentComplex (.mk ⟨g, hgk⟩) = 0 := by
    apply (Generators.self A R).cotangentSpaceBasis.repr.injective
    ext i
    rw [Extension.cotangentComplex_mk, Generators.cotangentSpaceBasis_repr_one_tmul]
    change ((aeval (Generators.self A R).val (pderiv i g) : R) : V) = _
    rw [hev, ← pderiv_rename Subtype.val_injective, hg]
    have h2 : (Generators.self A V).cotangentSpaceBasis.repr
        ((Generators.self A V).toExtension.cotangentComplex (.mk ⟨f, hf⟩)) (i : V)
        = aeval (Generators.self A V).val (pderiv (i : V) f) := by
      rw [Extension.cotangentComplex_mk]; exact Generators.cotangentSpaceBasis_repr_one_tmul _ _ _
    rw [hx] at h2
    rw [← h2]; simp
  rw [Extension.subsingleton_h1Cotangent, injective_iff_map_eq_zero] at hH
  have h0 := hH _ hc
  rw [Extension.Cotangent.mk_eq_zero_iff] at h0 ⊢
  change f ∈ _
  rw [← hg]
  let φ : (Generators.self A R).toExtension.Ring →+* (Generators.self A V).toExtension.Ring :=
    (rename (Subtype.val : R → V)).toRingHom
  have hle : Ideal.map φ (Generators.self A R).toExtension.ker ≤ (Generators.self A V).toExtension.ker := by
    rw [Ideal.map_le_iff_le_comap]
    intro q hq
    change MvPolynomial R A at q
    change algebraMap (Generators.self A V).Ring V (rename (Subtype.val : R → V) q) = 0
    have : aeval (Generators.self A R).val q = 0 := by
      rw [← Generators.algebraMap_apply]; exact hq
    rw [Generators.algebraMap_apply, ← hev q, this]; rfl
  exact Ideal.pow_right_mono hle 2 (by rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem φ h0)

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.FormalSmoothness
