import Foliation.AllRanks.Global.Assembly.PrincipalizedSpecAutStable

open AlgebraicGeometry CategoryTheory Limits Foliation.Statement CompleteModels Desingularization.SemistableReduction.SchemeModels Foliation.Compat.Regularity

universe u

set_option linter.style.haveILetI false

namespace Foliation.AllRanks.Global.Assembly

section
variable {k F E : Type*} [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E]

theorem locSet_image_map (e : F →ₐ[k] E) (he : Function.Injective e) (A : Subalgebra k F) (P : Ideal A) :
    (e : F → E) '' localizationSet k A P =
      localizationSet k (A.map e) (P.map (A.equivMapOfInjective e he).toRingEquiv.toRingHom) := by
  set g := (A.equivMapOfInjective e he).toRingEquiv
  have key : (P.map g.toRingHom).map g.symm.toRingHom = P := by
    rw [Ideal.map_map, RingEquiv.symm_toRingHom_comp_toRingHom, Ideal.map_id]
  ext z
  constructor
  · rintro ⟨w, ⟨a, b, hb, rfl⟩, rfl⟩
    refine ⟨g a, g b, ?_, ?_⟩
    · intro h
      apply hb
      have := Ideal.mem_map_of_mem g.symm.toRingHom h
      rw [key] at this
      simpa using this
    · show e ((a : F) / b) = ((g a : A.map e) : E) / ((g b : A.map e) : E)
      rw [map_div₀]
      rfl
  · rintro ⟨a, b, hb, rfl⟩
    obtain ⟨a', rfl⟩ := g.surjective a
    obtain ⟨b', rfl⟩ := g.surjective b
    refine ⟨(a' : F) / b', ⟨a', b', fun h => hb (Ideal.mem_map_of_mem _ h), rfl⟩, ?_⟩
    show e ((a' : F) / b') = ((g a' : A.map e) : E) / ((g b' : A.map e) : E)
    rw [map_div₀]
    rfl

theorem eq_map_comap_equivMapOfInjective (e : F →ₐ[k] E) (he : Function.Injective e) (A : Subalgebra k F) (P' : Ideal (A.map e)) :
    P' = (P'.comap (A.equivMapOfInjective e he).toRingEquiv.toRingHom).map
      (A.equivMapOfInjective e he).toRingEquiv.toRingHom :=
  (Ideal.map_comap_of_surjective _ (A.equivMapOfInjective e he).toRingEquiv.surjective P').symm

end

section
variable (R : Hironaka.ResolutionRule.{u}) (hR : Hironaka.IsResolutionRule R) (P : PrincipalizationRule.{u})
  (k : Type u) [Field k] [CharZero k] {E : Type u} [Field E] [Algebra k E] (D : Subalgebra k E) (hD : D.FG) (f : D)
  (hf : f ≠ 0) [AlgebraicGeometry.IsIntegral (specResolutionSeq R k D hD).top] (hP : IsGoodPrincipalizationRule P)
  [AlgebraicGeometry.IsIntegral (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top]
include hR hf hP

noncomputable def blowupFunctionFieldAlgHom :
    letI := functionFieldAlgebra (principalizedSpecStructureMap R hR P k D hD f hf)
    (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.functionField →ₐ[k] E :=
  letI := functionFieldAlgebra (principalizedSpecStructureMap R hR P k D hD f hf)
  { principalizedSpecFunctionFieldEmbedding R hR P k D hD f hf hP with commutes' := fun c => principalizedSpecFunctionFieldEmbedding_algebraMap R hR P k D hD f hf hP c }

noncomputable def openSectionsSubalgebra (V : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.Opens) (h : genericPoint (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top ∈ V) :
    Subalgebra k E :=
  letI := functionFieldAlgebra (principalizedSpecStructureMap R hR P k D hD f hf)
  (AffineCharts.chartSubalgebra (principalizedSpecModel R hR P k D hD f hf hP) V h).map (blowupFunctionFieldAlgHom R hR P k D hD f hf hP)

theorem mem_openSectionsSubalgebra (V : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.Opens) (h : genericPoint (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top ∈ V)
    (z : E) : z ∈ openSectionsSubalgebra R hR P k D hD f hf hP V h ↔
      haveI : Nonempty V := ⟨⟨_, h⟩⟩
      ∃ a, principalizedSpecSectionsEmbedding R hR P k D hD f hf hP V a = z := by
  haveI : Nonempty V := ⟨⟨_, h⟩⟩
  letI := functionFieldAlgebra (principalizedSpecStructureMap R hR P k D hD f hf)
  constructor
  · rintro ⟨w, ⟨a, rfl⟩, rfl⟩
    exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨_, ⟨a, rfl⟩, rfl⟩

theorem le_openSectionsSubalgebra (V : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.Opens) (h : genericPoint (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top ∈ V) :
    D ≤ openSectionsSubalgebra R hR P k D hD f hf hP V h := by
  intro d hd
  haveI : Nonempty V := ⟨⟨_, h⟩⟩
  have hle : V ≤ (principalizedSpecToSpec R hR P k D hD f hf) ⁻¹ᵁ (⊤ : (Spec (.of D)).Opens) := fun _ _ => trivial
  exact (mem_openSectionsSubalgebra R hR P k D hD f hf hP V h d).2 ⟨_, principalizedSpecSectionsEmbedding_appLE R hR P k D hD f hf hP V hle ⟨d, hd⟩⟩

theorem openSectionsSubalgebra_fg (V : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.Opens) (hV : IsAffineOpen V)
    (h : genericPoint (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top ∈ V) : (openSectionsSubalgebra R hR P k D hD f hf hP V h).FG := by
  letI := functionFieldAlgebra (principalizedSpecStructureMap R hR P k D hD f hf)
  exact (AffineCharts.fg_chartSubalgebra (principalizedSpecModel R hR P k D hD f hf hP) hV h).map _

theorem openSectionsSubalgebra_smooth (V : (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top.Opens) (hV : IsAffineOpen V)
    (h : genericPoint (principalizationOfResolvedSpec R hR P k D hD f hf).seq.top ∈ V) : Algebra.Smooth k (openSectionsSubalgebra R hR P k D hD f hf hP V h) := by
  letI := functionFieldAlgebra (principalizedSpecStructureMap R hR P k D hD f hf)
  set M := principalizedSpecModel R hR P k D hD f hf hP
  have hs : Smooth M.s := (principalizationOfResolvedSpec_good R hR P k D hD f hf hP).smooth
  have H := HasRingHomProperty.appLE (P := @Smooth) M.s hs ⟨⊤, isAffineOpen_top _⟩ ⟨V, hV⟩ (by simp)
  have hsm : (AffineCharts.baseFieldToSections M V).Smooth := RingHom.Smooth.comp
    (RingHom.Smooth.of_bijective (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k)).inv)) H
  let _ : Algebra k Γ((principalizationOfResolvedSpec R hR P k D hD f hf).seq.top, V) := (AffineCharts.baseFieldToSections M V).toAlgebra
  have : Algebra.Smooth k Γ((principalizationOfResolvedSpec R hR P k D hD f hf).seq.top, V) := hsm
  let ψk : Γ((principalizationOfResolvedSpec R hR P k D hD f hf).seq.top, V) →ₐ[k] _ := { AffineCharts.sectionsToField M V h with commutes' := AffineCharts.sectionsToField_baseFieldToSections M V h }
  have hA : AffineCharts.chartSubalgebra M V h = ψk.range := by
    ext z; exact Iff.rfl
  have hsA : Algebra.Smooth k (AffineCharts.chartSubalgebra M V h) := by
    rw [hA]
    exact Algebra.Smooth.of_equiv (AlgEquiv.ofInjective ψk (AffineCharts.sectionsToField_injective M V h))
  exact Algebra.Smooth.of_equiv ((AffineCharts.chartSubalgebra M V h).equivMapOfInjective (blowupFunctionFieldAlgHom R hR P k D hD f hf hP)
    (principalizedSpecFunctionFieldEmbedding R hR P k D hD f hf hP).injective)

end

end Foliation.AllRanks.Global.Assembly
