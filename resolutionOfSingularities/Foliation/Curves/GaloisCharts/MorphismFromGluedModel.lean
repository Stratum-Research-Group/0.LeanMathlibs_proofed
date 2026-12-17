import Mathlib
import Foliation.Curves.GaloisCharts.MorphismFromGluedModelGeometry

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace Foliation.Curves.GaloisCharts

open Statement CompleteModels GaloisCharts

set_option backward.isDefEq.respectTransparency.types false in

theorem exists_hom_of_isGluedSchemeOfModel_of_modelDominates : GluedModelMapsToScheme.{u} := by
  intro k _ X f _ _
  let := functionFieldAlgebra f
  intro sX AX hAX s A hmd hdom W _ ι pW φ hgl

  have hk' : ∀ s0 : Γ(Spec (.of k), ⊤),
      φ (W.germToFunctionField ⊤ (pW.appTop s0)) = X.germToFunctionField ⊤ (f.appTop s0) := by
    intro s0
    have h1 := functionFieldHom_germ_structureMorphism_eq_algebraMap hmd.1 hgl ((Scheme.ΓSpecIso (.of k)).hom s0)
    have h2 : (Scheme.ΓSpecIso (.of k)).inv ((Scheme.ΓSpecIso (.of k)).hom s0) = s0 :=
      Iso.hom_inv_id_apply _ _
    rw [h2] at h1
    rw [h1]
    change X.germToFunctionField ⊤ (f.appTop ((Scheme.ΓSpecIso (.of k)).inv ((Scheme.ΓSpecIso (.of k)).hom s0))) = _
    rw [h2]
  obtain ⟨hoi, hcov, hsame, hk, hlft, hqc, hsepW, hpt, hε⟩ := hgl
  have hXs : X.IsSeparated := ⟨by rw [← terminal.comp_from f]; infer_instance⟩

  have hsurj : Function.Surjective φ := by
    intro z
    let j0 : Fin s := ⟨0, hmd.1⟩
    obtain ⟨a, ha, b, hb, -, rfl⟩ := (hmd.2 j0).2 z
    let y0 : Spec (.of (A j0)) := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (A j0))
    have hmem : ∀ c ∈ A j0, ∃ v, φ v = c := by
      intro c hc
      have hc' : c ∈ stalkImageVia φ (ι j0 y0) := by
        rw [hpt j0 y0]
        exact ⟨⟨c, hc⟩, 1, fun h => one_ne_zero ((Ideal.mem_bot).1 h), by simp⟩
      obtain ⟨v, hv⟩ := hc'
      exact ⟨_, hv⟩
    obtain ⟨va, hva⟩ := hmem a ha
    obtain ⟨vb, hvb⟩ := hmem b hb
    exact ⟨va / vb, by rw [map_div₀, hva, hvb]⟩
  let e := RingEquiv.ofBijective φ ⟨φ.injective, hsurj⟩
  let θ : X.functionField ⟶ W.functionField := CommRingCat.ofHom e.symm.toRingHom
  have hθ : ∀ z, φ (θ z) = z := fun z => e.apply_symm_apply z

  have hx : ∀ w : W, ∃ x : X, RingDominates (stalkImage x) (stalkImageVia φ w) := by
    intro w
    obtain ⟨j, y, rfl⟩ := hcov w
    have hP : y.asIdeal.IsPrime := y.isPrime
    obtain ⟨R', hR', hdomR⟩ := hdom (localizationAtPrimeSubalgebra k (A j) y.asIdeal) ⟨j, y.asIdeal, hP, rfl⟩
    obtain ⟨x, hx⟩ := (hAX R').1 hR'
    refine ⟨x, ?_⟩
    rw [hpt j y, ← hx]
    exact hdomR
  choose xw hxw using hx

  let hp : ∀ w : W, W.PartialMap X := fun w =>
    Scheme.PartialMap.ofFromSpecStalk pW f (Spec.map (dominatedStalkMorphism (hxw w)) ≫ X.fromSpecStalk (xw w))
      (specMap_dominatedStalk_comp_structureMorphism f pW hk' (hxw w))
  have hmemw : ∀ w, w ∈ (hp w).domain := fun w =>
    Scheme.PartialMap.mem_domain_ofFromSpecStalk _ _ _ _
  have hfsm : ∀ w, (hp w).fromSpecStalkOfMem (hmemw w) =
      Spec.map (dominatedStalkMorphism (hxw w)) ≫ X.fromSpecStalk (xw w) := fun w =>
    Scheme.PartialMap.fromSpecStalkOfMem_ofFromSpecStalk _ _ _ _
  have hgenm : ∀ w, genericPoint W ∈ (hp w).domain := fun w => by
    have : Nonempty (hp w).domain := ⟨⟨w, hmemw w⟩⟩
    exact genericPoint_mem_of_nonempty_opens _
  have hG : ∀ w, (hp w).fromSpecStalkOfMem (hgenm w) = Spec.map θ ≫ X.fromSpecStalk (genericPoint X) :=
    fun w => by rw [partialMap_fromSpecStalkOfMem_genericPoint_eq_comp (hp w) (hmemw w) (hgenm w), hfsm w, fromSpecStalk_comp_dominatedStalk_at_genericPoint (hxw w) θ hθ]

  let g : W ⤏ X := (hp (genericPoint W)).toRationalMap
  have heq : ∀ w, (hp w).toRationalMap = g := fun w =>
    Scheme.PartialMap.toRationalMap_eq_iff.2 (Scheme.PartialMap.equiv_of_fromSpecStalkOfMem_eq (hp w)
      (hp (genericPoint W)) (hgenm w) (hgenm _) ((hG w).trans (hG _).symm))
  have hdom' : ∀ w, w ∈ g.domain := fun w => Scheme.RationalMap.mem_domain.2 ⟨hp w, hmemw w, heq w⟩
  have hle : (⊤ : W.Opens) ≤ g.toPartialMap.domain := fun w _ => hdom' w
  let π : W ⟶ X := W.topIso.inv ≫ W.homOfLE hle ≫ g.toPartialMap.hom
  have KI : ∀ w, W.fromSpecStalk w ≫ π = Spec.map (dominatedStalkMorphism (hxw w)) ≫ X.fromSpecStalk (xw w) := fun w => by
    rw [partialMap_hom_of_top_le_domain_fromSpecStalk g.toPartialMap hle w, fromSpecStalkOfMem_eq_of_toRationalMap_eq g (hp w) (heq w) (hmemw w), hfsm w]
  have hπ : ∀ w, π w = xw w := fun w => by
    have := congrArg (fun g' : Spec (W.presheaf.stalk w) ⟶ X => g' (IsLocalRing.closedPoint (W.presheaf.stalk w)))
      (KI w)
    simp only at this
    rwa [fromSpecStalk_comp_apply_closedPoint, specMap_localHom_comp_fromSpecStalk_closedPoint] at this
  have hb := germ_compatible_of_fromSpecStalk_genericPoint π (hxw (genericPoint W)) (KI _)
  refine ⟨π, comp_structureMorphism_eq_of_germ_compatible f pW hk' π hb, hb, fun w => ?_, fun w x hdx => ?_⟩
  · rw [hπ w]
    exact hxw w
  · rw [hπ w]
    exact eq_of_stalks_dominated_of_isSeparated (hxw w) hdx θ hθ

end Foliation.Curves.GaloisCharts
