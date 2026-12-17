import Desingularization.SemistableReduction.FamilyLocalUniformization.FamiliesOverCurves.Normalization.ModelsOverCurve
open AlgebraicGeometry CategoryTheory
universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.SimultaneousModelsOverCurveOfLocalAssembly

theorem algebraMap_functionField_comp_constantsToStalk {k : Type u} [Field k] {S : Scheme.{u}} [IsIntegral S] (σ : S ⟶ Spec (CommRingCat.of k)) (s : S) :
    (algebraMap (S.presheaf.stalk s) S.functionField).comp (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.constantsToStalk σ s) = Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.constantsToStalk σ (genericPoint S) := by
  show (S.presheaf.stalkSpecializes _).hom.comp
      (((S.presheaf.germ ⊤ s trivial).hom.comp σ.appTop.hom).comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom) = _
  rw [← RingHom.comp_assoc, ← RingHom.comp_assoc, ← CommRingCat.hom_comp]
  exact congrArg (fun g : S.presheaf.obj (Opposite.op ⊤) ⟶ S.functionField =>
    (g.hom.comp σ.appTop.hom).comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom)
    (TopCat.Presheaf.germ_stalkSpecializes _ _ _)

end Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.SimultaneousModelsOverCurveOfLocalAssembly

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr
open Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.SimultaneousModelsOverCurveOfLocalAssembly

theorem simultaneousModelsOverCurveOfLocalAssembly : Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.SimultaneousModelsOverCurveOfLocalAssembly.{u} := by
  intro hD hFiniteClosedComplement hSG hGS hP h0 p _ k _ _ _ S X σ f _ _ _ _ _ _ _ _ hreg U₀ hne hsm
  have : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian σ
  have : CompactSpace S := QuasiCompact.compactSpace_of_compactSpace σ
  have : IsNoetherian S := {}
  obtain ⟨hfin, hcl⟩ := hFiniteClosedComplement S (fun b => (hreg b).2) U₀ hne
  obtain ⟨m, z, hz⟩ : ∃ (m : ℕ) (z : Fin m → S), ∀ s, s ∉ U₀ ↔ ∃ i, z i = s := by
    obtain ⟨m, e, he⟩ := hfin.fin_embedding
    exact ⟨m, e, fun s => (Set.ext_iff.1 he s).symm⟩
  have hzU : ∀ i, z i ∉ U₀ := fun i => (hz _).2 ⟨i, rfl⟩
  let _ : Algebra k S.functionField := (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.constantsToStalk σ (genericPoint S)).toAlgebra
  let _ : ∀ i, Algebra k (S.presheaf.stalk (z i)) := fun i => (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.constantsToStalk σ (z i)).toAlgebra
  have : ∀ i, IsDomain (S.presheaf.stalk (z i)) := fun i => inferInstance
  have : ∀ i, IsDiscreteValuationRing (S.presheaf.stalk (z i)) := fun i => hD S hreg U₀ hne _ (hzU i)
  have : ∀ i, IsScalarTower k (S.presheaf.stalk (z i)) S.functionField := fun i =>
    IsScalarTower.of_algebraMap_eq' (Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr.SimultaneousModelsOverCurveOfLocalAssembly.algebraMap_functionField_comp_constantsToStalk σ (z i)).symm
  have H := h0 p k S.functionField m (fun i => S.presheaf.stalk (z i))
  obtain ⟨E', i1, i2, i3, hE⟩ := H
    (fun i => Limits.pullback f (S.fromSpecStalk (z i))) (fun i => Limits.pullback.snd f (S.fromSpecStalk (z i)))
    (fun i => (hSG k S σ (z i)).1) (fun i => (hSG k S σ (z i)).2 (hcl _ (hzU i))) (fun i => hGS S X f U₀ hne hsm (z i))
  refine ⟨E', i1, i2, i3, fun s hs O' _ _ _ ρ e he1 he2 he3 he4 => ?_⟩
  obtain ⟨i, rfl⟩ := (hz s).1 hs
  let _ : Algebra (S.presheaf.stalk (z i)) O' := ρ.toAlgebra
  obtain ⟨a, W, π, U, hU, hb, hsupp, -, -, hss⟩ := hE i O' e ⟨he1, he2, he3, he4⟩
  refine (hP X S _ f (S.fromSpecStalk (z i)) (CommRingCat.of O') (Spec.map (CommRingCat.ofHom ρ))).2 ⟨a, W, π, hb, ?_, hss⟩
  intro x hx
  by_contra h
  exact hsupp x hx ((hU x).2 h)

end Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableModelsOverDvr
