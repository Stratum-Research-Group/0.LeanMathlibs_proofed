import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.LocalMaps
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {X W : Scheme.{u}}

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.localMap {P : W.Opens} {V : X.Opens} (hV : IsAffineOpen V) (φ : Γ(X, V) ⟶ Γ(W, P)) :
    P.toScheme ⟶ X :=
  P.toSpecΓ ≫ Spec.map φ ≫ hV.fromSpec

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.homOfLE_comp_localMap {P Q : W.Opens} (hPQ : Q ≤ P) {V V' : X.Opens} (hV : IsAffineOpen V) (hV' : IsAffineOpen V')
    (hVV : V' ≤ V) (φ : Γ(X, V) ⟶ Γ(W, P)) (φ' : Γ(X, V') ⟶ Γ(W, Q))
    (h : φ ≫ W.presheaf.map (homOfLE hPQ).op = X.presheaf.map (homOfLE hVV).op ≫ φ') :
    W.homOfLE hPQ ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.localMap hV φ = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.localMap hV' φ' := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.localMap
  rw [← Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_assoc Q P hPQ, ← Spec.map_comp_assoc, h, Spec.map_comp_assoc,
    IsAffineOpen.map_fromSpec]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.localMap_mem {P : W.Opens} {V : X.Opens} (hV : IsAffineOpen V) (φ : Γ(X, V) ⟶ Γ(W, P)) (w : P.toScheme) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.localMap hV φ w ∈ V := by
  have : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.localMap hV φ w ∈ Set.range hV.fromSpec :=
    ⟨(P.toSpecΓ ≫ Spec.map φ) w, by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.localMap]; simp only [Scheme.Hom.comp_apply]⟩
  rw [hV.range_fromSpec] at this
  exact this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.exists_glue_of_compatible {ι : Type u} (P : ι → W.Opens) (hP : ∀ i, IsAffineOpen (P i)) (V : ι → X.Opens)
    (hV : ∀ i, IsAffineOpen (V i)) (φ : ∀ i, Γ(X, V i) ⟶ Γ(W, P i)) (hcov : ∀ w : W, ∃ i, w ∈ P i)
    (hcomp : ∀ i j (w : W), w ∈ P i → w ∈ P j → ∃ k, w ∈ P k ∧ ∃ (hki : P k ≤ P i) (hkj : P k ≤ P j)
      (hVi : V k ≤ V i) (hVj : V k ≤ V j),
      φ i ≫ W.presheaf.map (homOfLE hki).op = X.presheaf.map (homOfLE hVi).op ≫ φ k ∧
      φ j ≫ W.presheaf.map (homOfLE hkj).op = X.presheaf.map (homOfLE hVj).op ≫ φ k) :
    ∃ g : W ⟶ X, ∀ i, ∃ h : P i ≤ g ⁻¹ᵁ V i, g.appLE (V i) (P i) h = φ i := by
  let 𝒰 : W.OpenCover := {
    I₀ := ι, X i := P i, f i := (P i).ι,
    mem₀ := by
      rw [Scheme.presieve₀_mem_precoverage_iff]
      refine ⟨fun w ↦ ?_, inferInstance⟩
      obtain ⟨i, hi⟩ := hcov w
      exact ⟨i, by simpa using hi⟩ }
  let a : ∀ i, 𝒰.X i ⟶ X := fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.localMap (hV i) (φ i)
  have hf : ∀ i j, pullback.fst (𝒰.f i) (𝒰.f j) ≫ a i = pullback.snd (𝒰.f i) (𝒰.f j) ≫ a j := by
    intro i j
    apply Scheme.hom_ext_of_forall
    intro q
    let g : pullback (𝒰.f i) (𝒰.f j) ⟶ W := pullback.fst (𝒰.f i) (𝒰.f j) ≫ (P i).ι
    have hg' : g = pullback.snd (𝒰.f i) (𝒰.f j) ≫ (P j).ι := pullback.condition
    have hgi : g q ∈ P i := by
      change ((P i).ι (pullback.fst (𝒰.f i) (𝒰.f j) q)) ∈ P i
      exact (pullback.fst (𝒰.f i) (𝒰.f j) q).2
    have hgj : g q ∈ P j := by
      rw [hg', Scheme.Hom.comp_apply]
      exact (pullback.snd (𝒰.f i) (𝒰.f j) q).2
    obtain ⟨k, hk, hki, hkj, hVi, hVj, ei, ej⟩ := hcomp i j (g q) hgi hgj
    refine ⟨g ⁻¹ᵁ P k, hk, ?_⟩
    have hr : Set.range ((g ⁻¹ᵁ P k).ι ≫ g) ⊆ Set.range (P k).ι := by
      rintro _ ⟨y, rfl⟩
      rw [Scheme.Opens.range_ι]
      exact y.2
    let l := IsOpenImmersion.lift (P k).ι ((g ⁻¹ᵁ P k).ι ≫ g) hr
    have e1 : (g ⁻¹ᵁ P k).ι ≫ pullback.fst (𝒰.f i) (𝒰.f j) = l ≫ W.homOfLE hki := by
      rw [← cancel_mono (P i).ι, Category.assoc, Category.assoc, Scheme.homOfLE_ι, IsOpenImmersion.lift_fac]
    have e2 : (g ⁻¹ᵁ P k).ι ≫ pullback.snd (𝒰.f i) (𝒰.f j) = l ≫ W.homOfLE hkj := by
      rw [← cancel_mono (P j).ι, Category.assoc, Category.assoc, Scheme.homOfLE_ι, IsOpenImmersion.lift_fac, hg']
    rw [← Category.assoc, e1, ← Category.assoc, e2, Category.assoc, Category.assoc]
    change l ≫ W.homOfLE hki ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.localMap (hV i) (φ i) = l ≫ W.homOfLE hkj ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.localMap (hV j) (φ j)
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.homOfLE_comp_localMap hki (hV i) (hV k) hVi _ _ ei, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.homOfLE_comp_localMap hkj (hV j) (hV k) hVj _ _ ej]
  refine ⟨𝒰.glueMorphisms a hf, fun i => ?_⟩
  have hι : (P i).ι ≫ 𝒰.glueMorphisms a hf = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.localMap (hV i) (φ i) := 𝒰.ι_glueMorphisms a hf i
  have h : P i ≤ 𝒰.glueMorphisms a hf ⁻¹ᵁ V i := by
    intro w hw
    change 𝒰.glueMorphisms a hf w ∈ V i
    have hw' : w ∈ Set.range (P i).ι := by rw [Scheme.Opens.range_ι]; exact hw
    obtain ⟨y, rfl⟩ := hw'
    rw [← Scheme.Hom.comp_apply, hι]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.localMap_mem _ _ _
  refine ⟨h, ?_⟩
  apply Spec.map_injective
  rw [← cancel_mono (hV i).fromSpec, IsAffineOpen.SpecMap_appLE_fromSpec _ (hV i) (hP i) h]
  rw [← IsAffineOpen.isoSpec_inv_ι, Category.assoc, hι, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.localMap, ← (hP i).isoSpec_hom, Iso.inv_hom_id_assoc]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.LocalMaps
