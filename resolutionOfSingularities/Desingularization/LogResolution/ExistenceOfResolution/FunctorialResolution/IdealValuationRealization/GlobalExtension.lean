import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.ComplementVanishingIdeals
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.GlobalExtension
open AlgebraicGeometry CategoryTheory Scheme.IdealSheafData

universe u

section

variable {X : Scheme.{u}}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.exists_finset_affineOpens_iSup_eq_top [CompactSpace X] :
    ∃ t : Finset X.affineOpens, ⨆ i : t, (i.1 : X.affineOpens).1 = ⊤ := by
  have hcov : (Set.univ : Set X) ⊆ ⋃ V : X.affineOpens, (V.1 : Set X) := by
    intro x _
    obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    exact Set.mem_iUnion.2 ⟨⟨V, hV⟩, hxV⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun V : X.affineOpens => (V.1 : Set X))
    (fun V => V.1.isOpen) hcov
  refine ⟨t, ?_⟩
  ext x
  simp only [TopologicalSpace.Opens.coe_top, Set.mem_univ, iff_true]
  obtain ⟨V, hV, hx⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
  exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨V, hV⟩, hx⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.exists_pow_mul_le_of_le_on_affine_global [CompactSpace X] (hN : ∀ V : X.affineOpens, IsNoetherianRing Γ(X, V)) (U : X.affineOpens)
    {A B : X.IdealSheafData} (h : A.ideal U ≤ B.ideal U) : ∃ k : ℕ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.complementVanishingIdeal U.1 ^ k * A ≤ B := by
  obtain ⟨t, ht⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.exists_finset_affineOpens_iSup_eq_top (X := X)
  have hk : ∀ V : X.affineOpens, ∃ k : ℕ, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.complementVanishingIdeal U.1).ideal V ^ k * A.ideal V ≤ B.ideal V := fun V => by
    have := hN V
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.exists_pow_mul_le_of_le_on_affine U V h
  choose k hk using hk
  refine ⟨t.sup k, le_of_iSup_eq_top (fun i : t => (i.1 : X.affineOpens)) ht fun i => ?_⟩
  show (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.complementVanishingIdeal U.1).ideal i.1 ^ t.sup k * A.ideal i.1 ≤ B.ideal i.1
  exact le_trans (Ideal.mul_mono_left (Ideal.pow_le_pow_right (Finset.le_sup (f := k) i.2))) (hk i.1)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.exists_idealSheaf_extending [CompactSpace X] [QuasiSeparatedSpace X] (U : X.affineOpens) (a : Ideal Γ(X, U)) :
    ∃ A : X.IdealSheafData, A.ideal U = a := by
  have : QuasiCompact U.2.fromSpec := (quasiCompact_iff_compactSpace U.2.fromSpec).2 inferInstance
  have H : IsAffineOpen (U.2.fromSpec ⁻¹ᵁ U.1) := by
    rw [U.2.fromSpec_preimage_self]; exact isAffineOpen_top _
  let W₀ : (Spec Γ(X, U)).affineOpens := ⟨U.2.fromSpec ⁻¹ᵁ U.1, H⟩
  have hW : W₀.1 = ⊤ := U.2.fromSpec_preimage_self
  have hoi : IsOpenImmersion U.2.fromSpec := IsAffineOpen.isOpenImmersion_fromSpec _
  have hψ : IsIso (U.2.fromSpec.app U.1) := U.2.fromSpec.isIso_app U.1 (by rw [U.2.opensRange_fromSpec])
  let ψ := (U.2.fromSpec.app U.1).hom
  have hψb : Function.Bijective ψ := ConcreteCategory.bijective_of_isIso (U.2.fromSpec.app U.1)
  have hle : W₀.1 ≤ ⊤ := le_top
  have hres : IsIso ((Spec Γ(X, U)).presheaf.map (homOfLE hle).op) := by
    have e : (homOfLE hle) = eqToHom hW := Subsingleton.elim _ _
    rw [e]; infer_instance
  let res := ((Spec Γ(X, U)).presheaf.map (homOfLE hle).op).hom
  have hresb : Function.Surjective res :=
    (ConcreteCategory.bijective_of_isIso ((Spec Γ(X, U)).presheaf.map (homOfLE hle).op)).2
  let K : (Spec Γ(X, U)).IdealSheafData := equivOfIsAffine.symm ((a.map ψ).comap res)
  have hK : K.ideal W₀ = a.map ψ := by
    have e1 := K.map_ideal (U := W₀) (V := ⟨⊤, isAffineOpen_top _⟩) hle
    rw [← e1]
    have e2 : K.ideal ⟨⊤, isAffineOpen_top _⟩ = (a.map ψ).comap res := by
      have e3 := equivOfIsAffine_apply K
      rw [← e3]
      exact equivOfIsAffine.apply_symm_apply _
    rw [e2]
    exact Ideal.map_comap_of_surjective res hresb _
  refine ⟨K.map U.2.fromSpec, ?_⟩
  rw [ideal_map K U.2.fromSpec U H]
  change (K.ideal W₀).comap ψ = a
  rw [hK]
  exact Ideal.comap_map_of_bijective ψ hψb

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealValuationRealization.GlobalExtension
