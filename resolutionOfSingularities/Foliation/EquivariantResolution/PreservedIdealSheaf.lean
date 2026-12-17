import Mathlib
import Foliation.EquivariantResolution.PreservedIdealSheafStatement
import Foliation.EquivariantResolution.DerivationPreservedIdeals
import Foliation.EquivariantResolution.QuotientDerivation

universe u

open AlgebraicGeometry CategoryTheory Opposite

namespace Foliation.EquivariantResolution

open Statement Hironaka

section Local

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (CommRingCat.of k)}

def PreservesOnAffine (θ : SchemeDerivation k X p) (I : X.IdealSheafData) (U : X.affineOpens) : Prop :=
  ∀ a ∈ I.ideal U, θ.der U a ∈ I.ideal U

theorem preservesOnAffine_mono (θ : SchemeDerivation k X p) (I : X.IdealSheafData) {W U : X.affineOpens}
    (h : W ≤ U) (hU : PreservesOnAffine θ I U) : PreservesOnAffine θ I W := by
  letI := sectionsAlgebra k p U.1
  letI := sectionsAlgebra k p W.1
  obtain ⟨D, hD⟩ := θ.isDerivation U
  obtain ⟨D', hD'⟩ := θ.isDerivation W
  have key := derivationPreservesIdeal_map D D' (X.presheaf.map (homOfLE h).op).hom
    (fun s => by rw [hD, hD']; exact θ.map_restrict U W h s) (I.ideal U)
    (by intro a ha; rw [hD]; exact hU a ha)
  rw [I.map_ideal h] at key
  intro a ha
  have := key a ha
  rwa [hD'] at this

theorem mem_ideal_of_locally_mem_basicOpen (I : X.IdealSheafData) (U : X.affineOpens) (c : Γ(X, U.1))
    (h : ∀ x ∈ U.1, ∃ f : Γ(X, U.1), x ∈ X.basicOpen f ∧
      (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom c ∈ I.ideal (X.affineBasicOpen f)) :
    c ∈ I.ideal U := by
  let S : Set Γ(X, U.1) := {f | (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom c ∈
    I.ideal (X.affineBasicOpen f)}
  have hS : Ideal.span S = ⊤ := by
    refine (U.2.self_le_iSup_basicOpen_iff).mp ?_
    intro x hx
    obtain ⟨f, hxf, hf⟩ := h x hx
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨f, hf⟩, hxf⟩
  refine Submodule.mem_of_span_eq_top_of_smul_pow_mem (I.ideal U) S hS c ?_
  rintro ⟨r, hr⟩
  have hloc := U.2.isLocalization_basicOpen r
  have hr' : algebraMap Γ(X, U.1) Γ(X, X.basicOpen r) c ∈
      (I.ideal U).map (algebraMap Γ(X, U.1) Γ(X, X.basicOpen r)) := by
    have e := I.map_ideal_basicOpen U r
    have hr2 : (X.presheaf.map (homOfLE (X.basicOpen_le r)).op).hom c ∈ I.ideal (X.affineBasicOpen r) := hr
    rw [← e] at hr2
    exact hr2
  obtain ⟨m, ⟨n, rfl⟩, hm⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers r) _ _ c).mp hr'
  exact ⟨n, by rw [smul_eq_mul]; exact hm⟩

theorem preserves_of_locally_preservesOnAffine (θ : SchemeDerivation k X p) (I : X.IdealSheafData)
    (h : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧ PreservesOnAffine θ I U) : θ.Preserves I := by
  intro U a ha
  apply mem_ideal_of_locally_mem_basicOpen I U
  intro x hx
  obtain ⟨V, hxV, hV⟩ := h x
  obtain ⟨f, g, hfg, hxf⟩ := exists_basicOpen_le_affine_inter U.2 V.2 x ⟨hx, hxV⟩
  refine ⟨f, hxf, ?_⟩
  have hWV : X.affineBasicOpen f ≤ V := by
    show X.basicOpen f ≤ V.1
    rw [hfg]
    exact X.basicOpen_le g
  have hW := preservesOnAffine_mono θ I hWV hV
  have hres := θ.map_restrict U (X.affineBasicOpen f) (X.basicOpen_le f) a
  have := hW _ (I.ideal_le_comap_ideal (X.affineBasicOpen_le f) ha)
  have key : ∀ y, y = θ.der (X.affineBasicOpen f) ((X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom a) →
      y ∈ I.ideal (X.affineBasicOpen f) := by
    rintro y rfl
    exact this
  exact key _ hres.symm

end Local

theorem preservedIdealSheafLattice : PreservedIdealSheafLattice.{u} := by
  intro k _ X p θ
  refine ⟨fun U a _ => Submodule.mem_top, fun U a ha => ?_, fun I J hI hJ => ⟨?_, ?_, ?_, ?_⟩⟩
  · letI := sectionsAlgebra k p U.1
    obtain ⟨D, hD⟩ := θ.isDerivation U
    have := derivationPreservesIdeal_bot D a ha
    rwa [hD] at this
  · intro U a ha
    letI := sectionsAlgebra k p U.1
    obtain ⟨D, hD⟩ := θ.isDerivation U
    have := derivationPreservesIdeal_sup D (I := I.ideal U) (J := J.ideal U) (by intro b hb; rw [hD]; exact hI U b hb)
      (by intro b hb; rw [hD]; exact hJ U b hb) a ha
    rwa [hD] at this
  · intro U a ha
    letI := sectionsAlgebra k p U.1
    obtain ⟨D, hD⟩ := θ.isDerivation U
    have := derivationPreservesIdeal_inf D (I := I.ideal U) (J := J.ideal U) (by intro b hb; rw [hD]; exact hI U b hb)
      (by intro b hb; rw [hD]; exact hJ U b hb) a ha
    rwa [hD] at this
  · intro U a ha
    letI := sectionsAlgebra k p U.1
    obtain ⟨D, hD⟩ := θ.isDerivation U
    have := derivationPreservesIdeal_mul D (I := I.ideal U) (J := J.ideal U) (by intro b hb; rw [hD]; exact hI U b hb)
      (by intro b hb; rw [hD]; exact hJ U b hb) a ha
    rwa [hD] at this
  · intro n U a ha
    letI := sectionsAlgebra k p U.1
    obtain ⟨D, hD⟩ := θ.isDerivation U
    have := derivationPreservesIdeal_pow D (I := I.ideal U) (by intro b hb; rw [hD]; exact hI U b hb) n a ha
    rwa [hD] at this

theorem preservesDerivIdealIterAndTuned : PreservesDerivIdealIterAndTuned.{u} := by
  intro k _ X p _ θ I hI
  refine ⟨fun r U a ha => ?_, fun m s U a ha => ?_⟩
  · letI := sectionsAlgebra k p U.1
    obtain ⟨D, hD⟩ := θ.isDerivation U
    rw [derivIdealSheafIter_ideal] at ha ⊢
    have := derivationPreservesIdeal_derivIdealIter D (J := I.ideal U) (by intro b hb; rw [hD]; exact hI U b hb) r a ha
    rwa [hD] at this
  · letI := sectionsAlgebra k p U.1
    obtain ⟨D, hD⟩ := θ.isDerivation U
    rw [tunedSheafIdealEqTunedIdeal k X p I m s U] at ha ⊢
    have := derivationPreservesIdeal_tunedIdeal D (J := I.ideal U) (by intro b hb; rw [hD]; exact hI U b hb) m s a ha
    rwa [hD] at this

theorem preservesTunedOfLocallyInMaxContactDer : PreservesTunedOfLocallyInMaxContactDer.{u} := by
  intro k _ X p _ W μ s η hη
  refine preserves_of_locally_preservesOnAffine η _ fun x => ?_
  obtain ⟨U, hxU, n, a, d, ha, hd, hsum⟩ := hη x
  refine ⟨U, hxU, fun b hb => ?_⟩
  letI := sectionsAlgebra k p U.1
  rw [tunedSheafIdealEqTunedIdeal k X p W μ s U] at hb ⊢
  rw [hsum]
  refine Ideal.sum_mem _ fun l _ => ?_
  obtain ⟨D, hD⟩ := hd l
  have hal : a l ∈ derivIdealIter k (μ - 1) (W.ideal U) := by
    have := ha l
    rwa [derivIdealSheafIter_ideal] at this
  have := (maxContactInequality k Γ(X, U.1) (W.ideal U) μ s).2 (a l) hal D b hb
  rw [Derivation.smul_apply, smul_eq_mul, hD] at this
  exact this

section Closure

variable {X : Scheme.{u}} (V : X.Opens) (J : V.toScheme.IdealSheafData)

theorem mem_ker_subschemeι_comp_ι_iff [QuasiCompact (J.subschemeι ≫ V.ι)] (U : X.affineOpens) (a : Γ(X, U.1)) :
    a ∈ (J.subschemeι ≫ V.ι).ker.ideal U ↔
      ∀ (W : V.toScheme.affineOpens) (h : W.1 ≤ V.ι ⁻¹ᵁ U.1), (V.ι.appLE U.1 W.1 h).hom a ∈ J.ideal W := by
  have hg : ∀ (W : V.toScheme.affineOpens) (b : Γ(V.toScheme, W.1)),
      (J.subschemeι.app W.1).hom b = 0 ↔ b ∈ J.ideal W := by
    intro W b
    rw [← J.ker_subschemeι_app W, RingHom.mem_ker]
  have hres : ∀ (W : V.toScheme.affineOpens) (h : W.1 ≤ V.ι ⁻¹ᵁ U.1)
      (hle : J.subschemeι ⁻¹ᵁ W.1 ≤ J.subschemeι ⁻¹ᵁ (V.ι ⁻¹ᵁ U.1)),
      (J.subscheme.presheaf.map (homOfLE hle).op).hom (((J.subschemeι ≫ V.ι).app U.1).hom a) =
        (J.subschemeι.app W.1).hom ((V.ι.appLE U.1 W.1 h).hom a) := by
    intro W h hle
    have nat := J.subschemeι.naturality (homOfLE h).op
    have e2 := congrArg (fun φ => φ.hom ((V.ι.app U.1).hom a)) nat
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at e2
    rw [Scheme.Hom.comp_app]
    exact e2.symm
  rw [Scheme.Hom.ker_apply, RingHom.mem_ker]
  constructor
  · intro h0 W h
    have hle : J.subschemeι ⁻¹ᵁ W.1 ≤ J.subschemeι ⁻¹ᵁ (V.ι ⁻¹ᵁ U.1) := fun y hy => h hy
    rw [← hg, ← hres W h hle, h0]
    exact map_zero _
  · intro hW
    apply J.subscheme.IsSheaf.section_ext
    intro z hz
    obtain ⟨_, ⟨W, hW', rfl⟩, hzW, hWU⟩ :=
      V.toScheme.isBasis_affineOpens.exists_subset_of_mem_open hz (V.ι ⁻¹ᵁ U.1).2
    have hWU' : W ≤ V.ι ⁻¹ᵁ U.1 := hWU
    have hle : J.subschemeι ⁻¹ᵁ W ≤ J.subschemeι ⁻¹ᵁ (V.ι ⁻¹ᵁ U.1) := fun y hy => hWU' hy
    refine ⟨J.subschemeι ⁻¹ᵁ W, hle, hzW, ?_⟩
    refine (hres ⟨W, hW'⟩ hWU' hle).trans ?_
    rw [(hg ⟨W, hW'⟩ _).mpr (hW ⟨W, hW'⟩ hWU')]
    exact (map_zero _).symm

end Closure

theorem preservesClosureOfOpenSubscheme : PreservesClosureOfOpenSubscheme.{u} := by
  intro k _ X p θ V θV J hL hJ hqc U a ha
  rw [mem_ker_subschemeι_comp_ι_iff V J U] at ha ⊢
  intro W h
  rw [← hL U W h a]
  exact hJ W _ (ha W h)

end Foliation.EquivariantResolution
