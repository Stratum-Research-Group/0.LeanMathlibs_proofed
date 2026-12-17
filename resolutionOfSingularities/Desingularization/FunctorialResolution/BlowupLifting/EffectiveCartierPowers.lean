import Desingularization.FunctorialResolution.BlowupLifting.LocalGenerators
import Desingularization.ResolutionByOneBlowup.ResolutionByOneBlowup
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.HironakaResolution.Blowup.BlowupOpenCover
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.SingleBlowup.BlowupResolutions

namespace Desingularization.FunctorialResolution.BlowupLifting

section

variable {T : Scheme.{u}}

theorem isEffectiveCartier_principal_on_basicOpen (I : T.IdealSheafData) (V₀ : T.affineOpens) {f : Γ(T, V₀.1)}
    (hf : f ∈ nonZeroDivisors Γ(T, V₀.1)) (hI : I.ideal V₀ = Ideal.span {f}) (r : Γ(T, V₀.1))
    (W : T.affineOpens) (hW : W.1 = T.basicOpen r) :
    ∃ f' : Γ(T, W.1), f' ∈ nonZeroDivisors Γ(T, W.1) ∧ I.ideal W = Ideal.span {f'} := by
  obtain ⟨W, hWa⟩ := W
  simp only at hW
  subst hW
  have hWeq : (⟨T.basicOpen r, hWa⟩ : T.affineOpens) = T.affineBasicOpen r := rfl
  rw [hWeq, ← I.map_ideal_basicOpen V₀ r, hI, Ideal.map_span, Set.image_singleton]
  refine ⟨_, ?_, rfl⟩
  haveI := V₀.2.isLocalization_basicOpen r
  exact algebraMap_mem_nonZeroDivisors_of_away (S := Γ(T, T.basicOpen r)) r f
    (fun y hy => by rw [(mem_nonZeroDivisors_iff_right.mp hf) y (by rw [mul_comm]; exact hy), mul_zero])

theorem isEffectiveCartier_top : Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor (⊤ : T.IdealSheafData) := by
  intro x
  obtain ⟨W, hW, hx, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := x) trivial
  refine ⟨⟨W, hW⟩, 1, hx, one_mem _, ?_⟩
  rw [Scheme.IdealSheafData.ideal_top, Pi.top_apply, Ideal.span_singleton_one]

theorem isEffectiveCartier_mul {I J : T.IdealSheafData} (hI : Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor I) (hJ : Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor J) :
    Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor (I * J) := by
  intro x
  obtain ⟨U₁, f, hx₁, hf, hU₁⟩ := hI x
  obtain ⟨U₂, g, hx₂, hg, hU₂⟩ := hJ x
  obtain ⟨r, s, hrs, hxr⟩ := exists_basicOpen_le_affine_inter U₁.2 U₂.2 x ⟨hx₁, hx₂⟩
  obtain ⟨f', hf', hIf⟩ :=
    isEffectiveCartier_principal_on_basicOpen I U₁ hf hU₁ r (T.affineBasicOpen r) rfl
  obtain ⟨g', hg', hJg⟩ :=
    isEffectiveCartier_principal_on_basicOpen J U₂ hg hU₂ s (T.affineBasicOpen r) hrs
  refine ⟨T.affineBasicOpen r, f' * g', hxr, mul_mem hf' hg', ?_⟩
  rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, hIf, hJg,
    Ideal.span_singleton_mul_span_singleton]

theorem isEffectiveCartier_pow {I : T.IdealSheafData} (hI : Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor I) (n : ℕ) :
    Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor (I ^ n) := by
  induction n with
  | zero => rw [pow_zero, Scheme.IdealSheafData.one_eq_top]; exact isEffectiveCartier_top
  | succ n ih => rw [pow_succ]; exact isEffectiveCartier_mul ih hI

theorem isEffectiveCartier_right_of_mul {I J : T.IdealSheafData} (h : Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor (I * J)) :
    Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor J := by
  intro x
  obtain ⟨U, f, hx, hf, hU⟩ := h x
  rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply] at hU
  obtain ⟨u, c, hu, hc, hgen, hann⟩ :=
    exists_local_generator_of_mul_eq_span (T.presheaf.germ U.1 x hx).hom (I.ideal U) (J.ideal U) hf hU
  have hxu : x ∈ T.basicOpen u := (T.mem_basicOpen u x hx).2 hu
  haveI := U.2.isLocalization_basicOpen u
  refine ⟨T.affineBasicOpen u, algebraMap Γ(T, U.1) Γ(T, T.basicOpen u) c, hxu,
    algebraMap_mem_nonZeroDivisors_of_away (S := Γ(T, T.basicOpen u)) u c hann, ?_⟩
  rw [← J.map_ideal_basicOpen U u]
  exact map_eq_span_of_away (S := Γ(T, T.basicOpen u)) u (J.ideal U) c hc hgen

end

section

variable {S N : Scheme.{u}} (ν : N ⟶ S) [IsAffineHom ν] (a : S.IdealSheafData)

theorem sections_smul_mem_ideal
    (hmod : ∀ U : S.affineOpens, ∀ y ∈ (a.comap ν).ideal ⟨ν ⁻¹ᵁ U.1, U.2.preimage ν⟩,
      ∃ x ∈ a.ideal U, (ν.app U.1).hom x = y) (U : S.affineOpens) :
    ∀ b : Γ(N, ν ⁻¹ᵁ U.1), ∀ α ∈ a.ideal U, ∃ β ∈ a.ideal U,
      b * (ν.app U.1).hom α = (ν.app U.1).hom β := by
  intro b α hα
  have h1 : (ν.app U.1).hom α ∈ (a.comap ν).ideal ⟨ν ⁻¹ᵁ U.1, U.2.preimage ν⟩ := by
    rw [Scheme.Hom.app_eq_appLE]
    exact a.appLE_mem_comap_ideal ν U _ _ hα
  obtain ⟨β, hβ, hβe⟩ := hmod U _ (Ideal.mul_mem_left _ b h1)
  exact ⟨β, hβ, hβe.symm⟩

theorem exists_affine_principal_nbhd {T : Scheme.{u}} (g : T ⟶ S) (hg : Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor (a.comap g)) (t : T) :
    ∃ (U : S.affineOpens) (V : T.affineOpens) (_ : V.1 ≤ g ⁻¹ᵁ U.1) (f : Γ(T, V.1)),
      t ∈ V.1 ∧ f ∈ nonZeroDivisors Γ(T, V.1) ∧ (a.comap g).ideal V = Ideal.span {f} := by
  obtain ⟨U, hU, htU, -⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := g.base t) trivial
  obtain ⟨V₀, f, ht, hf, hV₀⟩ := hg t
  obtain ⟨r, hr, htr⟩ := V₀.2.exists_basicOpen_le (V := g ⁻¹ᵁ U) ⟨t, htU⟩ ht
  obtain ⟨f', hf', hV⟩ :=
    isEffectiveCartier_principal_on_basicOpen (a.comap g) V₀ hf hV₀ r (T.affineBasicOpen r) rfl
  exact ⟨⟨U, hU⟩, T.affineBasicOpen r, hr, f', htr, hf', hV⟩

theorem lift_exists_on_affine (hinj : ∀ U : S.affineOpens, Function.Injective (ν.app U.1).hom)
    (hmod : ∀ U : S.affineOpens, ∀ y ∈ (a.comap ν).ideal ⟨ν ⁻¹ᵁ U.1, U.2.preimage ν⟩,
      ∃ x ∈ a.ideal U, (ν.app U.1).hom x = y)
    {T : Scheme.{u}} (g : T ⟶ S) (U : S.affineOpens) (V : T.affineOpens) (e : V.1 ≤ g ⁻¹ᵁ U.1)
    {f : Γ(T, V.1)} (hf : f ∈ nonZeroDivisors Γ(T, V.1)) (hV : (a.comap g).ideal V = Ideal.span {f}) :
    ∃ h : V.1.toScheme ⟶ N, h ≫ ν = V.1.ι ≫ g := by
  have hUa : IsAffineOpen U.1 := U.2
  have hVa : IsAffineOpen V.1 := V.2
  have hW : IsAffineOpen (ν ⁻¹ᵁ U.1) := hUa.preimage ν
  have hsm := sections_smul_mem_ideal ν a hmod U
  have hmap : Ideal.map (g.appLE U.1 V.1 e).hom (a.ideal U) = Ideal.span {f} := by
    rw [← hV, a.comap_ideal_eq_map_appLE g U V e]
  obtain ⟨φ, hφ⟩ := exists_ringHom_comp_eq (ν.app U.1).hom (g.appLE U.1 V.1 e).hom (a.ideal U)
    (hinj U) hsm hf hmap
  refine ⟨hVa.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom φ) ≫ hW.fromSpec, ?_⟩
  have hcomp : ν.appLE U.1 (ν ⁻¹ᵁ U.1) le_rfl ≫ CommRingCat.ofHom φ = g.appLE U.1 V.1 e := by
    ext1
    rw [CommRingCat.hom_comp, CommRingCat.hom_ofHom, ← Scheme.Hom.app_eq_appLE]
    exact hφ
  rw [Category.assoc, Category.assoc, ← IsAffineOpen.SpecMap_appLE_fromSpec ν hUa hW le_rfl,
    ← Spec.map_comp_assoc, hcomp, IsAffineOpen.SpecMap_appLE_fromSpec g hUa hVa e,
    ← Category.assoc, IsAffineOpen.isoSpec_hom_fromSpec]

theorem lift_unique_on_affine
    (hmod : ∀ U : S.affineOpens, ∀ y ∈ (a.comap ν).ideal ⟨ν ⁻¹ᵁ U.1, U.2.preimage ν⟩,
      ∃ x ∈ a.ideal U, (ν.app U.1).hom x = y)
    {T : Scheme.{u}} (h₁ h₂ : T ⟶ N) (g : T ⟶ S) (hg₁ : h₁ ≫ ν = g) (hg₂ : h₂ ≫ ν = g)
    (U : S.affineOpens) (V : T.affineOpens) (e : V.1 ≤ g ⁻¹ᵁ U.1)
    {f : Γ(T, V.1)} (hf : f ∈ nonZeroDivisors Γ(T, V.1)) (hV : (a.comap g).ideal V = Ideal.span {f}) :
    V.1.ι ≫ h₁ = V.1.ι ≫ h₂ := by
  have hUa : IsAffineOpen U.1 := U.2
  have hVa : IsAffineOpen V.1 := V.2
  have hW : IsAffineOpen (ν ⁻¹ᵁ U.1) := hUa.preimage ν
  have e₁ : V.1 ≤ h₁ ⁻¹ᵁ (ν ⁻¹ᵁ U.1) := by rw [← hg₁] at e; exact e
  have e₂ : V.1 ≤ h₂ ⁻¹ᵁ (ν ⁻¹ᵁ U.1) := by rw [← hg₂] at e; exact e
  have hsm := sections_smul_mem_ideal ν a hmod U
  have hmap : Ideal.map (g.appLE U.1 V.1 e).hom (a.ideal U) = Ideal.span {f} := by
    rw [← hV, a.comap_ideal_eq_map_appLE g U V e]
  have aux : ∀ (k : T ⟶ N) (g' : T ⟶ S) (_ : k ≫ ν = g') (e' : V.1 ≤ g' ⁻¹ᵁ U.1)
      (ek : V.1 ≤ k ⁻¹ᵁ (ν ⁻¹ᵁ U.1)),
      (k.appLE _ V.1 ek).hom.comp (ν.app U.1).hom = (g'.appLE U.1 V.1 e').hom := by
    rintro k _ rfl e' ek
    rw [Scheme.Hom.comp_appLE, CommRingCat.hom_comp]
  have key := ringHom_ext_of_map_eq_span (ν.app U.1).hom (g.appLE U.1 V.1 e).hom (a.ideal U) hsm hf
    hmap (h₁.appLE _ V.1 e₁).hom (h₂.appLE _ V.1 e₂).hom (aux h₁ g hg₁ e e₁) (aux h₂ g hg₂ e e₂)
  have hAB : h₁.appLE _ V.1 e₁ = h₂.appLE _ V.1 e₂ := CommRingCat.hom_ext key
  rw [← hVa.isoSpec_hom_fromSpec, Category.assoc, Category.assoc,
    ← IsAffineOpen.SpecMap_appLE_fromSpec h₁ hW hVa e₁,
    ← IsAffineOpen.SpecMap_appLE_fromSpec h₂ hW hVa e₂, hAB]

theorem lift_unique
    (hmod : ∀ U : S.affineOpens, ∀ y ∈ (a.comap ν).ideal ⟨ν ⁻¹ᵁ U.1, U.2.preimage ν⟩,
      ∃ x ∈ a.ideal U, (ν.app U.1).hom x = y)
    {T : Scheme.{u}} (g : T ⟶ S) (hg : Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor (a.comap g)) (h₁ h₂ : T ⟶ N)
    (hg₁ : h₁ ≫ ν = g) (hg₂ : h₂ ≫ ν = g) : h₁ = h₂ := by
  choose U V hle f ht hf hV using exists_affine_principal_nbhd a g hg
  have hcov : TopologicalSpace.IsOpenCover (fun t => (V t).1) :=
    TopologicalSpace.IsOpenCover.mk
      (eq_top_iff.2 fun t _ => TopologicalSpace.Opens.mem_iSup.2 ⟨t, ht t⟩)
  refine Scheme.Cover.hom_ext (T.openCoverOfIsOpenCover _ hcov) h₁ h₂ fun t => ?_
  exact lift_unique_on_affine ν a hmod h₁ h₂ g hg₁ hg₂ (U t) (V t) (hle t) (hf t) (hV t)

private theorem isLocallyGenerated_comap_openImmersion_aux {X Y : Scheme.{u}} {I : X.IdealSheafData}
    (hI : Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor I)
    (f : Y ⟶ X) [IsOpenImmersion f] :
    Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor (I.comap f) :=
  Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor.comap_of_isOpenImmersion hI f

theorem lift_exists (hinj : ∀ U : S.affineOpens, Function.Injective (ν.app U.1).hom)
    (hmod : ∀ U : S.affineOpens, ∀ y ∈ (a.comap ν).ideal ⟨ν ⁻¹ᵁ U.1, U.2.preimage ν⟩,
      ∃ x ∈ a.ideal U, (ν.app U.1).hom x = y)
    {T : Scheme.{u}} (g : T ⟶ S) (hg : Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor (a.comap g)) :
    ∃ h : T ⟶ N, h ≫ ν = g := by
  choose U V hle f ht hf hV using exists_affine_principal_nbhd a g hg
  have hcov : TopologicalSpace.IsOpenCover (fun t => (V t).1) :=
    TopologicalSpace.IsOpenCover.mk
      (eq_top_iff.2 fun t _ => TopologicalSpace.Opens.mem_iSup.2 ⟨t, ht t⟩)
  let 𝒰 := T.openCoverOfIsOpenCover _ hcov
  have hloc : ∀ i : 𝒰.I₀, ∃ k : 𝒰.X i ⟶ N, k ≫ ν = 𝒰.f i ≫ g := fun i =>
    lift_exists_on_affine ν a hinj hmod g (U i) (V i) (hle i) (hf i) (hV i)
  choose k hk using hloc
  have hcompat : ∀ x y, pullback.fst (𝒰.f x) (𝒰.f y) ≫ k x = pullback.snd (𝒰.f x) (𝒰.f y) ≫ k y := by
    intro x y
    refine lift_unique ν a hmod (pullback.fst (𝒰.f x) (𝒰.f y) ≫ 𝒰.f x ≫ g) ?_ _ _ ?_ ?_
    · rw [← Category.assoc, Scheme.IdealSheafData.comap_comp]
      exact isLocallyGenerated_comap_openImmersion_aux hg _
    · rw [Category.assoc, hk]
    · rw [Category.assoc, hk, ← pullback.condition_assoc]
  refine ⟨𝒰.glueMorphisms k hcompat, Scheme.Cover.hom_ext 𝒰 _ _ fun i => ?_⟩
  rw [Scheme.Cover.ι_glueMorphisms_assoc, hk]

end

end Desingularization.FunctorialResolution.BlowupLifting
