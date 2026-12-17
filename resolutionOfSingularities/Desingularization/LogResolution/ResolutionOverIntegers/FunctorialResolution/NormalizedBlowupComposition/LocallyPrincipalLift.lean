import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.CompatibleValue
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.HironakaResolution.Blowup.BlowupOpenCover
universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution

namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.LocallyPrincipalLift

section

variable {T : Scheme.{u}}

theorem exists_ideal_eq_span_nonZeroDivisor_basicOpen (I : T.IdealSheafData) (V₀ : T.affineOpens) {f : Γ(T, V₀.1)}
    (hf : f ∈ nonZeroDivisors Γ(T, V₀.1)) (hI : I.ideal V₀ = Ideal.span {f}) (r : Γ(T, V₀.1))
    (W : T.affineOpens) (hW : W.1 = T.basicOpen r) :
    ∃ f' : Γ(T, W.1), f' ∈ nonZeroDivisors Γ(T, W.1) ∧ I.ideal W = Ideal.span {f'} := by
  obtain ⟨W, hWa⟩ := W
  obtain rfl : W = T.basicOpen r := hW
  have inst := V₀.2.isLocalization_basicOpen r
  refine ⟨algebraMap Γ(T, V₀.1) Γ(T, T.basicOpen r) f, algebraMap_mem_nonZeroDivisors_of_away r f (fun y hy => ?_), ?_⟩
  · rw [(mem_nonZeroDivisors_iff_left.mp hf) y hy, mul_zero]
  · have := I.map_ideal_basicOpen V₀ r
    rw [hI, Ideal.map_span, Set.image_singleton] at this
    exact this.symm

theorem isLocallyPrincipalNonZeroDivisor_top : IsLocallyPrincipalNonZeroDivisor (⊤ : T.IdealSheafData) := by
  intro x
  obtain ⟨U, hU⟩ := Scheme.exists_affineOpens_mem x
  exact ⟨U, 1, hU, Submonoid.one_mem _, by simp⟩

theorem isLocallyPrincipalNonZeroDivisor_mul {I J : T.IdealSheafData} (hI : IsLocallyPrincipalNonZeroDivisor I) (hJ : IsLocallyPrincipalNonZeroDivisor J) :
    IsLocallyPrincipalNonZeroDivisor (I * J) := by
  intro x
  obtain ⟨U₁, f₁, hx₁, hf₁, hI₁⟩ := hI x
  obtain ⟨U₂, f₂, hx₂, hf₂, hJ₂⟩ := hJ x
  obtain ⟨r₁, r₂, hr, hxr⟩ := exists_basicOpen_le_affine_inter U₁.2 U₂.2 x ⟨hx₁, hx₂⟩
  obtain ⟨g₁, hg₁, hIg⟩ := exists_ideal_eq_span_nonZeroDivisor_basicOpen I U₁ hf₁ hI₁ r₁ (T.affineBasicOpen r₁) rfl
  obtain ⟨g₂, hg₂, hJg⟩ := exists_ideal_eq_span_nonZeroDivisor_basicOpen J U₂ hf₂ hJ₂ r₂ (T.affineBasicOpen r₁) hr
  refine ⟨T.affineBasicOpen r₁, g₁ * g₂, hxr, Submonoid.mul_mem _ hg₁ hg₂, ?_⟩
  rw [Scheme.IdealSheafData.ideal_mul, Pi.mul_apply, hIg, hJg, Ideal.span_singleton_mul_span_singleton]

theorem isLocallyPrincipalNonZeroDivisor_right_of_mul {I J : T.IdealSheafData} (h : IsLocallyPrincipalNonZeroDivisor (I * J)) :
    IsLocallyPrincipalNonZeroDivisor J := by
  intro x
  obtain ⟨U, f, hx, hf, hMulEqSpan⟩ := h x
  obtain ⟨u, a, hu, haJ, hJa, hann⟩ :=
    exists_local_generator_of_mul_eq_span_singleton (T.presheaf.germ U.1 x hx).hom (I.ideal U) (J.ideal U) hf hMulEqSpan
  have hxu : x ∈ T.basicOpen u := (T.mem_basicOpen u x hx).mpr hu
  have inst := U.2.isLocalization_basicOpen u
  have hnz : algebraMap Γ(T, U.1) Γ(T, T.basicOpen u) a ∈ nonZeroDivisors Γ(T, T.basicOpen u) :=
    algebraMap_mem_nonZeroDivisors_of_away u a hann
  refine ⟨T.affineBasicOpen u, algebraMap Γ(T, U.1) Γ(T, T.basicOpen u) a, hxu, hnz, ?_⟩
  rw [← J.map_ideal_basicOpen U u]
  exact map_eq_span_singleton_of_away u (J.ideal U) a haJ hJa

end

section

variable {S N : Scheme.{u}} (ν : N ⟶ S) [IsAffineHom ν] (a : S.IdealSheafData)

theorem exists_mul_app_eq_app_of_mem_ideal
    (hmod : ∀ U : S.affineOpens, ∀ y ∈ (a.comap ν).ideal ⟨ν ⁻¹ᵁ U.1, U.2.preimage ν⟩,
      ∃ x ∈ a.ideal U, (ν.app U.1).hom x = y) (U : S.affineOpens) :
    ∀ b : Γ(N, ν ⁻¹ᵁ U.1), ∀ α ∈ a.ideal U, ∃ β ∈ a.ideal U,
      b * (ν.app U.1).hom α = (ν.app U.1).hom β := by
  intro b α hα
  have h1 : (ν.app U.1).hom α ∈ (a.comap ν).ideal ⟨ν ⁻¹ᵁ U.1, U.2.preimage ν⟩ := by
    rw [Scheme.Hom.app_eq_appLE]
    exact Scheme.IdealSheafData.appLE_mem_comap_ideal a ν U ⟨_, U.2.preimage ν⟩ le_rfl hα
  obtain ⟨β, hβ, e⟩ := hmod U _ (Ideal.mul_mem_left _ b h1)
  exact ⟨β, hβ, e.symm⟩

theorem exists_affineOpen_comap_ideal_eq_span_nonZeroDivisor {T : Scheme.{u}} (g : T ⟶ S) (hg : IsLocallyPrincipalNonZeroDivisor (a.comap g)) (t : T) :
    ∃ (U : S.affineOpens) (V : T.affineOpens) (_ : V.1 ≤ g ⁻¹ᵁ U.1) (f : Γ(T, V.1)),
      t ∈ V.1 ∧ f ∈ nonZeroDivisors Γ(T, V.1) ∧ (a.comap g).ideal V = Ideal.span {f} := by
  obtain ⟨U, hU⟩ := Scheme.exists_affineOpens_mem (g.base t)
  obtain ⟨V₀, f₀, ht, hf₀, hV₀⟩ := hg t
  obtain ⟨r, hr, htr⟩ := V₀.2.exists_basicOpen_le (V := g ⁻¹ᵁ U.1) ⟨t, hU⟩ ht
  obtain ⟨f', hf', hV⟩ := exists_ideal_eq_span_nonZeroDivisor_basicOpen _ V₀ hf₀ hV₀ r (T.affineBasicOpen r) rfl
  exact ⟨U, T.affineBasicOpen r, hr, f', htr, hf', hV⟩

theorem exists_lift_of_comap_ideal_eq_span (hinj : ∀ U : S.affineOpens, Function.Injective (ν.app U.1).hom)
    (hmod : ∀ U : S.affineOpens, ∀ y ∈ (a.comap ν).ideal ⟨ν ⁻¹ᵁ U.1, U.2.preimage ν⟩,
      ∃ x ∈ a.ideal U, (ν.app U.1).hom x = y)
    {T : Scheme.{u}} (g : T ⟶ S) (U : S.affineOpens) (V : T.affineOpens) (e : V.1 ≤ g ⁻¹ᵁ U.1)
    {f : Γ(T, V.1)} (hf : f ∈ nonZeroDivisors Γ(T, V.1)) (hV : (a.comap g).ideal V = Ideal.span {f}) :
    ∃ h : V.1.toScheme ⟶ N, h ≫ ν = V.1.ι ≫ g := by
  have h𝔞 : (a.ideal U).map (g.appLE U.1 V.1 e).hom = Ideal.span {f} := by
    rw [← Scheme.IdealSheafData.comap_ideal_eq_map_appLE a g U V e, hV]
  obtain ⟨φ, hφ⟩ := exists_ringHom_comp_eq (ν.app U.1).hom (g.appLE U.1 V.1 e).hom (a.ideal U) (hinj U)
    (exists_mul_app_eq_app_of_mem_ideal ν a hmod U) hf h𝔞
  have hN := U.2.preimage ν
  have hV2 : IsAffineOpen V.1 := V.2
  refine ⟨hV2.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom φ) ≫ hN.fromSpec, ?_⟩
  have h1 := IsAffineOpen.SpecMap_appLE_fromSpec ν U.2 hN le_rfl
  have h2 := IsAffineOpen.SpecMap_appLE_fromSpec g U.2 hV2 e
  have h3 : ν.appLE U.1 (ν ⁻¹ᵁ U.1) le_rfl ≫ CommRingCat.ofHom φ = g.appLE U.1 V.1 e := by
    apply CommRingCat.hom_ext
    rw [CommRingCat.hom_comp, CommRingCat.hom_ofHom, ← Scheme.Hom.app_eq_appLE]
    exact hφ
  rw [Category.assoc, Category.assoc, ← h1, ← Spec.map_comp_assoc, h3, h2,
    IsAffineOpen.isoSpec_hom_fromSpec_assoc]

theorem restrict_eq_of_comap_ideal_eq_span
    (hmod : ∀ U : S.affineOpens, ∀ y ∈ (a.comap ν).ideal ⟨ν ⁻¹ᵁ U.1, U.2.preimage ν⟩,
      ∃ x ∈ a.ideal U, (ν.app U.1).hom x = y)
    {T : Scheme.{u}} (h₁ h₂ : T ⟶ N) (g : T ⟶ S) (hg₁ : h₁ ≫ ν = g) (hg₂ : h₂ ≫ ν = g)
    (U : S.affineOpens) (V : T.affineOpens) (e : V.1 ≤ g ⁻¹ᵁ U.1)
    {f : Γ(T, V.1)} (hf : f ∈ nonZeroDivisors Γ(T, V.1)) (hV : (a.comap g).ideal V = Ideal.span {f}) :
    V.1.ι ≫ h₁ = V.1.ι ≫ h₂ := by
  have h𝔞 : (a.ideal U).map (g.appLE U.1 V.1 e).hom = Ideal.span {f} := by
    rw [← Scheme.IdealSheafData.comap_ideal_eq_map_appLE a g U V e, hV]
  have hN := U.2.preimage ν
  have key : ∀ h : T ⟶ N, h ≫ ν = g → ∃ e' : V.1 ≤ h ⁻¹ᵁ (ν ⁻¹ᵁ U.1),
      (h.appLE _ V.1 e').hom.comp (ν.app U.1).hom = (g.appLE U.1 V.1 e).hom := by
    intro h hh
    subst hh
    refine ⟨e, ?_⟩
    rw [Scheme.Hom.comp_appLE, CommRingCat.hom_comp]
  obtain ⟨e₁, k₁⟩ := key h₁ hg₁
  obtain ⟨e₂, k₂⟩ := key h₂ hg₂
  have hφ := ringHom_ext_of_comp_eq (ν.app U.1).hom (g.appLE U.1 V.1 e).hom (a.ideal U) (exists_mul_app_eq_app_of_mem_ideal ν a hmod U)
    hf h𝔞 _ _ k₁ k₂
  have hA : h₁.appLE _ V.1 e₁ = h₂.appLE _ V.1 e₂ := CommRingCat.hom_ext hφ
  have E₁ := IsAffineOpen.SpecMap_appLE_fromSpec h₁ hN V.2 e₁
  have E₂ := IsAffineOpen.SpecMap_appLE_fromSpec h₂ hN V.2 e₂
  rw [← IsAffineOpen.isoSpec_hom_fromSpec V.2, Category.assoc, Category.assoc, ← E₁, ← E₂, hA]

theorem lift_unique_of_isLocallyPrincipalNonZeroDivisor
    (hmod : ∀ U : S.affineOpens, ∀ y ∈ (a.comap ν).ideal ⟨ν ⁻¹ᵁ U.1, U.2.preimage ν⟩,
      ∃ x ∈ a.ideal U, (ν.app U.1).hom x = y)
    {T : Scheme.{u}} (g : T ⟶ S) (hg : IsLocallyPrincipalNonZeroDivisor (a.comap g)) (h₁ h₂ : T ⟶ N)
    (hg₁ : h₁ ≫ ν = g) (hg₂ : h₂ ≫ ν = g) : h₁ = h₂ := by
  refine Scheme.hom_ext_of_forall h₁ h₂ fun t => ?_
  obtain ⟨U, V, e, f, ht, hf, hV⟩ := exists_affineOpen_comap_ideal_eq_span_nonZeroDivisor a g hg t
  exact ⟨V.1, ht, restrict_eq_of_comap_ideal_eq_span ν a hmod h₁ h₂ g hg₁ hg₂ U V e hf hV⟩

theorem exists_lift_of_isLocallyPrincipalNonZeroDivisor (hinj : ∀ U : S.affineOpens, Function.Injective (ν.app U.1).hom)
    (hmod : ∀ U : S.affineOpens, ∀ y ∈ (a.comap ν).ideal ⟨ν ⁻¹ᵁ U.1, U.2.preimage ν⟩,
      ∃ x ∈ a.ideal U, (ν.app U.1).hom x = y)
    {T : Scheme.{u}} (g : T ⟶ S) (hg : IsLocallyPrincipalNonZeroDivisor (a.comap g)) : ∃ h : T ⟶ N, h ≫ ν = g := by
  choose U V e f ht hf hV using exists_affineOpen_comap_ideal_eq_span_nonZeroDivisor a g hg
  choose k hk using fun t => exists_lift_of_comap_ideal_eq_span ν a hinj hmod g (U t) (V t) (e t) (hf t) (hV t)
  let 𝒰 : T.OpenCover :=
    { I₀ := T, X i := (V i).1, f i := (V i).1.ι,
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        exact ⟨fun x ↦ ⟨x, by simpa using ht x⟩, inferInstance⟩ }
  have compat : ∀ i j, pullback.fst (𝒰.f i) (𝒰.f j) ≫ k i = pullback.snd (𝒰.f i) (𝒰.f j) ≫ k j := by
    intro i j
    have hEC : IsLocallyPrincipalNonZeroDivisor (a.comap (pullback.fst (𝒰.f i) (𝒰.f j) ≫ (V i).1.ι ≫ g)) := by
      rw [← Category.assoc, Scheme.IdealSheafData.comap_comp]
      exact Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor.comap_of_isOpenImmersion hg _
    refine lift_unique_of_isLocallyPrincipalNonZeroDivisor ν a hmod _ hEC _ _ ?_ ?_
    · rw [Category.assoc, hk i]
    · rw [Category.assoc, hk j, ← Category.assoc, ← pullback.condition, Category.assoc]
  refine ⟨𝒰.glueMorphisms k compat, 𝒰.hom_ext _ _ fun i => ?_⟩
  rw [Scheme.Cover.ι_glueMorphisms_assoc, hk i]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.LocallyPrincipalLift
