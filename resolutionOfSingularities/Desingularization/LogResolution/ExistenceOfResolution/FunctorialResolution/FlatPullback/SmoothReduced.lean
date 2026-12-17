import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FlatBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FlatBaseChangeSupplement
import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.SmoothReduced

open AlgebraicGeometry CategoryTheory TensorProduct

universe u

section

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.etale_isReduced {P E : Type u} [CommRing P] [CommRing E] [Algebra P E]
    [IsNoetherianRing P] [IsReduced P] [Algebra.Etale P E] : IsReduced E := by
  have hflat : Flat (Spec.map (CommRingCat.ofHom (algebraMap P E))) := by
    rw [Flat.SpecMap_iff]
    exact RingHom.flat_algebraMap_iff.mpr inferInstance
  have hgr : GeometricallyReduced (Spec.map (CommRingCat.ofHom (algebraMap P E))) := by
    rw [geometricallyReduced_iff, geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
    intro K _ _
    have h1 : _root_.IsReduced (K ⊗[P] E) :=
      Algebra.FormallyUnramified.isReduced_of_field K (K ⊗[P] E)
    have h2 : _root_.IsReduced (E ⊗[P] K) :=
      isReduced_of_injective ((Algebra.TensorProduct.comm P E K : E ⊗[P] K ≃ₐ[P] K ⊗[P] E) :
        E ⊗[P] K →+* K ⊗[P] E) (Algebra.TensorProduct.comm P E K).injective
    have h3 : AlgebraicGeometry.IsReduced (Spec (CommRingCat.of (E ⊗[P] K))) := inferInstance
    exact ObjectProperty.prop_of_iso (fun X : Scheme.{u} => AlgebraicGeometry.IsReduced X)
      (pullbackSpecIso P E K).symm h3
  have h4 : AlgebraicGeometry.IsReduced (Spec (CommRingCat.of E)) :=
    GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian
      (Spec.map (CommRingCat.ofHom (algebraMap P E)))
  exact (affine_isReduced_iff (CommRingCat.of E)).mp h4

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.smooth_isReduced_of_noetherian {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [IsNoetherianRing A] [IsReduced A] [Algebra.Smooth A B] : IsReduced B := by
  constructor
  intro x hx
  apply eq_zero_of_localization
  intro m hm
  have hp : m.IsPrime := hm.isPrime
  obtain ⟨f, hf, n, _, _, _⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := A) (p := m)
  have : _root_.IsReduced (Localization.Away f) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.etale_isReduced (P := MvPolynomial (Fin n) A) (E := Localization.Away f)
  have h0 : algebraMap B (Localization.Away f) x = 0 := (hx.map _).eq_zero
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers f) _ x).mp h0
  rw [IsLocalization.map_eq_zero_iff m.primeCompl]
  exact ⟨⟨f ^ k, fun h => hf (hp.mem_of_pow_mem _ h)⟩, hk⟩

private lemma range_map_mono {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] {S T : Subalgebra R A} (h : S ≤ T) :
    (Algebra.TensorProduct.map S.val (AlgHom.id R B)).range ≤
      (Algebra.TensorProduct.map T.val (AlgHom.id R B)).range := by
  rintro _ ⟨z, rfl⟩
  refine ⟨Algebra.TensorProduct.map (Subalgebra.inclusion h) (AlgHom.id R B) z, ?_⟩
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add y z hy hz => simp only [map_add, hy, hz]

private lemma exists_fg_mem_range {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (x : A ⊗[R] B) :
    ∃ A₁ : Subalgebra R A, A₁.FG ∧
      x ∈ (Algebra.TensorProduct.map A₁.val (AlgHom.id R B)).range := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨⊥, Subalgebra.fg_bot, zero_mem _⟩
  | tmul a b =>
    refine ⟨Algebra.adjoin R {a}, ⟨{a}, by simp⟩, ?_⟩
    exact ⟨(⟨a, Algebra.subset_adjoin (Set.mem_singleton a)⟩ : Algebra.adjoin R {a}) ⊗ₜ b,
      by simp⟩
  | add y z hy hz =>
    obtain ⟨A₁, h₁, hy⟩ := hy
    obtain ⟨A₂, h₂, hz⟩ := hz
    exact ⟨A₁ ⊔ A₂, h₁.sup h₂,
      add_mem (range_map_mono le_sup_left hy) (range_map_mono le_sup_right hz)⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.smooth_isReduced {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [IsReduced A] [Algebra.Smooth A B] : IsReduced B := by
  obtain ⟨A₀, B₀, _, _, hfg, hsm, ⟨e⟩⟩ := Algebra.Smooth.exists_subalgebra_fg ℤ A B
  have : IsNoetherianRing A₀ := by
    have : Algebra.FiniteType ℤ A₀ := (Subalgebra.fg_iff_finiteType A₀).mp hfg
    exact Algebra.FiniteType.isNoetherianRing ℤ A₀
  suffices h : _root_.IsReduced (A ⊗[A₀] B₀) from
    isReduced_of_injective (e : B →+* A ⊗[A₀] B₀) e.injective
  constructor
  intro x hx
  obtain ⟨A₁, hA₁, hx₁⟩ := exists_fg_mem_range x
  obtain ⟨y, rfl⟩ := (AlgHom.mem_range _).mp hx₁
  have : IsNoetherianRing A₁ := by
    have : Algebra.FiniteType A₀ A₁ := (Subalgebra.fg_iff_finiteType A₁).mp hA₁
    exact Algebra.FiniteType.isNoetherianRing A₀ A₁
  have : _root_.IsReduced A₁ := isReduced_of_injective A₁.val Subtype.val_injective
  have hinj : Function.Injective (Algebra.TensorProduct.map A₁.val (AlgHom.id A₀ B₀)) := by
    have h1 : (Algebra.TensorProduct.map A₁.val (AlgHom.id A₀ B₀)).toLinearMap =
        LinearMap.rTensor B₀ A₁.val.toLinearMap :=
      TensorProduct.ext' fun a b => by simp
    have h2 := Module.Flat.rTensor_preserves_injective_linearMap (M := B₀)
      A₁.val.toLinearMap Subtype.val_injective
    rw [← h1] at h2
    exact h2
  have hy : IsNilpotent y := by
    obtain ⟨n, hn⟩ := hx
    exact ⟨n, hinj (by rw [map_pow, hn, map_zero])⟩
  have : _root_.IsReduced (A₁ ⊗[A₀] B₀) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.smooth_isReduced_of_noetherian (A := A₁)
  rw [hy.eq_zero, map_zero]

private lemma isReduced_of_smooth_affine {Z W : Scheme.{u}} (g : Z ⟶ W) [IsAffine Z]
    [IsAffine W] [Smooth g] [AlgebraicGeometry.IsReduced W] : AlgebraicGeometry.IsReduced Z := by
  have h : (g.appTop).hom.Smooth :=
    (HasRingHomProperty.iff_of_isAffine (P := @Smooth) (f := g)).mp inferInstance
  let : Algebra Γ(W, ⊤) Γ(Z, ⊤) := (g.appTop).hom.toAlgebra
  have : Algebra.Smooth Γ(W, ⊤) Γ(Z, ⊤) := h
  have : _root_.IsReduced Γ(Z, ⊤) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.smooth_isReduced (A := Γ(W, ⊤)) (B := Γ(Z, ⊤))
  exact isReduced_of_isAffine_isReduced Z

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.smooth_isReduced' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ReducedOfSmooth.{u} := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ReducedOfSmooth
  intro X Y f _ _
  apply +allowSynthFailures @IsReduced.of_openCover (𝒰 := Y.affineCover.pullback₁ f)
  intro i
  have : IsOpenImmersion (Y.affineCover.f i) := Y.affineCover.map_prop i
  have : IsAffine (Y.affineCover.X i) := Scheme.isAffine_affineCover Y i
  have : AlgebraicGeometry.IsReduced (Y.affineCover.X i) :=
    isReduced_of_isOpenImmersion (Y.affineCover.f i)
  apply +allowSynthFailures @IsReduced.of_openCover
    (𝒰 := ((Y.affineCover.pullback₁ f).X i).affineCover)
  intro j
  have : IsOpenImmersion (((Y.affineCover.pullback₁ f).X i).affineCover.f j) :=
    ((Y.affineCover.pullback₁ f).X i).affineCover.map_prop j
  have h1 : Smooth (Limits.pullback.snd f (Y.affineCover.f i)) := inferInstance
  have h2 : Smooth (((Y.affineCover.pullback₁ f).X i).affineCover.f j) := inferInstance
  have h3 : Smooth
      (((Y.affineCover.pullback₁ f).X i).affineCover.f j ≫ Limits.pullback.snd f (Y.affineCover.f i)) :=
    MorphismProperty.comp_mem @Smooth _ _ h2 h1
  exact isReduced_of_smooth_affine
    (((Y.affineCover.pullback₁ f).X i).affineCover.f j ≫ Limits.pullback.snd f (Y.affineCover.f i))

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.SmoothReduced
