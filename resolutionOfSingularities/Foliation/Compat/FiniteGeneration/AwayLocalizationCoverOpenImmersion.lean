import Foliation.Compat.FiniteGeneration.SubringAtlas
open AlgebraicGeometry CategoryTheory Limits
universe u
namespace Foliation.Compat.FiniteGeneration
section
variable {K : Type u} [Field K] {A C : Subring K} (hAC : A ≤ C)
lemma awayMap_bijective_of_pow_mul_mem (g : A) (hg : ∀ y ∈ C, ∃ n : ℕ, (g : K) ^ n * y ∈ A) :
    Function.Bijective (IsLocalization.Away.map (Localization.Away g)
      (Localization.Away (Subring.inclusion hAC g)) (Subring.inclusion hAC) g) := by
  have hv : ∀ x : A, ((Subring.inclusion hAC x : C) : K) = x := fun _ => rfl
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers g) x
    rw [IsLocalization.Away.map, IsLocalization.map_mk', IsLocalization.mk'_eq_zero_iff] at hx
    rw [IsLocalization.mk'_eq_zero_iff]
    obtain ⟨⟨_, k, rfl⟩, hk⟩ := hx
    refine ⟨⟨g ^ k, k, rfl⟩, ?_⟩
    apply Subtype.ext
    have hk' := congrArg (fun z : C => (z : K)) hk
    simpa [hv] using hk'
  · intro y
    obtain ⟨⟨c, ⟨_, m, rfl⟩⟩, rfl⟩ :=
      IsLocalization.mk'_surjective (Submonoid.powers (Subring.inclusion hAC g)) y
    obtain ⟨n, hn⟩ := hg c c.2
    refine ⟨IsLocalization.mk' (Localization.Away g) (⟨(g : K) ^ n * c, hn⟩ : A)
      (⟨g ^ (n + m), n + m, rfl⟩ : Submonoid.powers g), ?_⟩
    rw [IsLocalization.Away.map, IsLocalization.map_mk', IsLocalization.mk'_eq_iff_eq]
    congr 1
    apply Subtype.ext
    simp [hv]
    ring
open scoped TensorProduct in
lemma isOpenImmersion_pullback_away (g : A) (hg : ∀ y ∈ C, ∃ n : ℕ, (g : K) ^ n * y ∈ A) :
    IsOpenImmersion (pullback.snd (Spec.map (CommRingCat.ofHom (Subring.inclusion hAC)))
      (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away g))))) := by
  let _ : Algebra A C := (Subring.inclusion hAC).toAlgebra
  let L := Localization.Away g
  let CG := Localization.Away (Subring.inclusion hAC g)
  let α : C →ₐ[A] CG := { algebraMap C CG with commutes' := fun a => (IsScalarTower.algebraMap_apply A C CG a).symm }
  let β : L →ₐ[A] CG := { IsLocalization.Away.map L CG (Subring.inclusion hAC) g with
      commutes' := fun a => by
        show IsLocalization.Away.map L CG (Subring.inclusion hAC) g (algebraMap A L a) = _
        rw [IsLocalization.Away.map, IsLocalization.map_eq]
        exact (IsScalarTower.algebraMap_apply A C CG a).symm }
  have hcomp : ∀ z : L, Algebra.TensorProduct.lift α β (fun _ _ => Commute.all _ _)
      (Algebra.TensorProduct.includeRight z : C ⊗[A] L) =
        IsLocalization.Away.map L CG (Subring.inclusion hAC) g z := by
    intro z
    rw [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.lift_tmul, _root_.map_one, one_mul]
    rfl
  have hinj : Function.Injective (Algebra.TensorProduct.includeRight : L →ₐ[A] C ⊗[A] L) := by
    intro x y hxy
    apply (awayMap_bijective_of_pow_mul_mem hAC g hg).1
    have h := congrArg (Algebra.TensorProduct.lift α β (fun _ _ => Commute.all _ _)) hxy
    rwa [hcomp, hcomp] at h
  have hsurj : Function.Surjective (Algebra.TensorProduct.includeRight : L →ₐ[A] C ⊗[A] L) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | tmul c x =>
      obtain ⟨n, hn⟩ := hg c c.2
      let a' : A := ⟨(g : K) ^ n * c, hn⟩
      let s : Submonoid.powers g := ⟨g ^ n, n, rfl⟩
      refine ⟨IsLocalization.mk' L (1 : A) s * (a' • x), ?_⟩
      have h1 : a' • (1 : C) = (g ^ n) • c := by
        apply Subtype.ext
        simp [_root_.Algebra.smul_def, a', RingHom.algebraMap_toAlgebra]
      have h2 : (g ^ n) • (IsLocalization.mk' L (1 : A) s * x) = x := by
        rw [_root_.Algebra.smul_def, ← mul_assoc,
          show algebraMap A L (g ^ n) * IsLocalization.mk' L (1 : A) s = 1 from
            (IsLocalization.mk'_spec' L (1 : A) s).trans (_root_.map_one _), one_mul]
      rw [Algebra.TensorProduct.includeRight_apply]
      calc (1 : C) ⊗ₜ[A] (IsLocalization.mk' L (1 : A) s * (a' • x))
          = (1 : C) ⊗ₜ[A] (a' • (IsLocalization.mk' L (1 : A) s * x)) := by rw [mul_smul_comm]
        _ = (a' • (1 : C)) ⊗ₜ[A] (IsLocalization.mk' L (1 : A) s * x) := by
          rw [TensorProduct.smul_tmul]
        _ = ((g ^ n) • c) ⊗ₜ[A] (IsLocalization.mk' L (1 : A) s * x) := by rw [h1]
        _ = c ⊗ₜ[A] ((g ^ n) • (IsLocalization.mk' L (1 : A) s * x)) := by
          rw [TensorProduct.smul_tmul]
        _ = c ⊗ₜ[A] x := by rw [h2]
    | add z w hz hw =>
      obtain ⟨a, rfl⟩ := hz
      obtain ⟨b, rfl⟩ := hw
      exact ⟨a + b, map_add _ _ _⟩
  let e : L ≃+* C ⊗[A] L :=
    RingEquiv.ofBijective (Algebra.TensorProduct.includeRight : L →ₐ[A] C ⊗[A] L) ⟨hinj, hsurj⟩
  have hiso : IsIso (CommRingCat.ofHom
      ((Algebra.TensorProduct.includeRight : L →ₐ[A] C ⊗[A] L) : L →+* C ⊗[A] L)) :=
    e.toCommRingCatIso.isIso_hom
  show IsOpenImmersion (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap A C)))
      (Spec.map (CommRingCat.ofHom (algebraMap A L))))
  rw [← pullbackSpecIso_hom_snd A C L]
  infer_instance
end
theorem openImmersionOfAwayLocalizationCover : OpenImmersionOfAwayLocalizationCover.{u} := by
  intro K _ A C h
  obtain ⟨hAC, m, g, c, hgA, hcC, hsum, hloc⟩ := h
  have hv : ∀ x : A, ((Subring.inclusion hAC x : C) : K) = x := fun _ => rfl
  let gi : Fin m → A := fun l => ⟨g l, hgA l⟩
  set f : Spec (CommRingCat.of C) ⟶ Spec (CommRingCat.of A) :=
    Spec.map (CommRingCat.ofHom (Subring.inclusion hAC)) with hf
  let j : ∀ l, Spec (CommRingCat.of (Localization.Away (gi l))) ⟶ Spec (CommRingCat.of A) :=
    fun l => Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away (gi l))))
  have hj : ∀ l, IsOpenImmersion (j l) := fun l => IsOpenImmersion.of_isLocalization (gi l)
  have hpiece : ∀ l, IsOpenImmersion (pullback.snd f (j l)) := fun l =>
    isOpenImmersion_pullback_away hAC (gi l) (fun y hy => hloc y hy l)
  have hcov : ∀ x : Spec (CommRingCat.of C), ∃ l, f x ∈ Set.range (j l) := by
    intro x
    let p : PrimeSpectrum C := x
    by_contra hx
    simp only [not_exists] at hx
    have hmem : ∀ l, Subring.inclusion hAC (gi l) ∈ p.asIdeal := by
      intro l
      by_contra hnot
      have hb : PrimeSpectrum.comap (Subring.inclusion hAC) p ∈
          (PrimeSpectrum.basicOpen (gi l) : Set (PrimeSpectrum A)) := hnot
      rw [← PrimeSpectrum.localization_away_comap_range (Localization.Away (gi l)) (gi l)] at hb
      obtain ⟨y, hy⟩ := hb
      refine hx l ⟨y, ?_⟩
      show Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away (gi l)))) y =
        Spec.map (CommRingCat.ofHom (Subring.inclusion hAC)) x
      exact hy
    have h1 : (1 : C) ∈ p.asIdeal := by
      have hs : (1 : C) = ∑ l, (⟨c l, hcC l⟩ : C) * Subring.inclusion hAC (gi l) := by
        apply Subtype.ext
        simp [hv, gi, hsum]
      rw [hs]
      exact Ideal.sum_mem _ (fun l _ => Ideal.mul_mem_left _ _ (hmem l))
    exact p.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  let U : (Spec (CommRingCat.of A)).Opens := ⨆ l, (j l).opensRange
  have hjU : ∀ l, Set.range (j l) ⊆ Set.range U.ι := fun l => by
    rw [Scheme.Opens.range_ι]
    intro y hy
    exact TopologicalSpace.Opens.mem_iSup.mpr
      ⟨l, by rw [← SetLike.mem_coe, Scheme.Hom.coe_opensRange]; exact hy⟩
  have hfU : Set.range f ⊆ Set.range U.ι := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨l, hl⟩ := hcov x
    exact hjU l hl
  let h' : Spec (CommRingCat.of C) ⟶ U := IsOpenImmersion.lift U.ι f hfU
  have hh' : h' ≫ U.ι = f := IsOpenImmersion.lift_fac _ _ _
  let k : ∀ l, Spec (CommRingCat.of (Localization.Away (gi l))) ⟶ U :=
    fun l => IsOpenImmersion.lift U.ι (j l) (hjU l)
  have hk : ∀ l, k l ≫ U.ι = j l := fun l => IsOpenImmersion.lift_fac _ _ _
  have hkoi : ∀ l, IsOpenImmersion (k l) := fun l => by
    have : IsOpenImmersion (k l ≫ U.ι) := by rw [hk l]; exact hj l
    exact IsOpenImmersion.of_comp (k l) U.ι
  let 𝒰 : Scheme.OpenCover (U : Scheme.{u}) := Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) (Fin m)
    (fun l => Spec (CommRingCat.of (Localization.Away (gi l)))) k (by
      intro x
      have hx : U.ι x ∈ Set.range U.ι := ⟨x, rfl⟩
      rw [Scheme.Opens.range_ι] at hx
      obtain ⟨l, hl⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
      rw [← SetLike.mem_coe, Scheme.Hom.coe_opensRange] at hl
      obtain ⟨y, hy⟩ := hl
      refine ⟨l, y, U.ι.isOpenEmbedding.injective ?_⟩
      rw [← Scheme.Hom.comp_apply, hk l, hy]) (fun l => hkoi l)
  have hh'oi : IsOpenImmersion h' := by
    refine IsZariskiLocalAtTarget.of_openCover (P := @IsOpenImmersion) 𝒰 (fun l => ?_)
    show IsOpenImmersion (pullback.snd h' (k l))
    have he := IsLimit.conePointUniqueUpToIso_hom_comp
      (pullbackIsPullbackOfCompMono h' (k l) U.ι) (pullbackIsPullback (h' ≫ U.ι) (k l ≫ U.ι))
      WalkingCospan.right
    have hs : IsOpenImmersion (pullback.snd (h' ≫ U.ι) (k l ≫ U.ι)) := by
      rw [hh', hk l]; exact hpiece l
    have he' : ((pullbackIsPullbackOfCompMono h' (k l) U.ι).conePointUniqueUpToIso
        (pullbackIsPullback (h' ≫ U.ι) (k l ≫ U.ι))).hom ≫ pullback.snd (h' ≫ U.ι) (k l ≫ U.ι) =
        pullback.snd h' (k l) := he
    rw [← he']
    first
    | exact (MorphismProperty.cancel_left_of_respectsIso (P := @IsOpenImmersion) _ _).mpr hs
    | exact (MorphismProperty.cancel_left_of_respectsIso @IsOpenImmersion _ _).mpr hs
    | exact MorphismProperty.comp_mem _ _ _ (MorphismProperty.of_isIso _ _) hs
  show IsOpenImmersion f
  rw [← hh']
  infer_instance
end Foliation.Compat.FiniteGeneration
