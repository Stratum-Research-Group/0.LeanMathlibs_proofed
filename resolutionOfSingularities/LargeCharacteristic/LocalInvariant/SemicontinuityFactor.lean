import LargeCharacteristic.LocalInvariant.PrimeCompletion
import LargeCharacteristic.LocalInvariant.Defs
import LargeCharacteristic.Foundations.FiniteAlgebraProduct
import LargeCharacteristic.Foundations.FiniteAlgebraRank
import LargeCharacteristic.Foundations.Cohen
import LargeCharacteristic.LocalInvariant.SemicontinuityFactorUnique

noncomputable section

namespace LargeCharacteristic

open IsLocalRing MvPowerSeries
open scoped TensorProduct

namespace LocalInvariant

universe u

private theorem primeFactor_embed {R M : Type*} [CommRing R] [IsDomain R] [AddCommGroup M]
    [Module R M] [Module.Finite R M] (hM : ∀ (r : R) (m : M), r • m = 0 → r = 0 ∨ m = 0) :
    ∃ (r : ℕ) (f : M →ₗ[R] (Fin r → R)), Function.Injective f := by
  classical
  let K := FractionRing R
  let j : M →ₗ[R] K ⊗[R] M := TensorProduct.mk R K M 1
  have hj : Function.Injective j := by
    intro a b hab
    obtain ⟨c, hc⟩ := IsLocalizedModule.exists_of_eq (S := nonZeroDivisors R)
      (f := TensorProduct.mk R K M 1) (x₁ := a) (x₂ := b) hab
    have hc' : (c : R) • (a - b) = 0 := by
      rw [smul_sub, sub_eq_zero]
      exact hc
    rcases hM _ _ hc' with h0 | h0
    · exact absurd h0 (nonZeroDivisors.ne_zero c.2)
    · exact sub_eq_zero.mp h0
  let r := Module.finrank K (K ⊗[R] M)
  let b := Module.finBasis K (K ⊗[R] M)
  let g : M →ₗ[R] (Fin r → K) := (b.equivFun.toLinearMap.restrictScalars R) ∘ₗ j
  have hg : Function.Injective g := b.equivFun.injective.comp hj
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := M)
  let T : Finset K := s.biUnion fun m => Finset.univ.image fun i => g m i
  obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors R) T
  let ℓ : (Fin r → R) →ₗ[R] (Fin r → K) := (Algebra.linearMap R K).compLeft (Fin r)
  have hℓ : Function.Injective ℓ := by
    intro a a' h
    funext i
    exact IsFractionRing.injective R K (congr_fun h i)
  let g' : M →ₗ[R] (Fin r → K) := (c : R) • g
  have hc0 : algebraMap R K (c : R) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors c.2
  have hg' : Function.Injective g' := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro m hm
    have h1 : (c : R) • g m = 0 := hm
    rw [← algebraMap_smul K (c : R) (g m), smul_eq_zero] at h1
    rcases h1 with h1 | h1
    · exact absurd h1 hc0
    · exact hg (h1.trans (map_zero g).symm)
  have hle : LinearMap.range g' ≤ LinearMap.range ℓ := by
    rw [LinearMap.range_eq_map, ← hs, Submodule.map_span_le]
    intro m hm
    have hi : ∀ i, ∃ a : R, algebraMap R K a = (c : R) • g m i := by
      intro i
      obtain ⟨a, ha⟩ := hc (g m i) (Finset.mem_biUnion.mpr ⟨m, hm, Finset.mem_image.mpr
        ⟨i, Finset.mem_univ _, rfl⟩⟩)
      exact ⟨a, ha⟩
    choose a ha using hi
    exact ⟨a, funext fun i => ha i⟩
  refine ⟨r, (LinearEquiv.ofInjective ℓ hℓ).symm.toLinearMap ∘ₗ
    (Submodule.inclusion hle) ∘ₗ g'.rangeRestrict, ?_⟩
  exact (LinearEquiv.ofInjective ℓ hℓ).symm.injective.comp
    ((Submodule.inclusion_injective hle).comp (fun a a' h => hg' (congrArg Subtype.val h)))

private theorem primeFactor_tensor_torsionFree {R R₂ M : Type*} [CommRing R] [IsDomain R]
    [CommRing R₂] [IsDomain R₂] [Algebra R R₂] [Module.Flat R R₂] [AddCommGroup M] [Module R M]
    [Module.Finite R M] (hM : ∀ (r : R) (m : M), r • m = 0 → r = 0 ∨ m = 0) (v : R₂)
    (e : R₂ ⊗[R] M) (h : v • e = 0) : v = 0 ∨ e = 0 := by
  classical
  obtain ⟨r, f, hf⟩ := primeFactor_embed hM
  let F : R₂ ⊗[R] M →ₗ[R₂] (Fin r → R₂) :=
    (TensorProduct.piScalarRight R R₂ R₂ (Fin r)).toLinearMap ∘ₗ f.baseChange R₂
  have hF : Function.Injective F := by
    refine (TensorProduct.piScalarRight R R₂ R₂ (Fin r)).injective.comp ?_
    rw [LinearMap.baseChange_eq_ltensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap f hf
  have h1 : v • F e = 0 := by rw [← map_smul, h, map_zero]
  by_cases hv : v = 0
  · exact Or.inl hv
  · right
    apply hF
    rw [map_zero]
    funext i
    have := congr_fun h1 i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at this
    exact this.resolve_left hv

private theorem primeFactor_isLocalHom {R S : Type*} [CommRing R] [IsLocalRing R] [CommRing S]
    [IsLocalRing S] (f : R →+* S) (h : ∀ a ∈ maximalIdeal R, f a ∈ maximalIdeal S) :
    IsLocalHom f := by
  refine ⟨fun a ha => ?_⟩
  by_contra hna
  have := h a ((mem_maximalIdeal a).mpr hna)
  exact (mem_maximalIdeal _).mp this ha

private theorem primeFactor_map_pow_le {R S : Type*} [CommRing R] [IsLocalRing R] [CommRing S]
    [IsLocalRing S] (f : R →+* S) [IsLocalHom f] (k : ℕ) :
    maximalIdeal R ^ k ≤ (maximalIdeal S ^ k).comap f := by
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]
  refine Ideal.pow_right_mono ?_ k
  rw [Ideal.map_le_iff_le_comap]
  intro a ha
  rw [Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff]
  exact fun hu => (mem_maximalIdeal a).mp ha (isUnit_of_map_unit f a hu)

private theorem primeFactor_completion_lift {A D₂ B : Type*} [CommRing A] [IsLocalRing A]
    [CommRing D₂] [IsLocalRing D₂] [CommRing B] [IsLocalRing B]
    [IsAdicComplete (maximalIdeal B) B] {ι : A →+* D₂} (hι : IsLocalCompletion ι)
    (l : A →+* B) [IsLocalHom l] :
    ∃ L : D₂ →+* B, L.comp ι = l ∧ IsLocalHom L := by
  have hinj : ∀ k, Function.Injective
      (Ideal.quotientMap (maximalIdeal D₂ ^ k) ι (hι.comap_pow k).ge) :=
    fun k => Ideal.quotientMap_injective' (hι.comap_pow k).le
  have hsurj : ∀ k, Function.Surjective
      (Ideal.quotientMap (maximalIdeal D₂ ^ k) ι (hι.comap_pow k).ge) := by
    intro k z
    obtain ⟨a, ha⟩ := hι.surjective_mod_pow k z
    exact ⟨Ideal.Quotient.mk _ a, by rw [Ideal.quotientMap_mk]; exact ha⟩
  let e : ∀ k, (A ⧸ maximalIdeal A ^ k) ≃+* (D₂ ⧸ maximalIdeal D₂ ^ k) := fun k =>
    RingEquiv.ofBijective _ ⟨hinj k, hsurj k⟩
  have he : ∀ k a, (e k).symm (Ideal.Quotient.mk _ (ι a)) = Ideal.Quotient.mk _ a := by
    intro k a
    rw [RingEquiv.symm_apply_eq]
    show _ = Ideal.quotientMap (maximalIdeal D₂ ^ k) ι (hι.comap_pow k).ge (Ideal.Quotient.mk _ a)
    rw [Ideal.quotientMap_mk]
  let f : ∀ k, D₂ →+* B ⧸ maximalIdeal B ^ k := fun k =>
    (Ideal.quotientMap (maximalIdeal B ^ k) l (primeFactor_map_pow_le l k)).comp
      ((e k).symm.toRingHom.comp (Ideal.Quotient.mk _))
  have hf_apply : ∀ k z a, z - ι a ∈ maximalIdeal D₂ ^ k →
      f k z = Ideal.Quotient.mk _ (l a) := by
    intro k z a hza
    have hz : Ideal.Quotient.mk (maximalIdeal D₂ ^ k) z = Ideal.Quotient.mk _ (ι a) :=
      Ideal.Quotient.eq.mpr hza
    simp only [f, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, hz, he,
      Ideal.quotientMap_mk]
  have hex : ∀ k z, ∃ a, z - ι a ∈ maximalIdeal D₂ ^ k := by
    intro k z
    obtain ⟨a, ha⟩ := hι.surjective_mod_pow k (Ideal.Quotient.mk _ z)
    rw [RingHom.comp_apply] at ha
    exact ⟨a, Ideal.Quotient.eq.mp ha.symm⟩
  have hcompat : ∀ {m k : ℕ} (hle : m ≤ k),
      (Ideal.Quotient.factorPow (maximalIdeal B) hle).comp (f k) = f m := by
    intro m k hle
    ext z
    obtain ⟨a, ha⟩ := hex k z
    rw [RingHom.comp_apply, hf_apply k z a ha, hf_apply m z a (Ideal.pow_le_pow_right hle ha)]
    rfl
  let L := IsAdicComplete.liftRingHom (maximalIdeal B) f hcompat
  have hL : ∀ k z, Ideal.Quotient.mk (maximalIdeal B ^ k) (L z) = f k z :=
    fun k z => IsAdicComplete.mk_liftRingHom _ f hcompat k z
  have hsep : ∀ b b' : B, (∀ k, b - b' ∈ maximalIdeal B ^ k) → b = b' := by
    intro b b' h
    refine sub_eq_zero.mp (IsHausdorff.haus' (I := maximalIdeal B) (b - b') fun k => ?_)
    rw [SModEq.zero, Ideal.smul_eq_mul, Ideal.mul_top]
    exact h k
  refine ⟨L, ?_, primeFactor_isLocalHom L fun z hz => ?_⟩
  · ext a
    refine hsep _ _ fun k => ?_
    rw [← Ideal.Quotient.eq, RingHom.comp_apply, hL, hf_apply k (ι a) a (by rw [sub_self]; exact zero_mem _)]
  · have h1 := hL 1 z
    rw [hf_apply 1 z 0 (by rw [map_zero, sub_zero, pow_one]; exact hz), map_zero, map_zero,
      Ideal.Quotient.eq_zero_iff_mem, pow_one] at h1
    exact h1

private theorem primeFactor_completion_ext {A D₂ : Type*} [CommRing A] [IsLocalRing A]
    [CommRing D₂] [IsLocalRing D₂] {ι : A →+* D₂} (hι : IsLocalCompletion ι)
    (F : D₂ →+* D₂) [IsLocalHom F] (hF : F.comp ι = ι) : F = RingHom.id D₂ := by
  have := hι.isAdicComplete
  ext z
  rw [RingHom.id_apply, ← sub_eq_zero]
  refine IsHausdorff.haus' (I := maximalIdeal D₂) _ fun k => ?_
  rw [SModEq.zero, Ideal.smul_eq_mul, Ideal.mul_top]
  obtain ⟨a, ha⟩ := hι.surjective_mod_pow k (Ideal.Quotient.mk _ z)
  rw [RingHom.comp_apply] at ha
  have hza : z - ι a ∈ maximalIdeal D₂ ^ k := Ideal.Quotient.eq.mp ha.symm
  have hFa : F (ι a) = ι a := RingHom.congr_fun hF a
  have hsub : F z - z = F (z - ι a) - (z - ι a) := by rw [map_sub, hFa]; ring
  rw [hsub]
  exact Ideal.sub_mem _ (primeFactor_map_pow_le F k hza) hza

private theorem primeFactor_mem_of_mul {R : Type*} [CommRing R] [IsLocalRing R] {x u w : R}
    (h : x * u = w) (hu : IsUnit u) (hw : w ∈ maximalIdeal R) : x ∈ maximalIdeal R := by
  by_contra hx
  rw [mem_maximalIdeal, mem_nonunits_iff, not_not] at hx
  exact (mem_maximalIdeal _).mp hw (h ▸ hx.mul hu)

private theorem primeFactor_lift_isLocalHom {R B : Type*} [CommRing R] [CommRing B] [IsLocalRing B]
    (P : Ideal R) [P.IsPrime] (g : R →+* B) (hg : ∀ s : P.primeCompl, IsUnit (g s))
    (hP : ∀ r ∈ P, g r ∈ maximalIdeal B) :
    IsLocalHom (IsLocalization.lift (M := P.primeCompl) (S := Localization.AtPrime P) hg) := by
  refine primeFactor_isLocalHom _ fun a ha => ?_
  obtain ⟨⟨x, s⟩, hxs⟩ := IsLocalization.mk'_surjective P.primeCompl a
  subst hxs
  rw [IsLocalization.AtPrime.mk'_mem_maximal_iff (Localization.AtPrime P) P] at ha
  refine primeFactor_mem_of_mul (u := g s) ?_ (hg s) (hP x ha)
  rw [mul_comm]
  exact ((IsLocalization.lift_mk'_spec (M := P.primeCompl) (S := Localization.AtPrime P) hg
    x _ s).mp rfl).symm

section Generic

variable {V V₂ D D₂ : Type u} [CommRing V] [CommRing V₂] [IsLocalRing V₂] [CommRing D]
  [CommRing D₂] [IsLocalRing D₂] [Algebra V V₂] [Algebra V D]

private theorem primeFactor_factor [IsNoetherianRing V₂] [IsAdicComplete (maximalIdeal V₂) V₂]
    [Module.Finite V₂ (V₂ ⊗[V] D)] (y : Ideal D) [y.IsPrime]
    {ι : Localization.AtPrime y →+* D₂} (hι : IsLocalCompletion ι) (β : V₂ →+* D₂)
    [IsLocalHom β] (psi : V₂ ⊗[V] D →+* D₂)
    (hpsi : ∀ v d, psi (v ⊗ₜ d) = β v * ι (algebraMap D _ d))
    (hext : ∀ (B : Type u) [CommRing B] [IsLocalRing B] [IsHausdorff (maximalIdeal B) B]
      (β₁ β₂ : V₂ →+* B), IsLocalHom β₁ → IsLocalHom β₂ →
        β₁.comp (algebraMap V V₂) = β₂.comp (algebraMap V V₂) → β₁ = β₂) :
    ((maximalIdeal D₂).comap psi).IsMaximal ∧
    ∃ Ψ' : Localization.AtPrime ((maximalIdeal D₂).comap psi) →+* D₂,
      Function.Bijective Ψ' ∧ ∀ e, Ψ' (algebraMap _ _ e) = psi e := by
  set n₀ := (maximalIdeal D₂).comap psi with hn₀
  have hmem : ∀ e, e ∈ n₀ ↔ psi e ∈ maximalIdeal D₂ := fun e => Iff.rfl
  have hpsiV : ∀ v, psi (algebraMap V₂ (V₂ ⊗[V] D) v) = β v := by
    intro v
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, hpsi,
      map_one, map_one, mul_one]
  have h1d : ∀ d, psi (1 ⊗ₜ d) = ι (algebraMap D _ d) := fun d => by rw [hpsi, map_one, one_mul]
  have htm : ∀ a : V, (algebraMap V V₂ a ⊗ₜ[V] (1 : D)) = 1 ⊗ₜ (algebraMap V D a) := by
    intro a
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  have hβmax : ∀ v, β v ∈ maximalIdeal D₂ ↔ v ∈ maximalIdeal V₂ := by
    intro v
    rw [mem_maximalIdeal, mem_nonunits_iff, mem_maximalIdeal, mem_nonunits_iff]
    exact ⟨fun h hu => h (hu.map β), fun h hu => h (isUnit_of_map_unit β v hu)⟩
  have hmax : n₀.IsMaximal := by
    have hc : Ideal.under V₂ n₀ = maximalIdeal V₂ := by
      ext v
      rw [Ideal.mem_under, hmem, hpsiV, hβmax]
    exact Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := V₂) n₀
      (by rw [hc]; infer_instance)
  refine ⟨hmax, ?_⟩
  let mE : MaximalSpectrum (V₂ ⊗[V] D) := ⟨n₀, hmax⟩
  have hBc : IsAdicComplete (maximalIdeal (Localization.AtPrime n₀)) (Localization.AtPrime n₀) :=
    finiteAlgebra_localization_isAdicComplete (V := V₂) mE
  have hunit : ∀ e ∉ n₀, IsUnit (psi e) := fun e he => by
    by_contra h
    exact he ((mem_maximalIdeal _).mpr h)
  let Ψ' : Localization.AtPrime n₀ →+* D₂ :=
    IsLocalization.lift (M := n₀.primeCompl) (S := Localization.AtPrime n₀) (g := psi)
      fun s => hunit s.1 s.2
  have hΨ' : ∀ e, Ψ' (algebraMap _ (Localization.AtPrime n₀) e) = psi e :=
    IsLocalization.lift_eq _
  have hyunit : ∀ s : y.primeCompl, IsUnit (((algebraMap _ (Localization.AtPrime n₀)).comp
      (Algebra.TensorProduct.includeRight : D →ₐ[V] V₂ ⊗[V] D).toRingHom) s) := by
    intro s
    refine IsLocalization.map_units (Localization.AtPrime n₀) (⟨1 ⊗ₜ (s : D), ?_⟩ : n₀.primeCompl)
    show (1 ⊗ₜ (s : D)) ∉ n₀
    rw [hmem, h1d]
    exact fun h => (mem_maximalIdeal _).mp h
      ((IsLocalization.map_units (Localization.AtPrime y) s).map ι)
  let l : Localization.AtPrime y →+* Localization.AtPrime n₀ :=
    IsLocalization.lift (M := y.primeCompl) hyunit
  have hl : ∀ d, l (algebraMap D _ d) = algebraMap (V₂ ⊗[V] D) (Localization.AtPrime n₀) ((1 : V₂) ⊗ₜ[V] d) :=
    fun d => IsLocalization.lift_eq _ d
  have hloc_l : IsLocalHom l := by
    refine primeFactor_lift_isLocalHom y _ hyunit fun d hd => ?_
    show algebraMap (V₂ ⊗[V] D) (Localization.AtPrime n₀) ((1 : V₂) ⊗ₜ[V] d) ∈ _
    rw [IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime n₀) n₀, hmem, h1d]
    have h : algebraMap D (Localization.AtPrime y) d ∈ maximalIdeal (Localization.AtPrime y) :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime y) y d).mpr hd
    rw [← pow_one (maximalIdeal (Localization.AtPrime y)), ← hι.comap_pow 1] at h
    rw [Ideal.mem_comap, pow_one] at h
    exact h
  have hloc_Ψ : IsLocalHom Ψ' :=
    primeFactor_lift_isLocalHom n₀ psi (fun s => hunit s.1 s.2) fun e he => he
  obtain ⟨Λ, hΛι, hΛloc⟩ := primeFactor_completion_lift hι l
  have hΛΨ : Λ.comp Ψ' = RingHom.id _ := by
    apply IsLocalization.ringHom_ext n₀.primeCompl
    rw [RingHom.id_comp]
    have hΛd : ∀ d, Λ (ι (algebraMap D _ d)) = algebraMap (V₂ ⊗[V] D) (Localization.AtPrime n₀) ((1 : V₂) ⊗ₜ[V] d) :=
      fun d => by rw [← RingHom.comp_apply, hΛι, hl]
    have hV : ((Λ.comp Ψ').comp (algebraMap _ (Localization.AtPrime n₀))).comp
        (algebraMap V₂ (V₂ ⊗[V] D)) =
        (algebraMap _ (Localization.AtPrime n₀)).comp (algebraMap V₂ (V₂ ⊗[V] D)) := by
      have hΛβ : ((Λ.comp Ψ').comp (algebraMap _ (Localization.AtPrime n₀))).comp
          (algebraMap V₂ (V₂ ⊗[V] D)) = Λ.comp β := by
        refine RingHom.ext fun v => ?_
        simp only [RingHom.comp_apply, hΨ', hpsiV]
      refine hext (Localization.AtPrime n₀) _ _ (by rw [hΛβ]; infer_instance)
        (primeFactor_isLocalHom _ fun v hv => ?_) ?_
      · rw [RingHom.comp_apply, IsLocalization.AtPrime.to_map_mem_maximal_iff
          (Localization.AtPrime n₀) n₀, hmem, hpsiV, hβmax]
        exact hv
      · rw [hΛβ]
        refine RingHom.ext fun a => ?_
        have hβa : β (algebraMap V V₂ a) = ι (algebraMap D _ (algebraMap V D a)) := by
          rw [← hpsiV, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
            RingHom.id_apply, htm, h1d]
        simp only [RingHom.comp_apply, hβa, hΛd, Algebra.TensorProduct.algebraMap_apply,
          Algebra.algebraMap_self, RingHom.id_apply, htm]
    refine RingHom.ext fun e => ?_
    induction e using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | tmul v d =>
      have hvd : v ⊗ₜ[V] d = algebraMap V₂ (V₂ ⊗[V] D) v * (1 ⊗ₜ d) := by
        rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
          Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [hvd, map_mul, map_mul]
      congr 1
      · exact RingHom.congr_fun hV v
      · simp only [RingHom.comp_apply, hΨ', h1d, hΛd]
    | add x z hx hz => rw [map_add, map_add, hx, hz]
  have hΨΛ : Ψ'.comp Λ = RingHom.id D₂ := by
    have : IsLocalHom (Ψ'.comp Λ) := by infer_instance
    apply primeFactor_completion_ext hι
    rw [RingHom.comp_assoc, hΛι]
    apply IsLocalization.ringHom_ext y.primeCompl
    refine RingHom.ext fun d => ?_
    simp only [RingHom.comp_apply, hl, hΨ', h1d]
  refine ⟨Ψ', ⟨fun b b' h => ?_, fun z => ⟨Λ z, RingHom.congr_fun hΨΛ z⟩⟩, hΨ'⟩
  have := congrArg Λ h
  rwa [← RingHom.comp_apply, hΛΨ, ← RingHom.comp_apply, hΛΨ] at this

end Generic

private theorem primeFactor_genericCharpoly_equiv {R E E' : Type*} [CommRing R] [IsDomain R]
    [CommRing E] [Algebra R E] [Module.Finite R E] [CommRing E'] [Algebra R E']
    [Module.Finite R E'] (f : E ≃ₐ[R] E') (x : E) :
    genericCharpoly R E' (f x) = genericCharpoly R E x := by
  unfold genericCharpoly
  let F : FractionRing R ⊗[R] E ≃ₐ[FractionRing R] FractionRing R ⊗[R] E' :=
    Algebra.TensorProduct.congr AlgEquiv.refl f
  rw [← LinearEquiv.charpoly_conj F.toLinearEquiv]
  congr 1
  refine LinearMap.ext fun z => ?_
  have h1 : F ((1 : FractionRing R) ⊗ₜ[R] x) = (1 : FractionRing R) ⊗ₜ[R] f x := by
    simp [F]
  change ((1 : FractionRing R) ⊗ₜ[R] f x) * z = F (((1 : FractionRing R) ⊗ₜ[R] x) * F.symm z)
  rw [map_mul, h1, AlgEquiv.apply_symm_apply]

section Main

variable {V V₂ D D₂ : Type u} [CommRing V] [IsDomain V] [CommRing V₂] [IsDomain V₂]
  [IsLocalRing V₂] [IsNoetherianRing V₂] [IsAdicComplete (maximalIdeal V₂) V₂] [CommRing D]
  [CommRing D₂] [IsLocalRing D₂] [Algebra V V₂] [Algebra V D] [Module.Flat V V₂]
  [Module.Finite V D]

private theorem primeFactor_main (hinj : Function.Injective (algebraMap V V₂))
    (htf : ∀ (v : V) (d : D), algebraMap V D v * d = 0 → v = 0 ∨ d = 0)
    (y : Ideal D) [y.IsPrime] {ι : Localization.AtPrime y →+* D₂} (hι : IsLocalCompletion ι)
    (β : V₂ →+* D₂) [IsLocalHom β]
    (hβ : β.comp (algebraMap V V₂) = (ι.comp (algebraMap D _)).comp (algebraMap V D))
    (hext : ∀ (B : Type u) [CommRing B] [IsLocalRing B] [IsHausdorff (maximalIdeal B) B]
      (β₁ β₂ : V₂ →+* B), IsLocalHom β₁ → IsLocalHom β₂ →
        β₁.comp (algebraMap V V₂) = β₂.comp (algebraMap V V₂) → β₁ = β₂)
    (hq : (maximalIdeal V₂).comap (algebraMap V V₂) = y.comap (algebraMap V D))
    (h1 : ∀ w : V₂, ∃ a s : V, s ∉ y.comap (algebraMap V D) ∧
      algebraMap V V₂ s * w - algebraMap V V₂ a ∈ maximalIdeal V₂) :
    Function.Injective β ∧ β.Finite ∧ (∀ v d, β v * d = 0 → v = 0 ∨ d = 0) ∧
      (letI := β.toModule; genericRank V₂ D₂) ≤ genericRank V D ∧
      (∀ {ι' : Type*} (x : ι' → D), Function.Surjective (MvPolynomial.eval₂Hom (algebraMap V D) x) →
        Function.Surjective
          (MvPolynomial.eval₂Hom β (fun i => ι (algebraMap D (Localization.AtPrime y) (x i))))) ∧
      ((letI := β.toModule; genericRank V₂ D₂) = genericRank V D →
        ∀ x : D, letI := β.toAlgebra; ∀ [Module.Finite V₂ D₂],
          genericCharpoly V₂ D₂ (ι (algebraMap D (Localization.AtPrime y) x)) =
            (genericCharpoly V D x).map (IsFractionRing.lift (A := V) (K := FractionRing V)
              (g := (algebraMap V₂ (FractionRing V₂)).comp (algebraMap V V₂))
              ((IsFractionRing.injective V₂ (FractionRing V₂)).comp hinj))) ∧
      ((∀ y' : Ideal D, y'.IsPrime → y'.comap (algebraMap V D) = y.comap (algebraMap V D) →
          y' = y) →
        (letI := β.toModule; genericRank V₂ D₂) = genericRank V D) := by
  classical
  let _ : Algebra V₂ D₂ := β.toAlgebra
  let _ : Algebra V D₂ := (β.comp (algebraMap V V₂)).toAlgebra
  have : IsScalarTower V V₂ D₂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hβa : ∀ a, β (algebraMap V V₂ a) = ι (algebraMap D _ (algebraMap V D a)) :=
    fun a => RingHom.congr_fun hβ a
  let g : D →ₐ[V] D₂ :=
    { (ι.comp (algebraMap D (Localization.AtPrime y))) with commutes' := fun a => (hβa a).symm }
  let psiA : V₂ ⊗[V] D →ₐ[V₂] D₂ :=
    Algebra.TensorProduct.lift (Algebra.ofId V₂ D₂) g fun _ _ => Commute.all _ _
  let psi : V₂ ⊗[V] D →+* D₂ := psiA.toRingHom
  have hpsi : ∀ v d, psi (v ⊗ₜ d) = β v * ι (algebraMap D _ d) := fun v d => by
    show psiA (v ⊗ₜ d) = _
    rw [Algebra.TensorProduct.lift_tmul]
    rfl
  have hpsiV : ∀ v, psi (algebraMap V₂ (V₂ ⊗[V] D) v) = β v := by
    intro v
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, hpsi,
      map_one, map_one, mul_one]
  obtain ⟨hmax, Ψ', hbij, hΨ'⟩ := primeFactor_factor y hι β psi hpsi hext
  set n₀ := (maximalIdeal D₂).comap psi with hn₀
  have hsurjB : Function.Surjective (algebraMap (V₂ ⊗[V] D) (Localization.AtPrime n₀)) := by
    intro z
    obtain ⟨x, hx⟩ := (finiteAlgebra_bijective_pi_localization (V := V₂) (E := V₂ ⊗[V] D)).2
      (Pi.single (⟨n₀, hmax⟩ : MaximalSpectrum (V₂ ⊗[V] D)) z)
    exact ⟨x, by simpa using congr_fun hx ⟨n₀, hmax⟩⟩
  have hpsurj : Function.Surjective psi := by
    intro z
    obtain ⟨b, rfl⟩ := hbij.2 z
    obtain ⟨e, rfl⟩ := hsurjB b
    exact ⟨e, (hΨ' e).symm⟩
  have htf' : ∀ (v : V) (d : D), v • d = 0 → v = 0 ∨ d = 0 := fun v d h =>
    htf v d (by rwa [Algebra.smul_def] at h)
  have hEtf := primeFactor_tensor_torsionFree (R := V) (R₂ := V₂) htf'
  have htor : ∀ v d, β v * d = 0 → v = 0 ∨ d = 0 := by
    intro v d h
    obtain ⟨e, rfl⟩ := hpsurj d
    have h' : Ψ' (algebraMap _ (Localization.AtPrime n₀) (v • e)) = 0 := by
      rw [hΨ', Algebra.smul_def, map_mul, hpsiV, h]
    have h0 : algebraMap _ (Localization.AtPrime n₀) (v • e) = 0 :=
      hbij.1 (h'.trans (map_zero Ψ').symm)
    obtain ⟨c, hc⟩ := (IsLocalization.map_eq_zero_iff n₀.primeCompl _ _).mp h0
    rw [mul_smul_comm] at hc
    rcases hEtf v _ hc with hv | hce
    · exact Or.inl hv
    · right
      rw [← hΨ', (IsLocalization.map_eq_zero_iff n₀.primeCompl _ _).mpr ⟨c, hce⟩, map_zero]
  have hβinj : Function.Injective β := by
    intro a b hab
    have h0 : β (a - b) * 1 = 0 := by rw [mul_one, map_sub, hab, sub_self]
    rcases htor _ _ h0 with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h one_ne_zero
  let psiL : V₂ ⊗[V] D →ₗ[V₂] D₂ := psiA.toLinearMap
  have hpsiL : ∀ e, psiL e = psi e := fun e => rfl
  have hpsiLs : Function.Surjective psiL := hpsurj
  have hrankE : genericRank V₂ (V₂ ⊗[V] D) = genericRank V D := genericRank_baseChange hinj
  have hadd : genericRank V₂ (V₂ ⊗[V] D) =
      genericRank V₂ (LinearMap.ker psiL) + genericRank V₂ D₂ :=
    genericRank_eq_add_of_exact (LinearMap.ker psiL).subtype psiL Subtype.val_injective hpsiLs
      (Submodule.range_subtype _)
  have hiso : Function.Injective psi →
      genericRank V₂ D₂ = genericRank V D ∧ ∀ x : D, ∀ [Module.Finite V₂ D₂],
        genericCharpoly V₂ D₂ (ι (algebraMap D (Localization.AtPrime y) x)) =
          (genericCharpoly V D x).map (IsFractionRing.lift (A := V) (K := FractionRing V)
            (g := (algebraMap V₂ (FractionRing V₂)).comp (algebraMap V V₂))
            ((IsFractionRing.injective V₂ (FractionRing V₂)).comp hinj)) := by
    intro hpinj
    let f : (V₂ ⊗[V] D) ≃ₐ[V₂] D₂ := AlgEquiv.ofBijective psiA ⟨hpinj, hpsurj⟩
    have : Module.Finite V₂ D₂ := Module.Finite.equiv f.toLinearEquiv
    refine ⟨?_, fun x _ => ?_⟩
    · rw [← hrankE, finiteAlgebraRank_genericRank_eq_finrank,
        finiteAlgebraRank_genericRank_eq_finrank, f.toLinearEquiv.finrank_eq]
    · have hx : f ((1 : V₂) ⊗ₜ[V] x) = ι (algebraMap D (Localization.AtPrime y) x) := by
        show psi ((1 : V₂) ⊗ₜ[V] x) = _
        exact (hpsi 1 x).trans (by rw [map_one, one_mul])
      rw [← hx, primeFactor_genericCharpoly_equiv f, genericCharpoly_baseChange hinj]
  refine ⟨hβinj, Module.Finite.of_surjective psiL hpsiLs, htor, ?_, ?_, ?_, ?_⟩
  · show genericRank V₂ D₂ ≤ genericRank V D
    omega
  · intro ι' x hx z
    obtain ⟨e, rfl⟩ := hpsurj z
    induction e using TensorProduct.induction_on with
    | zero => exact ⟨0, by rw [map_zero, map_zero]⟩
    | tmul v d =>
      obtain ⟨P, rfl⟩ := hx d
      refine ⟨MvPolynomial.C v * P.map (algebraMap V V₂), ?_⟩
      rw [map_mul, MvPolynomial.eval₂Hom_C, hpsi, MvPolynomial.coe_eval₂Hom,
        MvPolynomial.eval₂_map, ← MvPolynomial.coe_eval₂Hom, hβ, MvPolynomial.map_eval₂Hom,
        MvPolynomial.map_eval₂Hom]
      rfl
    | add a b ha hb =>
      obtain ⟨Pa, hPa⟩ := ha
      obtain ⟨Pb, hPb⟩ := hb
      exact ⟨Pa + Pb, by rw [map_add, hPa, hPb, map_add]⟩
  · intro hr x _
    have hker : genericRank V₂ (LinearMap.ker psiL) = 0 := by
      have : genericRank V₂ D₂ = genericRank V D := hr
      omega
    have : Module.Finite V₂ (LinearMap.ker psiL) := Module.IsNoetherian.finite V₂ _
    obtain ⟨r, hr0, hrk⟩ := genericRank_eq_zero_iff.mp hker
    have hpinj : Function.Injective psi := by
      rw [injective_iff_map_eq_zero]
      intro e he
      have hek : e ∈ LinearMap.ker psiL := he
      have h0 := congrArg Subtype.val (hrk ⟨e, hek⟩)
      rcases hEtf r e h0 with h | h
      · exact absurd h hr0
      · exact h
    exact (hiso hpinj).2 x
  · intro huniq
    have := hmax
    have hall : ∀ N : Ideal (V₂ ⊗[V] D), N.IsMaximal → N = n₀ := fun N hN =>
      tensorMaximal_unique y hq h1 huniq N n₀
    have hpinj : Function.Injective psi := by
      rw [injective_iff_map_eq_zero]
      intro e he
      have h0 : algebraMap _ (Localization.AtPrime n₀) e = 0 :=
        hbij.1 ((hΨ' e).trans (he.trans (map_zero Ψ').symm))
      obtain ⟨c, hc⟩ := (IsLocalization.map_eq_zero_iff n₀.primeCompl _ _).mp h0
      have hcu : IsUnit (c : V₂ ⊗[V] D) := by
        by_contra hcu
        obtain ⟨N, hN, hcN⟩ := Ideal.exists_le_maximal (Ideal.span {(c : V₂ ⊗[V] D)})
          (by rwa [Ne, Ideal.span_singleton_eq_top])
        exact c.2 ((hall N hN).le (hcN (Ideal.subset_span rfl)))
      exact (hcu.mul_right_eq_zero).mp hc
    exact (hiso hpinj).1

end Main

variable {D D₂ : Type u} [CommRing D] [IsLocalRing D] [CommRing D₂] [IsLocalRing D₂]

theorem primeFactor_exists (hD : IsClassDD D) {n : ℕ}
    {φ : MvPowerSeries (Fin n) (ResidueField D) →+* D} (hφ : IsProjection D φ)
    (y : Ideal D) [y.IsPrime] {ι : Localization.AtPrime y →+* D₂} (hι : IsLocalCompletion ι)
    {κ : Type u} [Field κ] {m : ℕ}
    {θ : MvPowerSeries (Fin n) (ResidueField D) →+* MvPowerSeries (Fin m) κ}
    (hθ : MonicSystem.IsCompletionAtPrime (seriesMaximalIdeal (Fin m) κ) (y.comap φ) θ)
    (hflat : θ.Flat) :
    ∃ β : MvPowerSeries (Fin m) κ →+* D₂,
      β.comp θ = (ι.comp (algebraMap D (Localization.AtPrime y))).comp φ ∧ IsLocalHom β ∧
      Function.Injective β ∧ β.Finite ∧ (∀ v d, β v * d = 0 → v = 0 ∨ d = 0) ∧
      (letI := β.toModule; genericRank (MvPowerSeries (Fin m) κ) D₂) ≤ projectionRank D φ ∧
      (∀ {ι' : Type*} (x : ι' → D), Function.Surjective (MvPolynomial.eval₂Hom φ x) →
        Function.Surjective
          (MvPolynomial.eval₂Hom β (fun i => ι (algebraMap D (Localization.AtPrime y) (x i))))) ∧
      ((letI := β.toModule; genericRank (MvPowerSeries (Fin m) κ) D₂) = projectionRank D φ →
        ∀ (x : D) (P : Polynomial (MvPowerSeries (Fin n) (ResidueField D))),
          P.map (algebraMap _ (FractionRing (MvPowerSeries (Fin n) (ResidueField D)))) =
            projectionCharpoly D φ x →
          letI := β.toAlgebra
          ∀ [Module.Finite (MvPowerSeries (Fin m) κ) D₂],
            (P.map θ).map (algebraMap _ (FractionRing (MvPowerSeries (Fin m) κ))) =
              genericCharpoly (MvPowerSeries (Fin m) κ) D₂
                (ι (algebraMap D (Localization.AtPrime y) x))) ∧
      ((∀ y' : Ideal D, y'.IsPrime → y'.comap φ = y.comap φ → y' = y) →
        (letI := β.toModule; genericRank (MvPowerSeries (Fin m) κ) D₂) = projectionRank D φ) := by
  classical
  let _ : Algebra (MvPowerSeries (Fin n) (ResidueField D)) D := φ.toAlgebra
  let _ : Algebra (MvPowerSeries (Fin n) (ResidueField D)) (MvPowerSeries (Fin m) κ) :=
    θ.toAlgebra
  have : Module.Finite (MvPowerSeries (Fin n) (ResidueField D)) D := hφ.finite
  have : Module.Flat (MvPowerSeries (Fin n) (ResidueField D)) (MvPowerSeries (Fin m) κ) := hflat
  have : IsAdicComplete (maximalIdeal D₂) D₂ := hι.isAdicComplete
  have hθinj : Function.Injective θ := primeCompletion_injective hθ
  have htf : IsTorsionFreeVia D φ := by
    obtain ⟨n', φ', hφ', htf'⟩ := hD.exists_projection
    have := hD.isNoetherianRing
    exact unmixed_isTorsionFreeVia hφ' htf' hφ
  have hAy : ∀ d : D, ι (algebraMap D (Localization.AtPrime y) d) ∈ maximalIdeal D₂ ↔ d ∈ y := by
    intro d
    rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime y) y d,
      ← Ideal.mem_comap, ← pow_one (maximalIdeal D₂), hι.comap_pow 1, pow_one]
  have hAu : ∀ d : D, d ∉ y → IsUnit (ι (algebraMap D (Localization.AtPrime y) d)) :=
    fun d hd => (IsLocalization.map_units (Localization.AtPrime y) (⟨d, hd⟩ : y.primeCompl)).map ι
  obtain ⟨β, hβ, hβloc⟩ := primeCompletion_lift hθ (B := D₂)
    ((ι.comp (algebraMap D (Localization.AtPrime y))).comp φ)
    (fun g hg => (hAy (φ g)).mpr hg) (fun g hg => hAu (φ g) hg)
  have hm₂ : seriesMaximalIdeal (Fin m) κ = maximalIdeal (MvPowerSeries (Fin m) κ) :=
    seriesMaximalIdeal_eq
  have hq : (maximalIdeal (MvPowerSeries (Fin m) κ)).comap θ = y.comap φ := by
    rw [← hm₂]
    exact hθ.1
  have h1 : ∀ w : MvPowerSeries (Fin m) κ, ∃ a s : MvPowerSeries (Fin n) (ResidueField D),
      s ∉ y.comap φ ∧ θ s * w - θ a ∈ maximalIdeal (MvPowerSeries (Fin m) κ) := by
    intro w
    obtain ⟨a, s, hs, h⟩ := (hθ.2 1).1 w
    rw [pow_one, hm₂] at h
    exact ⟨a, s, hs, h⟩
  have hext : ∀ (B : Type u) [CommRing B] [IsLocalRing B] [IsHausdorff (maximalIdeal B) B]
      (β₁ β₂ : MvPowerSeries (Fin m) κ →+* B), IsLocalHom β₁ → IsLocalHom β₂ →
        β₁.comp θ = β₂.comp θ → β₁ = β₂ := by
    intro B _ _ _ β₁ β₂ h₁ h₂ h
    exact primeCompletion_hom_ext hθ β₁ β₂ h
  obtain ⟨hinj, hfin, htor, hrank, hgen, hchar, huniq⟩ :=
    primeFactor_main (V := MvPowerSeries (Fin n) (ResidueField D))
      (V₂ := MvPowerSeries (Fin m) κ) hθinj htf y hι β hβ hext hq h1
  refine ⟨β, hβ, hβloc, hinj, hfin, htor, hrank, fun x hx => hgen x hx, ?_, huniq⟩
  intro hr x P hP _
  have hpc : projectionCharpoly D φ x =
      genericCharpoly (MvPowerSeries (Fin n) (ResidueField D)) D x := by
    unfold projectionCharpoly
    exact dif_pos hφ.finite
  rw [hchar hr x, ← hpc, ← hP, Polynomial.map_map, Polynomial.map_map]
  congr 1
  refine RingHom.ext fun a => ?_
  rw [RingHom.comp_apply, RingHom.comp_apply, IsFractionRing.lift_algebraMap]
  rfl

end LocalInvariant

end LargeCharacteristic

end
