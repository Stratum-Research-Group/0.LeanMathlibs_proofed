import Desingularization.FunctorialResolution.JetTubes.SaturatedDescent.Saturation
open TensorProduct

universe u

namespace Desingularization.FunctorialResolution.JetTubes.SaturatedDescent

variable {C B : Type u} [CommRing C] [CommRing B] [Algebra C B] {ι : Type*} [Fintype ι]
  [Module.Flat C B] [Algebra.FinitePresentation C B]

omit [Fintype ι] [Module.Flat C B] [Algebra.FinitePresentation C B] in
private lemma mem_saturation_iff' {c₁ : Ideal B} {d : ι → B} (x : B) :
    x ∈ saturation c₁ d ↔ ∃ N : ℕ, ∀ i, d i ^ N * x ∈ c₁ := Iff.rfl

omit [Module.Flat C B] [Algebra.FinitePresentation C B] in
private lemma mem_saturation_of_pow_mul {c₁ : Ideal B} {d : ι → B} {b : B} {N : ℕ}
    (h : ∀ i, d i ^ N * b ∈ saturation c₁ d) : b ∈ saturation c₁ d := by
  classical
  choose M hM using fun i => (mem_saturation_iff' _).1 (h i)
  refine (mem_saturation_iff' _).2 ⟨Finset.univ.sup M + N, fun i => ?_⟩
  have hle : M i ≤ Finset.univ.sup M := Finset.le_sup (Finset.mem_univ i)
  have h1 := c₁.mul_mem_left (d i ^ (Finset.univ.sup M - M i)) (hM i i)
  have h2 : Finset.univ.sup M + N = (Finset.univ.sup M - M i) + M i + N := by omega
  rw [h2, pow_add, pow_add]
  convert h1 using 1
  ring

omit [Algebra.FinitePresentation C B] in
private lemma mem_map_left_of_pow_mul {c₁ : Ideal B} {d : ι → B} {e : B ⊗[C] B} {N : ℕ}
    (h : ∀ i, (d i ⊗ₜ[C] (1 : B)) ^ N * e ∈
      (saturation c₁ d).map (Algebra.TensorProduct.includeLeft : B →ₐ[C] B ⊗[C] B)) :
    e ∈ (saturation c₁ d).map (Algebra.TensorProduct.includeLeft : B →ₐ[C] B ⊗[C] B) := by
  classical
  let S' : Submodule C B := (saturation c₁ d).restrictScalars C
  have hmem : ∀ x : B ⊗[C] B,
      x ∈ (saturation c₁ d).map (Algebra.TensorProduct.includeLeft : B →ₐ[C] B ⊗[C] B) ↔
        (S'.mkQ.rTensor B) x = 0 := by
    intro x
    have hex := rTensor_exact B (LinearMap.exact_subtype_mkQ S') (Submodule.mkQ_surjective S')
    rw [hex x, Set.mem_range, ← LinearMap.mem_range,
      ← Ideal.map_includeLeft_eq (R := C) (A := B) (B := B) (saturation c₁ d),
      Submodule.restrictScalars_mem]
  let mQ : B → (B ⧸ S') →ₗ[C] (B ⧸ S') := fun b =>
    S'.mapQ S' (LinearMap.mulLeft C b) (fun y hy => by
      rw [Submodule.mem_comap, Submodule.restrictScalars_mem, LinearMap.mulLeft_apply]
      exact (saturation c₁ d).mul_mem_left b ((Submodule.restrictScalars_mem C _ _).1 hy))
  have hcomm : ∀ (b : B) (x : B ⊗[C] B),
      (S'.mkQ.rTensor B) ((b ⊗ₜ[C] (1 : B)) * x) = (mQ b).rTensor B ((S'.mkQ.rTensor B) x) := by
    intro b x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul y z =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, LinearMap.rTensor_tmul,
        LinearMap.rTensor_tmul, LinearMap.rTensor_tmul]
      rfl
    | add y z hy hz => rw [mul_add, map_add, map_add, hy, hz, map_add]
  let F : (B ⧸ S') →ₗ[C] (ι → (B ⧸ S')) := LinearMap.pi (fun i => mQ (d i ^ N))
  have hF : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro y hy
    obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective S' y
    rw [LinearMap.mem_ker] at hy
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine mem_saturation_of_pow_mul (N := N) (fun i => ?_)
    have := congrFun hy i
    simp only [F, mQ, LinearMap.pi_apply, Pi.zero_apply] at this
    rw [Submodule.mkQ_apply, Submodule.mapQ_apply, LinearMap.mulLeft_apply,
      Submodule.Quotient.mk_eq_zero] at this
    exact (Submodule.restrictScalars_mem C _ _).1 this
  have hFT := Module.Flat.rTensor_preserves_injective_linearMap (M := B) F hF
  have hpi : ∀ y : (B ⧸ S') ⊗[C] B,
      TensorProduct.piLeft C B (fun _ : ι => B ⧸ S') ((F.rTensor B) y) =
        fun i => (mQ (d i ^ N)).rTensor B y := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]; rfl
    | tmul y z => rfl
    | add y z hy hz => rw [map_add, map_add, hy, hz]; funext i; simp
  rw [hmem]
  apply hFT
  rw [map_zero]
  apply (TensorProduct.piLeft C B (fun _ : ι => B ⧸ S')).injective
  rw [hpi, map_zero]
  funext i
  rw [Pi.zero_apply, ← hcomm]
  have := h i
  rw [Algebra.TensorProduct.tmul_pow, one_pow] at this
  exact (hmem _).1 this

omit [Module.Flat C B] [Algebra.FinitePresentation C B] in
private lemma exists_pow_mul_mem {c₁ : Ideal B} {d : ι → B} (hI : BaseInvariant C c₁ d) {s : B}
    (hs : s ∈ saturation c₁ d) (i : ι) :
    ∃ N : ℕ, (d i ⊗ₜ[C] (1 : B)) ^ N * ((1 : B) ⊗ₜ[C] s) ∈
      (saturation c₁ d).map (Algebra.TensorProduct.includeLeft : B →ₐ[C] B ⊗[C] B) := by
  set T := (saturation c₁ d).map (Algebra.TensorProduct.includeLeft : B →ₐ[C] B ⊗[C] B) with hT
  let u : (B ⊗[C] B) ⧸ T := Ideal.Quotient.mk T (d i ⊗ₜ[C] 1)
  let x : (B ⊗[C] B) ⧸ T := Ideal.Quotient.mk T (1 ⊗ₜ[C] s)
  have hx : algebraMap ((B ⊗[C] B) ⧸ T) (Localization.Away u) x = 0 := by
    have heq := Desingularization.FunctorialResolution.ClosedSubsetDescent.ideal_eq_of_forall_localRing_ker (R := Localization.Away u) ⊥
      (Ideal.span {algebraMap ((B ⊗[C] B) ⧸ T) (Localization.Away u) x}) (by
      intro D _ _ g
      simp only [bot_le, true_iff, Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
        RingHom.mem_ker]
      let G : B ⊗[C] B →+* D :=
        (g.comp (algebraMap ((B ⊗[C] B) ⧸ T) (Localization.Away u))).comp (Ideal.Quotient.mk T)
      let η₁ : B →+* D := G.comp (Algebra.TensorProduct.includeLeft : B →ₐ[C] B ⊗[C] B).toRingHom
      let η₂ : B →+* D := G.comp (Algebra.TensorProduct.includeRight : B →ₐ[C] B ⊗[C] B).toRingHom
      have hcomp : η₁.comp (algebraMap C B) = η₂.comp (algebraMap C B) := by
        ext c
        have hc : (Algebra.TensorProduct.includeLeft : B →ₐ[C] B ⊗[C] B) (algebraMap C B c) =
            (Algebra.TensorProduct.includeRight : B →ₐ[C] B ⊗[C] B) (algebraMap C B c) := by
          rw [AlgHom.commutes, AlgHom.commutes]
        simp only [η₁, η₂, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
        rw [hc]
      have hF : KillsAndInverts c₁ d η₁ := by
        refine ⟨fun y hy => ?_, i, ?_⟩
        · rw [RingHom.mem_ker]
          have hy' : (Algebra.TensorProduct.includeLeft : B →ₐ[C] B ⊗[C] B) y ∈ T :=
            Ideal.mem_map_of_mem _ (le_saturation c₁ d hy)
          simp only [η₁, G, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
            Ideal.Quotient.eq_zero_iff_mem.2 hy', map_zero]
        · exact (IsLocalization.Away.algebraMap_isUnit u).map g
      exact saturation_le_ker (hI D η₁ η₂ hcomp hF) hs)
    have hmem : algebraMap ((B ⊗[C] B) ⧸ T) (Localization.Away u) x ∈
        Ideal.span {algebraMap ((B ⊗[C] B) ⧸ T) (Localization.Away u) x} := Ideal.subset_span rfl
    rw [← heq] at hmem
    exact hmem
  obtain ⟨⟨m, hm⟩, hmx⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers u) _ x).1 hx
  obtain ⟨N, rfl⟩ := Submonoid.mem_powers_iff _ _ |>.1 hm
  refine ⟨N, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_pow]
  exact hmx

omit [Algebra.FinitePresentation C B] in
private lemma map_right_le_map_left {c₁ : Ideal B} {d : ι → B} (hI : BaseInvariant C c₁ d) :
    (saturation c₁ d).map (Algebra.TensorProduct.includeRight : B →ₐ[C] B ⊗[C] B) ≤
      (saturation c₁ d).map (Algebra.TensorProduct.includeLeft : B →ₐ[C] B ⊗[C] B) := by
  classical
  rw [Ideal.map_le_iff_le_comap]
  intro s hs
  rw [Ideal.mem_comap]
  choose N hN using fun i => exists_pow_mul_mem hI hs i
  apply mem_map_left_of_pow_mul (N := Finset.univ.sup N)
  intro i
  have hle : N i ≤ Finset.univ.sup N := Finset.le_sup (Finset.mem_univ i)
  rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc]
  exact Ideal.mul_mem_left _ _ (hN i)

omit [Algebra.FinitePresentation C B] in
private lemma map_left_eq_map_right {c₁ : Ideal B} {d : ι → B} (hI : BaseInvariant C c₁ d) :
    (saturation c₁ d).map (Algebra.TensorProduct.includeLeft : B →ₐ[C] B ⊗[C] B) =
      (saturation c₁ d).map (Algebra.TensorProduct.includeRight : B →ₐ[C] B ⊗[C] B) := by
  have hc : (saturation c₁ d).map (Algebra.TensorProduct.includeLeft : B →ₐ[C] B ⊗[C] B) ≤
      ((saturation c₁ d).map (Algebra.TensorProduct.includeRight : B →ₐ[C] B ⊗[C] B)).comap
        (Algebra.TensorProduct.comm C B B) := by
    rw [Ideal.map_le_iff_le_comap]
    intro s hs
    rw [Ideal.mem_comap, Ideal.mem_comap, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.comm_tmul]
    exact Ideal.mem_map_of_mem _ hs
  refine le_antisymm ?_ (map_right_le_map_left hI)
  rw [Ideal.map_le_iff_le_comap]
  intro s hs
  rw [Ideal.mem_comap]
  have h1 : (1 : B) ⊗ₜ[C] s ∈
      (saturation c₁ d).map (Algebra.TensorProduct.includeLeft : B →ₐ[C] B ⊗[C] B) :=
    map_right_le_map_left hI (Ideal.mem_map_of_mem _ hs)
  have h2 := hc h1
  rw [Ideal.mem_comap, Algebra.TensorProduct.comm_tmul] at h2
  exact h2

theorem exists_descent {c₁ : Ideal B} {d : ι → B} (hI : BaseInvariant C c₁ d) :
    ∃ 𝔞 𝔟 : Ideal C, c₁.comap (algebraMap C B) ≤ 𝔞 ∧
      ∀ (D : Type u) [CommRing D] [IsLocalRing D] (η : B →+* D),
        KillsAndInverts c₁ d η ↔ (𝔞 ≤ RingHom.ker (η.comp (algebraMap C B)) ∧
          Ideal.map (η.comp (algebraMap C B)) 𝔟 = ⊤) := by
  classical
  have hS : ((saturation c₁ d).comap (algebraMap C B)).map (algebraMap C B) = saturation c₁ d :=
    map_comap_eq_of_tensor_eq (saturation c₁ d) (map_left_eq_map_right hI)
  obtain ⟨J₀, -, hpre, -⟩ := Desingularization.FunctorialResolution.ClosedSubsetDescent.exists_descended_ideal_of_radical_eq (A := C) (B := B)
    (saturation c₁ d ⊔ Ideal.span (Set.range d)) (radical_map_tensor_eq hI)
  refine ⟨(saturation c₁ d).comap (algebraMap C B), J₀, Ideal.comap_mono (le_saturation c₁ d), ?_⟩
  intro D _ _ η
  have hpt : ∀ x : PrimeSpectrum B, (J₀ : Set C) ⊆ (x.asIdeal.comap (algebraMap C B)) ↔
      ((saturation c₁ d ⊔ Ideal.span (Set.range d) : Ideal B) : Set B) ⊆ x.asIdeal := by
    intro x
    have := Set.ext_iff.1 hpre x
    simpa [PrimeSpectrum.mem_zeroLocus] using this
  have hmem : saturation c₁ d ⊔ Ideal.span (Set.range d) ≤ (IsLocalRing.maximalIdeal D).comap η ↔
      J₀ ≤ (IsLocalRing.maximalIdeal D).comap (η.comp (algebraMap C B)) := by
    have := hpt ⟨(IsLocalRing.maximalIdeal D).comap η, inferInstance⟩
    rw [← Ideal.comap_comap]
    exact this.symm
  have hM : ∀ I : Ideal C, Ideal.map (η.comp (algebraMap C B)) I = ⊤ ↔
      ¬ I ≤ (IsLocalRing.maximalIdeal D).comap (η.comp (algebraMap C B)) := by
    intro I
    rw [← Ideal.map_le_iff_le_comap]
    constructor
    · intro h h'
      rw [h] at h'
      exact (IsLocalRing.maximalIdeal.isMaximal D).ne_top (top_le_iff.1 h')
    · intro h
      by_contra h'
      exact h (IsLocalRing.le_maximalIdeal h')
  have hunit : ∀ b, IsUnit (η b) ↔ b ∉ (IsLocalRing.maximalIdeal D).comap η := by
    intro b
    rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]
  constructor
  · intro hK
    have hSk := saturation_le_ker hK
    refine ⟨fun c hc => ?_, ?_⟩
    · rw [RingHom.mem_ker, RingHom.comp_apply]
      exact hSk (Ideal.mem_comap.1 hc)
    · rw [hM, ← hmem]
      obtain ⟨i, hi⟩ := hK.2
      intro hle
      exact (hunit _).1 hi (hle (Ideal.mem_sup_right (Ideal.subset_span ⟨i, rfl⟩)))
  · rintro ⟨ha, hb⟩
    have hSk : saturation c₁ d ≤ RingHom.ker η := by
      rw [← hS, Ideal.map_le_iff_le_comap]
      intro c hc
      rw [Ideal.mem_comap, RingHom.mem_ker]
      exact RingHom.mem_ker.1 (ha hc)
    refine ⟨(le_saturation c₁ d).trans hSk, ?_⟩
    by_contra hnone
    push Not at hnone
    rw [hM, ← hmem] at hb
    apply hb
    refine sup_le (hSk.trans ?_) ?_
    · intro b hb'
      rw [Ideal.mem_comap, RingHom.mem_ker.1 hb']
      exact zero_mem _
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      by_contra h
      exact hnone i ((hunit _).2 h)

omit [Module.Flat C B] [Algebra.FinitePresentation C B] in
theorem exists_descent_of_smooth {C B : Type u} [CommRing C] [CommRing B] (φ : C →+* B) (hφ : φ.Smooth)
    {c₁ : Ideal B} {d : ι → B}
    (hI : ∀ (D : Type u) [CommRing D] [IsLocalRing D] (η₁ η₂ : B →+* D),
      η₁.comp φ = η₂.comp φ → KillsAndInverts c₁ d η₁ → KillsAndInverts c₁ d η₂) :
    ∃ 𝔞 𝔟 : Ideal C, c₁.comap φ ≤ 𝔞 ∧
      ∀ (D : Type u) [CommRing D] [IsLocalRing D] (η : B →+* D),
        KillsAndInverts c₁ d η ↔ (𝔞 ≤ RingHom.ker (η.comp φ) ∧ Ideal.map (η.comp φ) 𝔟 = ⊤) := by
  let _ : Algebra C B := φ.toAlgebra
  have : Module.Flat C B := hφ.flat
  have : Algebra.FinitePresentation C B := hφ.finitePresentation
  exact exists_descent (C := C) (B := B) (c₁ := c₁) (d := d) hI

end Desingularization.FunctorialResolution.JetTubes.SaturatedDescent
