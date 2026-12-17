import Desingularization.FunctorialResolution.ReducedGenericFiber.TensorInjectivity
import Desingularization.StatementDefinitionsSupplement
open TensorProduct

universe u

namespace Desingularization.FunctorialResolution.FlatPullbackGenericPoints

variable {E M D : Type u} [CommRing E] [CommRing M] [CommRing D] [Algebra E M] [Algebra E D]

lemma exists_pow_smul_eq_zero [IsNoetherianRing E] (p : Ideal E)
    (hM : ∀ P : Ideal M, P.IsPrime → P.comap (algebraMap E M) = p) :
    ∃ N : ℕ, ∀ a ∈ p ^ N, ∀ m : M, a • m = 0 := by
  have hle : p ≤ (RingHom.ker (algebraMap E M)).radical := by
    intro a ha
    have hnil : IsNilpotent (algebraMap E M a) := by
      rw [nilpotent_iff_mem_prime]
      intro J hJ
      have hJp : a ∈ J.comap (algebraMap E M) := by rw [hM J hJ]; exact ha
      exact Ideal.mem_comap.mp hJp
    obtain ⟨n, hn⟩ := hnil
    exact ⟨n, by rw [RingHom.mem_ker, map_pow, hn]⟩
  obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hle (IsNoetherian.noetherian p)
  refine ⟨N, fun a ha m => ?_⟩
  have h0 : algebraMap E M a = 0 := hN ha
  rw [Algebra.smul_def, h0, zero_mul]

lemma smul_bijective_of_not_mem (p : Ideal E) (hM : ∀ P : Ideal M, P.IsPrime → P.comap (algebraMap E M) = p)
    (s : E) (hs : s ∉ p) : Function.Bijective (fun m : M => s • m) := by
  have hu : IsUnit (algebraMap E M s) := by
    by_contra h
    obtain ⟨I, hI, hsI⟩ := exists_max_ideal_of_mem_nonunits (mem_nonunits_iff.mpr h)
    apply hs
    rw [← hM I hI.isPrime]
    exact Ideal.mem_comap.mpr hsI
  obtain ⟨u, hu⟩ := hu
  have hf : (fun m : M => s • m) = fun m => (u : M) * m := by
    funext m
    rw [Algebra.smul_def, hu]
  rw [hf]
  exact Units.mulLeft_bijective u

lemma comm_includeRight_mul (s : D) (y : M ⊗[E] D) :
    TensorProduct.comm E M D ((Algebra.TensorProduct.includeRight : D →ₐ[E] M ⊗[E] D) s * y) =
      s • TensorProduct.comm E M D y := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul m d =>
    simp [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul,
      TensorProduct.smul_tmul']
  | add y z hy hz => rw [mul_add, map_add, hy, hz, map_add, smul_add]

theorem tensor_eq_zero_of_annihilated_at_minimal_primes [Module.Flat E D] [IsNoetherianRing E] [IsNoetherianRing D] (p : Ideal E) [p.IsPrime]
    (hM : ∀ P : Ideal M, P.IsPrime → P.comap (algebraMap E M) = p)
    (hred : IsReduced (p.ResidueField ⊗[E] D)) (x : M ⊗[E] D)
    (hx : ∀ P : Ideal (M ⊗[E] D), P.IsPrime →
      P.comap (Algebra.TensorProduct.includeRight : D →ₐ[E] M ⊗[E] D).toRingHom ∈
        (p.map (algebraMap E D)).minimalPrimes → ∃ s ∉ P, s * x = 0) : x = 0 := by
  classical
  set ι : D →+* M ⊗[E] D := (Algebra.TensorProduct.includeRight : D →ₐ[E] M ⊗[E] D).toRingHom
    with hι
  set K : Ideal (M ⊗[E] D) := LinearMap.ker (LinearMap.mulRight (M ⊗[E] D) x) with hK
  have memK : ∀ y, y ∈ K ↔ y * x = 0 := fun y => by
    rw [hK, LinearMap.mem_ker, LinearMap.mulRight_apply]
  have key : ∀ Q ∈ (p.map (algebraMap E D)).minimalPrimes, ¬ K.comap ι ≤ Q := by
    intro Q hQ hKQ
    have hQp : Q.IsPrime := hQ.1.1
    have hdisj : Disjoint (K : Set (M ⊗[E] D)) (Q.primeCompl.map ι.toMonoidHom : Set _) := by
      refine Set.disjoint_left.mpr fun y hyK hyT => ?_
      obtain ⟨t, ht, rfl⟩ := Submonoid.mem_map.mp hyT
      exact ht (hKQ (Ideal.mem_comap.mpr hyK))
    obtain ⟨P, hP, hKP, hPdisj⟩ := Ideal.exists_le_prime_disjoint K _ hdisj
    have hcQ : P.comap ι ≤ Q := by
      intro t ht
      by_contra htQ
      exact Set.disjoint_left.mp hPdisj (Ideal.mem_comap.mp ht)
        (Submonoid.mem_map.mpr ⟨t, htQ, rfl⟩)
    have hpc : p.map (algebraMap E D) ≤ P.comap ι := by
      rw [Ideal.map_le_iff_le_comap]
      intro a ha
      rw [Ideal.mem_comap, Ideal.mem_comap]
      have hL : (P.comap (Algebra.TensorProduct.includeLeftRingHom : M →+* M ⊗[E] D)).IsPrime :=
        Ideal.comap_isPrime _ P
      have haL : algebraMap E M a ∈
          P.comap (Algebra.TensorProduct.includeLeftRingHom : M →+* M ⊗[E] D) := by
        have : a ∈ (P.comap (Algebra.TensorProduct.includeLeftRingHom : M →+* M ⊗[E] D)).comap
            (algebraMap E M) := by
          rw [hM _ hL]; exact ha
        exact Ideal.mem_comap.mp this
      have he : ι (algebraMap E D a) =
          (Algebra.TensorProduct.includeLeftRingHom : M →+* M ⊗[E] D) (algebraMap E M a) := by
        rw [hι, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes,
          Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.includeLeftRingHom_apply]
      rw [he]
      exact Ideal.mem_comap.mp haL
    have hPmin : P.comap ι ∈ (p.map (algebraMap E D)).minimalPrimes := by
      have hEq : P.comap ι = Q := le_antisymm hcQ (hQ.2 ⟨Ideal.comap_isPrime ι P, hpc⟩ hcQ)
      rw [hEq]; exact hQ
    obtain ⟨s, hsP, hsx⟩ := hx P hP hPmin
    exact hsP (hKP ((memK s).mpr hsx))
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing D (p.map (algebraMap E D))
  have havoid : ¬ ((K.comap ι : Ideal D) : Set D) ⊆
      ⋃ i ∈ (p.map (algebraMap E D)).minimalPrimes, ((id i : Ideal D) : Set D) := by
    rw [Ideal.subset_union_prime_finite hfin (f := id) ⊥ ⊥
      (fun i hi _ _ => (show i.IsPrime from hi.1.1))]
    rintro ⟨Q, hQ, hle⟩
    exact key Q hQ hle
  obtain ⟨t, htK, htU⟩ := Set.not_subset.mp havoid
  have ht : ∀ Q ∈ (p.map (algebraMap E D)).minimalPrimes, t ∉ Q := by
    intro Q hQ htQ
    exact htU (Set.mem_biUnion hQ htQ)
  have htx : ι t * x = 0 := (memK _).mp (Ideal.mem_comap.mp htK)
  obtain ⟨N, hN⟩ := exists_pow_smul_eq_zero (M := M) p hM
  have hcomm : TensorProduct.comm E M D x = 0 := by
    refine ReducedGenericFiber.smul_injective_of_minimal_primes p t ht N M hN
      (smul_bijective_of_not_mem p hM) _ ?_
    rw [← comm_includeRight_mul]
    exact (congrArg (TensorProduct.comm E M D) htx).trans (map_zero _)
  exact (LinearEquiv.map_eq_zero_iff _).mp hcomm

end Desingularization.FunctorialResolution.FlatPullbackGenericPoints
