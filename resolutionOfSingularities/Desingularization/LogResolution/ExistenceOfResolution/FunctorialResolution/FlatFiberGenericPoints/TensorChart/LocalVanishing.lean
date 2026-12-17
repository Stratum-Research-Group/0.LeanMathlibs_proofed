import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFiberGenericPoints.FiberNonZeroDivisor.FlatTensorInjectivity
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFiberGenericPoints.TensorChart.LocalVanishing
open TensorProduct

universe u

section

variable {E M D : Type u} [CommRing E] [CommRing M] [CommRing D] [Algebra E M] [Algebra E D]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFiberGenericPoints.TensorChart.exists_pow_smul_eq_zero [IsNoetherianRing E] (p : Ideal E)
    (hM : ∀ P : Ideal M, P.IsPrime → P.comap (algebraMap E M) = p) :
    ∃ N : ℕ, ∀ a ∈ p ^ N, ∀ m : M, a • m = 0 := by
  have hle : p.map (algebraMap E M) ≤ (⊥ : Ideal M).radical := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    have : algebraMap E M a ∈ nilradical M := by
      rw [nilradical_eq_sInf, Submodule.mem_sInf]
      intro P hP
      have h := hM P hP
      rw [← h] at ha
      exact ha
    exact this
  obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hle
    (Ideal.FG.map (IsNoetherian.noetherian p) (algebraMap E M))
  refine ⟨N, fun a ha m => ?_⟩
  have h1 : algebraMap E M a ∈ p.map (algebraMap E M) ^ N := by
    rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ ha
  have h2 : algebraMap E M a = 0 := by simpa using hN h1
  rw [Algebra.smul_def, h2, zero_mul]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFiberGenericPoints.TensorChart.smul_bijective_of_not_mem (p : Ideal E) (hM : ∀ P : Ideal M, P.IsPrime → P.comap (algebraMap E M) = p)
    (s : E) (hs : s ∉ p) : Function.Bijective (fun m : M => s • m) := by
  have hu : IsUnit (algebraMap E M s) := by
    by_contra hnu
    obtain ⟨P, hPm, hsP⟩ := Ideal.exists_le_maximal (Ideal.span {algebraMap E M s})
      (by rwa [Ne, Ideal.span_singleton_eq_top])
    have h := hM P hPm.isPrime
    apply hs
    rw [← h]
    exact hsP (Ideal.subset_span rfl)
  obtain ⟨w, hw⟩ := hu
  refine ⟨fun m1 m2 h => ?_, fun m => ⟨(↑w⁻¹ : M) * m, ?_⟩⟩
  · simp only [Algebra.smul_def] at h
    have := congrArg (fun y => (↑w⁻¹ : M) * y) h
    simpa [← hw, ← mul_assoc] using this
  · simp only [Algebra.smul_def, ← hw, ← mul_assoc, Units.mul_inv, one_mul]

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFiberGenericPoints.TensorChart.comm_includeRight_mul (s : D) (y : M ⊗[E] D) :
    TensorProduct.comm E M D ((Algebra.TensorProduct.includeRight : D →ₐ[E] M ⊗[E] D) s * y) =
      s • TensorProduct.comm E M D y := by
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul m d => simp [Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.smul_tmul']
  | add y z hy hz => simp only [mul_add, map_add, hy, hz, smul_add]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFiberGenericPoints.TensorChart.eq_zero_of_locally_zero_at_minimal_primes [Module.Flat E D] [IsNoetherianRing E] [IsNoetherianRing D] (p : Ideal E) [p.IsPrime]
    (hM : ∀ P : Ideal M, P.IsPrime → P.comap (algebraMap E M) = p)
    (hred : IsReduced (p.ResidueField ⊗[E] D)) (x : M ⊗[E] D)
    (hx : ∀ P : Ideal (M ⊗[E] D), P.IsPrime →
      P.comap (Algebra.TensorProduct.includeRight : D →ₐ[E] M ⊗[E] D).toRingHom ∈
        (p.map (algebraMap E D)).minimalPrimes → ∃ s ∉ P, s * x = 0) : x = 0 := by
  obtain ⟨N, hN⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFiberGenericPoints.TensorChart.exists_pow_smul_eq_zero p hM
  let iR : D →ₐ[E] M ⊗[E] D := Algebra.TensorProduct.includeRight
  suffices h : TensorProduct.comm E M D x = 0 by
    simpa using congrArg (TensorProduct.comm E M D).symm h
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.flat_tensor_eq_zero_of_locally_zero_at_minimal_primes E D M p N hN (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFiberGenericPoints.TensorChart.smul_bijective_of_not_mem p hM) hred _ ?_
  intro Q hQ
  have hQp : Q.IsPrime := hQ.1.1
  by_contra hne
  push Not at hne
  let S : Submonoid (M ⊗[E] D) := Q.primeCompl.map iR.toRingHom
  let J : Ideal (M ⊗[E] D) := (Submodule.span (M ⊗[E] D) ({x} : Set (M ⊗[E] D))).annihilator
  have hJ : ∀ r, r ∈ J ↔ r * x = 0 := fun r => by
    simp [J, smul_eq_mul]
  have hdisj : Disjoint (J : Set (M ⊗[E] D)) S := by
    rw [Set.disjoint_left]
    rintro r hrJ ⟨s, hs, rfl⟩
    apply hne s hs
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFiberGenericPoints.TensorChart.comm_includeRight_mul]
    have : iR.toRingHom s * x = 0 := (hJ _).mp hrJ
    rw [show (Algebra.TensorProduct.includeRight : D →ₐ[E] M ⊗[E] D) s = iR.toRingHom s from rfl, this,
      map_zero]
  obtain ⟨P, hP, hJP, hPS⟩ := Ideal.exists_le_prime_disjoint J S hdisj
  have hc : P.comap iR.toRingHom = Q := by
    have hle : P.comap iR.toRingHom ≤ Q := by
      intro d hd
      by_contra hdQ
      exact Set.disjoint_left.mp hPS hd ⟨d, hdQ, rfl⟩
    have hprime : (P.comap iR.toRingHom).IsPrime := Ideal.comap_isPrime _ _
    have hpD : p.map (algebraMap E D) ≤ P.comap iR.toRingHom := by
      rw [Ideal.map_le_iff_le_comap, Ideal.comap_comap]
      have e1 : iR.toRingHom.comp (algebraMap E D) =
          (Algebra.TensorProduct.includeLeftRingHom : M →+* M ⊗[E] D).comp (algebraMap E M) := by
        refine RingHom.ext fun e => ?_
        show (1 : M) ⊗ₜ[E] algebraMap E D e = algebraMap E M e ⊗ₜ[E] (1 : D)
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul,
          TensorProduct.smul_tmul']
      rw [e1, ← Ideal.comap_comap, hM _ (Ideal.comap_isPrime _ _)]
    exact le_antisymm hle (hQ.2 ⟨hprime, hpD⟩ hle)
  have hQ' : P.comap iR.toRingHom ∈ (p.map (algebraMap E D)).minimalPrimes := hc ▸ hQ
  obtain ⟨s, hsP, hsx⟩ := hx P hP hQ'
  exact hsP (hJP ((hJ s).mpr hsx))

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatFiberGenericPoints.TensorChart.LocalVanishing
