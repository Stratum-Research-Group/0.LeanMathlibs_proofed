import Desingularization.NormalizedBlowupModels.ToricLogRegularity
universe u

namespace Desingularization.FunctorialResolution.JetTubes.SubalgebraMembership

open MvPolynomial

theorem exists_taylor_remainder {k R σ : Type*} [CommRing k] [CommRing R] [Algebra k R] (p : MvPolynomial σ k)
    (u v : σ → R) (t : R) : ∃ w, aeval (fun l => u l + t * v l) p = aeval u p + t * w := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0, by simp⟩
  | add p q hp hq =>
    obtain ⟨w₁, h₁⟩ := hp
    obtain ⟨w₂, h₂⟩ := hq
    exact ⟨w₁ + w₂, by rw [map_add, map_add, h₁, h₂]; ring⟩
  | mul_X p i hp =>
    obtain ⟨w, h⟩ := hp
    refine ⟨aeval u p * v i + w * (u i + t * v i), ?_⟩
    rw [map_mul, map_mul, h, aeval_X, aeval_X]
    ring

private theorem aeval_mem_of_forall_mem {k F σ : Type*} [CommRing k] [CommRing F] [Algebra k F]
    (R : Subalgebra k F) (u : σ → F) (hu : ∀ l, u l ∈ R) (p : MvPolynomial σ k) : aeval u p ∈ R := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact R.algebraMap_mem a
  | add p q hp hq => rw [map_add]; exact R.add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact R.mul_mem hp (hu i)

theorem exists_taylor_remainder_mem {k F σ : Type*} [CommRing k] [CommRing F] [Algebra k F] (R : Subalgebra k F)
    (p : MvPolynomial σ k) (u v : σ → F) (t : F) (hu : ∀ l, u l ∈ R) (hv : ∀ l, v l ∈ R) (ht : t ∈ R) :
    ∃ w ∈ R, aeval (fun l => u l + t * v l) p = aeval u p + t * w := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0, R.zero_mem, by simp⟩
  | add p q hp hq =>
    obtain ⟨w₁, hw₁, h₁⟩ := hp
    obtain ⟨w₂, hw₂, h₂⟩ := hq
    exact ⟨w₁ + w₂, R.add_mem hw₁ hw₂, by rw [map_add, map_add, h₁, h₂]; ring⟩
  | mul_X p i hp =>
    obtain ⟨w, hw, h⟩ := hp
    refine ⟨aeval u p * v i + w * (u i + t * v i),
      R.add_mem (R.mul_mem (aeval_mem_of_forall_mem R u hu p) (hv i))
        (R.mul_mem hw (R.add_mem (hu i) (R.mul_mem ht (hv i)))), ?_⟩
    rw [map_mul, map_mul, h, aeval_X, aeval_X]
    ring

theorem lift_mem_of_map_mem {k P O F : Type*} [CommRing k] [CommRing P] [CommRing O] [Algebra P O] [Field F]
    [Algebra k F] (d : P) [IsLocalization.Away d O] (φ : P →+* F) (hu : IsUnit (φ d)) (R : Subalgebra k F)
    (hP : ∀ p, φ p ∈ R) (hd : (φ d)⁻¹ ∈ R) (z : O) : IsLocalization.Away.lift d hu z ∈ R := by
  obtain ⟨n, a, hz⟩ := IsLocalization.Away.surj d z
  have hd0 : φ d ≠ 0 := hu.ne_zero
  have h := congrArg (IsLocalization.Away.lift d hu) hz
  rw [map_mul, map_pow, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq] at h
  have hz' : IsLocalization.Away.lift d hu z = φ a * ((φ d)⁻¹) ^ n := by
    rw [inv_pow, ← h, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hd0), mul_one]
  rw [hz']
  exact R.mul_mem (hP a) (R.pow_mem hd n)

theorem inv_mem_of_isUnit {k B F : Type*} [CommRing k] [CommRing B] [Field F] [Algebra k F] (ρ : B →+* F)
    (R : Subalgebra k F) (hR : ∀ b, ρ b ∈ R) {u : B} (hu : IsUnit u) : (ρ u)⁻¹ ∈ R := by
  obtain ⟨w, rfl⟩ := hu
  have h : ρ ↑w * ρ ↑w⁻¹ = 1 := by rw [← map_mul, Units.mul_inv, map_one]
  rw [inv_eq_of_mul_eq_one_right h]
  exact hR _

theorem inv_mem_range_of_away {k B O F : Type*} [CommRing k] [CommRing B] [CommRing O] [Algebra B O] [Field F]
    [Algebra k F] [Algebra k O] (s : B) [IsLocalization.Away s O] (ρ : O →ₐ[k] F) :
    (ρ (algebraMap B O s))⁻¹ ∈ ρ.range := by
  obtain ⟨w, hw⟩ := IsLocalization.Away.algebraMap_isUnit (S := O) s
  have h : ρ (algebraMap B O s) * ρ ↑w⁻¹ = 1 := by rw [← hw, ← map_mul, Units.mul_inv, map_one]
  rw [inv_eq_of_mul_eq_one_right h]
  exact AlgHom.mem_range_self ρ _

theorem map_det_eq_of_entries {n P B F : Type*} [Fintype n] [DecidableEq n] [CommRing P] [CommRing B] [CommRing F]
    (φ : P →+* F) (ι : B →+* F) (M : Matrix n n P) (N : Matrix n n B) (h : ∀ a b, φ (M a b) = ι (N a b)) :
    φ M.det = ι N.det := by
  rw [RingHom.map_det, RingHom.map_det]
  congr 1
  ext a b
  simp [h]

theorem isUnit_det_mul_of_away {P O : Type*} [CommRing P] [CommRing O] [Algebra P O] {r : ℕ}
    (Mx : Matrix (Fin r) (Fin r) P) (l : P) (hO : IsLocalization.Away (Mx.det * l) O) :
    IsUnit ((Matrix.of fun a b => algebraMap P O (Mx a b)).det * algebraMap P O l) := by
  have hdet : (Matrix.of fun a b => algebraMap P O (Mx a b)).det = algebraMap P O Mx.det := by
    rw [RingHom.map_det]
    congr 1
  rw [hdet, ← map_mul]
  exact IsLocalization.Away.algebraMap_isUnit _

theorem mem_range_of_isIntegral {k B O F : Type*} [Field k] [CommRing B] [IsDomain B] [IsIntegrallyClosed B]
    [Field F] [Algebra B F] [IsFractionRing B F] [CommRing O] [Algebra B O] {s : B} (hs : s ≠ 0)
    [IsLocalization.Away s O] [Algebra k O] [Algebra k F] (φ : O →ₐ[k] F)
    (hφ : ∀ b, φ (algebraMap B O b) = algebraMap B F b) {y : F} (hy : IsIntegral φ.range y) :
    y ∈ φ.range := by
  letI : Algebra O F := φ.toRingHom.toAlgebra
  haveI : IsScalarTower B O F := IsScalarTower.of_algebraMap_eq fun b => (hφ b).symm
  have hyO : IsIntegral O y := by
    obtain ⟨p, hpm, hpy⟩ := hy
    obtain ⟨q, hqp, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
      (Polynomial.mem_lifts_of_surjective (f := φ.rangeRestrict.toRingHom)
        (AlgHom.rangeRestrict_surjective φ) p) hpm
    refine ⟨q, hqm, ?_⟩
    have hcomp : algebraMap O F = (algebraMap φ.range F).comp φ.rangeRestrict.toRingHom :=
      RingHom.ext fun _ => rfl
    rw [hcomp, ← Polynomial.eval₂_map, hqp]
    exact hpy
  obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization (Submonoid.powers s) y hyO
  obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp hm
  obtain ⟨n, hn⟩ := m.2
  have hs' : algebraMap B F s ≠ 0 := by
    rw [Ne, ← map_zero (algebraMap B F)]
    exact fun h => hs (IsFractionRing.injective B F h)
  have hn' : (m : B) = s ^ n := hn.symm
  rw [Submonoid.smul_def, Algebra.smul_def, hn', map_pow] at hb
  have hy' : y = algebraMap B F b * ((algebraMap B F s)⁻¹) ^ n := by
    rw [hb, inv_pow, mul_comm, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hs'), one_mul]
  have hinv : (algebraMap B F s)⁻¹ ∈ φ.range := by
    rw [← hφ]
    exact inv_mem_range_of_away s φ
  rw [hy']
  exact Subalgebra.mul_mem _ ⟨algebraMap B O b, hφ b⟩ (Subalgebra.pow_mem _ hinv n)

theorem normalize_le_comap {k K F : Type u} [Field k] [Field K] [Algebra k K] [CommRing F] [Algebra k F]
    (Ψ : K →ₐ[k] F) (A : Subalgebra k K) (R : Subalgebra k F) (hA : A ≤ R.comap Ψ)
    (hR : ∀ y : F, IsIntegral R y → y ∈ R) : Desingularization.LogRegularModels.normalization A ≤ R.comap Ψ := by
  rw [Desingularization.LogRegularModels.normalization.eq_1, Algebra.adjoin_le_iff]
  intro x hx
  apply hR
  obtain ⟨p, hpm, hpx⟩ := hx
  let f : A →+* R := (Ψ.toRingHom.comp (algebraMap A K)).codRestrict R fun a => hA a.2
  refine ⟨p.map f, hpm.map f, ?_⟩
  have hcomp : (algebraMap R F).comp f = Ψ.toRingHom.comp (algebraMap A K) := RingHom.ext fun _ => rfl
  rw [Polynomial.eval₂_map, hcomp]
  show Polynomial.eval₂ ((Ψ : K →+* F).comp (algebraMap A K)) ((Ψ : K →+* F) x) p = 0
  rw [← Polynomial.hom_eval₂, hpx, map_zero]

theorem lift_algebraMap_base {k τ R O F : Type*} [CommRing k] [CommRing R] [Algebra k R] [CommRing O]
    [Algebra (MvPolynomial τ R) O] [Algebra k O] [IsScalarTower k (MvPolynomial τ R) O] [CommRing F] [Algebra k F]
    (d : MvPolynomial τ R) [IsLocalization.Away d O] (f : R →+* F) (x : τ → F)
    (hu : IsUnit (eval₂Hom f x d)) (hf : ∀ a, f (algebraMap k R a) = algebraMap k F a) (a : k) :
    IsLocalization.Away.lift d hu (algebraMap k O a) = algebraMap k F a := by
  have h1 : algebraMap k O a = algebraMap (MvPolynomial τ R) O (C (algebraMap k R a)) := by
    rw [IsScalarTower.algebraMap_apply k (MvPolynomial τ R) O, MvPolynomial.algebraMap_apply]
  rw [h1, IsLocalization.Away.lift_eq, eval₂Hom_C, hf]

theorem eval₂Hom_mem {k τ R F : Type*} [CommRing k] [CommRing R] [CommRing F] [Algebra k F]
    (f : R →+* F) (x : τ → F) (S : Subalgebra k F) (hf : ∀ c, f c ∈ S) (hx : ∀ o, x o ∈ S)
    (p : MvPolynomial τ R) : eval₂Hom f x p ∈ S := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [eval₂Hom_C]; exact hf c
  | add p q hp hq => rw [map_add]; exact S.add_mem hp hq
  | mul_X p o hp => rw [map_mul, eval₂Hom_X']; exact S.mul_mem hp (hx o)

theorem inv_det_mul_const_mem {k R B F : Type*} [CommRing k] [CommRing R] [CommRing B] [Field F] [Algebra k F] {r : ℕ}
    (f : R →+* F) (x : Option (Fin r × Fin r) → F) (ι : B →+* F) (S : Subalgebra k F) (hι : ∀ b, ι b ∈ S)
    (G : Matrix (Fin r) (Fin r) B) (l fB : B) (fR : R)
    (hx0 : x none = ι l) (hxs : ∀ a b, x (some (a, b)) = ι (G a b)) (hfR : f fR = ι fB)
    (hu : IsUnit (G.det * l)) (hfinv : (ι fB)⁻¹ ∈ S) :
    (eval₂Hom f x ((X none : MvPolynomial (Option (Fin r × Fin r)) R) *
      (Matrix.of fun a b : Fin r => (X (some (a, b)) : MvPolynomial (Option (Fin r × Fin r)) R)).det * C fR))⁻¹ ∈ S := by
  have hdet : eval₂Hom f x (Matrix.of fun a b : Fin r =>
      (X (some (a, b)) : MvPolynomial (Option (Fin r × Fin r)) R)).det = ι G.det := by
    rw [RingHom.map_det, RingHom.map_det]
    congr 1
    ext a b
    simp [hxs]
  rw [map_mul, map_mul, hdet, eval₂Hom_X', eval₂Hom_C, hx0, hfR, ← map_mul ι l, mul_inv]
  refine S.mul_mem ?_ hfinv
  have hu' : IsUnit (l * G.det) := by rwa [mul_comm]
  exact inv_mem_of_isUnit ι S hι hu'

theorem adjoin_le_comap {k K F V σ : Type*} [Field k] [Field K] [Algebra k K] [Field F] [Algebra k F]
    (Ψ : K →ₐ[k] F) (R : Subalgebra k F) (co : V → K) (e : MvPolynomial σ k → K) (T : K) (M : ℕ)
    (G : Set (MvPolynomial σ k)) (t : F) (hco : ∀ v, Ψ (co v) ∈ R) (hT0 : T ≠ 0) (hT : Ψ T = t)
    (hG : ∀ p ∈ G, ∃ w ∈ R, Ψ (e p) = t ^ M * w) :
    Algebra.adjoin k (Set.range co ∪ (fun p => e p / T ^ M) '' G) ≤ R.comap Ψ := by
  have ht0 : t ≠ 0 := by
    rw [← hT]
    exact (map_ne_zero Ψ).mpr hT0
  rw [Algebra.adjoin_le_iff]
  rintro y (⟨v, rfl⟩ | ⟨p, hp, rfl⟩)
  · exact hco v
  · obtain ⟨w, hw, he⟩ := hG p hp
    show Ψ (e p / T ^ M) ∈ R
    rw [map_div₀, map_pow, he, hT, mul_div_cancel_left₀ _ (pow_ne_zero M ht0)]
    exact hw

theorem inv_mem_range_of_away' {k B O F : Type*} [CommRing k] [CommRing B] [CommRing O] [Algebra B O] [Field F]
    [Algebra k F] [Algebra k O] [Algebra B F] (s : B) [IsLocalization.Away s O] (φ : O →ₐ[k] F)
    (hφ : ∀ b, φ (algebraMap B O b) = algebraMap B F b) : (algebraMap B F s)⁻¹ ∈ φ.range := by
  rw [← hφ]
  exact inv_mem_range_of_away s φ

theorem liftAlgHom_algebraMap {R A K L : Type*} [CommRing R] [CommRing A] [IsDomain A] [Field K] [Field L]
    [Algebra A K] [IsFractionRing A K] [Algebra R A] [Algebra R K] [IsScalarTower R A K] [Algebra R L]
    {g : A →ₐ[R] L} (hg : Function.Injective g) (a : A) :
    IsFractionRing.liftAlgHom (K := K) hg (algebraMap A K a) = g a := by
  rw [IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
  rfl

theorem aeval_eq_zero_of {k σ O F : Type*} [CommRing k] [CommRing O] [Algebra k O] [CommRing F] [Algebra k F]
    (c1 : MvPolynomial σ k →ₐ[k] O) (ρ : O →+* F) (hρ : ∀ a, ρ (c1 (C a)) = algebraMap k F a)
    (p : MvPolynomial σ k) (hp : c1 p = 0) : aeval (fun l => ρ (c1 (X l))) p = 0 := by
  have h : ρ.comp c1.toRingHom = (aeval fun l => ρ (c1 (X l))).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simpa using hρ a
    · intro i
      simp
  have h' : ρ (c1 p) = aeval (fun l => ρ (c1 (X l))) p := DFunLike.congr_fun h p
  rw [← h', hp, map_zero]

theorem exists_mul_eq_aeval_of_eval_zero {k σ V F : Type*} [Field k] [CommRing F] [Algebra k F]
    (R : Subalgebra k F) (c : V → F) (ι : σ → V) (u v : σ → F) (t : F) (hu : ∀ l, u l ∈ R) (hv : ∀ l, v l ∈ R)
    (ht : t ∈ R) (hc : ∀ l, c (ι l) = u l + t * v l) (p : MvPolynomial σ k) (hp0 : aeval u p = 0) :
    ∃ w ∈ R, aeval c (rename ι p) = t * w := by
  obtain ⟨w, hw, h⟩ := exists_taylor_remainder_mem R p u v t hu hv ht
  refine ⟨w, hw, ?_⟩
  have hcomp : c ∘ ι = fun l => u l + t * v l := funext hc
  rw [aeval_rename, hcomp, h, hp0, zero_add]

theorem adjoin_le_comap_of_eq {k K F V σ : Type*} [Field k] [Field K] [Algebra k K] [Field F] [Algebra k F]
    (Ψ : K →ₐ[k] F) (R : Subalgebra k F) (A : Subalgebra k K) (co : V → K) (e : MvPolynomial σ k → K) (T : K)
    (M : ℕ) (G : Set (MvPolynomial σ k)) (hA : A = Algebra.adjoin k (Set.range co ∪ (fun p => e p / T ^ M) '' G))
    (c : V → F) (t : F) (hco : ∀ v, Ψ (co v) = c v) (hcR : ∀ v, c v ∈ R) (hT0 : T ≠ 0) (hT : Ψ T = t)
    (hG : ∀ p ∈ G, ∃ w ∈ R, Ψ (e p) = t ^ M * w) : A ≤ R.comap Ψ := by
  subst hA
  exact adjoin_le_comap Ψ R co e T M G t (fun v => by rw [hco]; exact hcR v) hT0 hT hG

theorem exists_mul_eq_of_eval_zero_of_eq {k σ V F : Type*} [Field k] [CommRing F] [Algebra k F] (R : Subalgebra k F) (c : V → F)
    (ι : σ → V) (u y v : σ → F) (t : F) (hu : ∀ l, u l ∈ R) (hv : ∀ l, v l ∈ R) (ht : t ∈ R)
    (hc1 : ∀ l, c (ι l) = u l + y l) (hc2 : ∀ l, y l = t * v l) (p : MvPolynomial σ k) (hp0 : aeval u p = 0)
    (x : F) (hx : x = aeval c (rename ι p)) : ∃ w ∈ R, x = t * w := by
  have hc : ∀ l, c (ι l) = u l + t * v l := fun l => by rw [hc1, hc2]
  subst hx
  exact exists_mul_eq_aeval_of_eval_zero R c ι u v t hu hv ht hc p hp0

theorem adjoin_le_comap_of_eq_of_pow_eq {k K F V σ : Type*} [Field k] [Field K] [Algebra k K] [Field F] [Algebra k F]
    (Ψ : K →ₐ[k] F) (R : Subalgebra k F) (A : Subalgebra k K) (co : V → K) (e : MvPolynomial σ k → K) (T : K)
    (M : ℕ) (G : Set (MvPolynomial σ k)) (hA : A = Algebra.adjoin k (Set.range co ∪ (fun p => e p / T ^ M) '' G))
    (c : V → F) (t0 t : F) (hco : ∀ v, Ψ (co v) = c v) (hcR : ∀ v, c v ∈ R) (hT0 : T ≠ 0) (hT : Ψ T = t0)
    (ht : t0 ^ M = t) (hG : ∀ p ∈ G, ∃ w ∈ R, Ψ (e p) = t * w) : A ≤ R.comap Ψ := by
  exact adjoin_le_comap_of_eq Ψ R A co e T M G hA c t0 hco hcR hT0 hT
    fun p hp => by rw [ht]; exact hG p hp

end Desingularization.FunctorialResolution.JetTubes.SubalgebraMembership
