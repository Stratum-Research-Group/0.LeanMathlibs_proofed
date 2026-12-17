import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.HomogeneousIntegralEquation

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.HomogeneousIntegralClosure

open DirectSum HomogeneousLocalization

section
variable {R P B : Type u} [CommRing R] [CommRing P] [Algebra R P] [CommRing B] [Algebra R B]
  {𝒮 : ℕ → Submodule R P} [GradedAlgebra 𝒮] {𝒜 : ℕ → Submodule R B} [GradedAlgebra 𝒜]
  (φ : P →ₐ[R] B) (hφ : ∀ (n : ℕ) (x : P), x ∈ 𝒮 n → φ x ∈ 𝒜 n)

theorem isIntegral_range_apply (x : P) : IsIntegral φ.range (φ x) := by
  exact isIntegral_algebraMap (R := φ.range) (x := (⟨φ x, x, rfl⟩ : φ.range))

include hφ in
theorem map_mem_homogeneousIntegralClosure (x : P) : φ x ∈ homogeneousIntegralClosure 𝒜 φ.range := by
  classical
  rw [mem_homogeneousIntegralClosure, ← DirectSum.sum_support_decompose 𝒮 x, map_sum]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.mem_iSup_of_mem i ⟨hφ i _ (SetLike.coe_mem _), isIntegral_range_apply φ _⟩

def toHomogeneousIntegralClosure : 𝒮 →+*ᵍ homogeneousIntegralClosureGrading 𝒜 φ.range where
  toRingHom := (φ.codRestrict (homogeneousIntegralClosure 𝒜 φ.range) (map_mem_homogeneousIntegralClosure φ hφ)).toRingHom
  map_mem := fun {n} {x} hx => ⟨hφ n x hx, isIntegral_range_apply φ x⟩

theorem coe_toHomogeneousIntegralClosure (x : P) : ((toHomogeneousIntegralClosure φ hφ x : homogeneousIntegralClosure 𝒜 φ.range) : B) = φ x := rfl

theorem irrelevant_le_radical_map_irrelevant :
    (HomogeneousIdeal.irrelevant (homogeneousIntegralClosureGrading 𝒜 φ.range)).toIdeal ≤
      ((HomogeneousIdeal.irrelevant 𝒮).map (toHomogeneousIntegralClosure φ hφ)).toIdeal.radical := by
  rw [HomogeneousIdeal.toIdeal_irrelevant_le]
  intro i hi x hx
  obtain ⟨k, q, hq, he⟩ := exists_homogeneous_integral_equation φ hφ hx.1 hx.2
  refine ⟨k, ?_⟩
  have hx' : x ^ k = -∑ j ∈ Finset.range k, toHomogeneousIntegralClosure φ hφ (q j) * x ^ j := by
    apply Subtype.ext
    have : (x : B) ^ k = -∑ j ∈ Finset.range k, φ (q j) * (x : B) ^ j :=
      eq_neg_of_add_eq_zero_left he
    simpa [coe_toHomogeneousIntegralClosure] using this
  rw [hx']
  refine (Ideal.neg_mem_iff _).2 (Ideal.sum_mem _ fun j hj => Ideal.mul_mem_right _ _ ?_)
  rw [HomogeneousIdeal.toIdeal_map]
  refine Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem _ ?_ (hq j))
  exact Nat.mul_pos (Nat.sub_pos_of_lt (Finset.mem_range.1 hj)) hi

end

section
variable {A A' σ τ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  [CommRing A'] [SetLike τ A'] [AddSubgroupClass τ A']
  {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]

theorem localizationMk_mul_algebraMap_pow (f : A') (m : ℕ) (a : A') :
    Localization.mk a (⟨f ^ m, m, rfl⟩ : Submonoid.powers f) *
      algebraMap A' (Localization.Away f) f ^ m = algebraMap A' (Localization.Away f) a := by
  rw [← map_pow, Localization.mk_eq_mk']
  exact IsLocalization.mk'_spec _ _ _

theorem isIntegral_awayMap_of_homogeneous_equation (g : 𝒜 →+*ᵍ ℬ) {d : ℕ} {s : A} (hs : s ∈ 𝒜 d)
    (H : ∀ (n : ℕ) (y : A'), y ∈ ℬ (n • d) → ∃ (k : ℕ) (q : ℕ → A), (∀ j, q j ∈ 𝒜 ((k - j) * (n • d))) ∧
      y ^ k + ∑ j ∈ Finset.range k, g (q j) * y ^ j = 0) :
    (Away.map g s).IsIntegral := by
  classical
  intro z
  obtain ⟨n, y, hy, rfl⟩ := Away.mk_surjective ℬ (g.2 hs) z
  obtain ⟨k, q, hq, he⟩ := H n y hy
  have hq' : ∀ j, q j ∈ 𝒜 (((k - j) * n) • d) := fun j => by
    have := hq j
    rwa [smul_eq_mul, ← mul_assoc] at this
  let c : ℕ → Away 𝒜 s := fun j => Away.mk 𝒜 hs ((k - j) * n) (q j) (hq' j)
  have hdeg : (∑ j ∈ Finset.range k, Polynomial.C (c j) * Polynomial.X ^ j).degree < (k : WithBot ℕ) := by
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe k)).2 fun j hj => ?_
    exact (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (WithBot.coe_lt_coe.2 (Finset.mem_range.1 hj))
  refine ⟨_, Polynomial.monic_X_pow_add hdeg, ?_⟩
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum,
    Polynomial.eval₂_mul, Polynomial.eval₂_C]
  apply val_injective
  set F := algebraMap A' (Localization.Away (g s))
  have hu : IsUnit (F (g s)) := IsLocalization.Away.algebraMap_isUnit _
  have hu' : IsUnit (F (g s) ^ (n * k)) := hu.pow _
  have hvs : ∀ (t : Finset ℕ) (f : ℕ → Away ℬ (g s)), val (∑ j ∈ t, f j) = ∑ j ∈ t, val (f j) := by
    intro t f
    induction t using Finset.induction_on with
    | empty => simp [val_zero]
    | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, val_add, ih]
  rw [val_zero]
  refine (hu'.mul_right_eq_zero).1 ?_
  simp only [val_add, val_pow, hvs, val_mul, Away.map_mk, Away.val_mk, c]
  have hw := localizationMk_mul_algebraMap_pow (g s) n y
  have hc := fun j => localizationMk_mul_algebraMap_pow (g s) ((k - j) * n) (g (q j))
  rw [mul_add, Finset.mul_sum]
  have e1 : F (g s) ^ (n * k) * Localization.mk y (⟨g s ^ n, n, rfl⟩ : Submonoid.powers (g s)) ^ k = F y ^ k := by
    rw [← hw, mul_pow, ← pow_mul, mul_comm (F (g s) ^ (n * k))]
  have e2 : ∀ j ∈ Finset.range k, F (g s) ^ (n * k) * (Localization.mk (g (q j))
      (⟨g s ^ ((k - j) * n), (k - j) * n, rfl⟩ : Submonoid.powers (g s)) *
        Localization.mk y (⟨g s ^ n, n, rfl⟩ : Submonoid.powers (g s)) ^ j) =
      F (g (q j)) * F y ^ j := by
    intro j hj
    have hjk : n * k = (k - j) * n + n * j := by
      have := Finset.mem_range.1 hj
      rw [mul_comm n k, mul_comm n j, ← Nat.add_mul, Nat.sub_add_cancel this.le]
    rw [← hw, ← hc j, hjk, pow_add, mul_pow, ← pow_mul]
    ring
  refine Eq.trans (congrArg₂ (· + ·) e1 (Finset.sum_congr rfl e2)) ?_
  rw [← map_zero F, ← he]
  simp [map_add, map_sum, map_mul, map_pow]
end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.HomogeneousIntegralClosure
