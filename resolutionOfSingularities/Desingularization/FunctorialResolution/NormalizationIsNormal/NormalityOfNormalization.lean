import Desingularization.FunctorialResolution.Ingredients.NormalizationProperties
import Desingularization.FunctorialResolution.TotalFractions.TotalFractionRings
universe u

namespace Desingularization.FunctorialResolution

open Polynomial

theorem NormalizationIsNormal.exists_idempotent_of_isArtinianRing {Q : Type*} [CommRing Q] [IsArtinianRing Q] [IsReduced Q]
    (m : Ideal Q) : ∃ e : Q, e - 1 ∈ m ∧ ∀ x ∈ m, e * x = 0 := by
  classical
  have := IsArtinianRing.isSemisimpleRing_of_isReduced Q
  obtain ⟨n, hn⟩ := exists_isCompl m
  have h1 : (1 : Q) ∈ m ⊔ n := by
    rw [hn.sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h1
  refine ⟨b, ?_, fun x hx => ?_⟩
  · have hb1 : b - 1 = -a := by
      rw [← hab]
      ring
    rw [hb1]
    exact m.neg_mem ha
  · have hx' : b * x ∈ m ⊓ n := Submodule.mem_inf.mpr ⟨m.mul_mem_left b hx, n.mul_mem_right x hb⟩
    rw [hn.inf_eq_bot] at hx'
    exact (Submodule.mem_bot Q).mp hx'

theorem NormalizationIsNormal.isLocalization_map_nonZeroDivisors (A : Type u) [CommRing A] :
    IsLocalization (Submonoid.map (algebraMap A (integralClosure A (FractionRing A)))
      (nonZeroDivisors A)) (FractionRing A) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, a, ha, rfl⟩
    show IsUnit (algebraMap (integralClosure A (FractionRing A)) (FractionRing A)
      (algebraMap A (integralClosure A (FractionRing A)) a))
    rw [← IsScalarTower.algebraMap_apply]
    exact IsLocalization.map_units (FractionRing A) (⟨a, ha⟩ : nonZeroDivisors A)
  · intro z
    obtain ⟨⟨a, s⟩, hz⟩ := IsLocalization.surj (nonZeroDivisors A) z
    refine ⟨(algebraMap A (integralClosure A (FractionRing A)) a,
      ⟨algebraMap A (integralClosure A (FractionRing A)) s, Submonoid.mem_map_of_mem _ s.2⟩), ?_⟩
    show z * algebraMap (integralClosure A (FractionRing A)) (FractionRing A)
        (algebraMap A (integralClosure A (FractionRing A)) s) =
      algebraMap (integralClosure A (FractionRing A)) (FractionRing A)
        (algebraMap A (integralClosure A (FractionRing A)) a)
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    exact hz
  · intro x y h
    exact ⟨1, congrArg _ (Subtype.ext h)⟩

theorem NormalizationIsNormal.isIntegrallyClosed_of_localization {B R F : Type*} [CommRing B] [CommRing R] [IsDomain R] [Field F]
    [Algebra B R] (M : Submonoid B) [IsLocalization M R] (φ : R →+* F)
    (hφ : Function.Injective φ)
    (H : ∀ (y : F) (f : B[X]), f.Monic → f.eval₂ (φ.comp (algebraMap B R)) y = 0 →
      ∃ b : B, φ (algebraMap B R b) = y) :
    IsIntegrallyClosed R := by
  classical
  rw [isIntegrallyClosed_iff (FractionRing R)]
  intro x hx
  obtain ⟨m, f, hf, hfx⟩ := IsIntegral.exists_multiple_integral_of_isLocalization M x hx
  set ψ : FractionRing R →+* F := IsFractionRing.lift hφ with hψdef
  have hψ : ∀ r : R, ψ (algebraMap R (FractionRing R) r) = φ r := IsFractionRing.lift_algebraMap hφ
  have hcomp : ψ.comp (algebraMap B (FractionRing R)) = φ.comp (algebraMap B R) := by
    ext b
    rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply B R (FractionRing R)]
    exact hψ _
  obtain ⟨b, hb⟩ := H (ψ (m • x)) f hf (by
    rw [← hcomp, ← Polynomial.hom_eval₂, hfx, map_zero])
  have hsm : m • x = algebraMap R (FractionRing R) (algebraMap B R m) * x := by
    rw [Submonoid.smul_def, Algebra.smul_def, IsScalarTower.algebraMap_apply B R (FractionRing R)]
  have heq : algebraMap R (FractionRing R) (algebraMap B R b) =
      algebraMap R (FractionRing R) (algebraMap B R m) * x := by
    apply ψ.injective
    rw [hψ, hb, hsm]
  have hu := IsLocalization.map_units R m
  refine ⟨algebraMap B R b * ↑hu.unit⁻¹, ?_⟩
  have hm1 : algebraMap B R m * ↑hu.unit⁻¹ = 1 := hu.mul_val_inv
  rw [map_mul, heq, mul_comm (algebraMap R (FractionRing R) (algebraMap B R m)) x, mul_assoc,
    ← map_mul, hm1, map_one, mul_one]

theorem NormalizationIsNormal.localization_atPrime_normal_of_integrallyClosed {B Q : Type*} [CommRing B] [CommRing Q] [IsArtinianRing Q] [IsReduced Q]
    [Algebra B Q] (hinj : Function.Injective (algebraMap B Q)) (S : Submonoid B)
    [IsLocalization S Q] (hcl : ∀ q : Q, IsIntegral B q → ∃ b, algebraMap B Q b = q)
    (p : Ideal B) [p.IsPrime] :
    IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p) := by
  classical
  have hdisj : Disjoint ((⊥ : Ideal Q) : Set Q) (Submonoid.map (algebraMap B Q) p.primeCompl : Set Q) := by
    rw [Set.disjoint_left]
    rintro x hx ⟨t, ht, rfl⟩
    have ht0 : t = 0 := hinj (by simpa using hx)
    exact ht (ht0 ▸ p.zero_mem)
  obtain ⟨m, hmP, -, hmT⟩ := Ideal.exists_le_prime_disjoint ⊥ _ hdisj
  have := hmP
  have hmM : m.IsMaximal := IsArtinianRing.isMaximal_of_isPrime m
  let _ : Field (Q ⧸ m) := Ideal.Quotient.field m
  have hmB : ∀ t : B, t ∉ p → algebraMap B Q t ∉ m := fun t ht hm =>
    Set.disjoint_left.mp hmT hm ⟨t, ht, rfl⟩
  obtain ⟨e, he1, he⟩ := NormalizationIsNormal.exists_idempotent_of_isArtinianRing m
  have hee : e * e = e := by
    have h := he _ he1
    linear_combination h
  obtain ⟨e₀, he₀⟩ := hcl e ⟨X * (X - C 1), monic_X.mul (monic_X_sub_C 1), by
    simp only [eval₂_mul, eval₂_X, eval₂_sub, eval₂_one, map_one]
    exact he _ he1⟩
  have he₀p : e₀ ∉ p := by
    intro h
    have h1 : (1 - e₀) ∉ p := fun h' =>
      (Ideal.IsPrime.ne_top ‹p.IsPrime›) ((Ideal.eq_top_iff_one _).mpr (by simpa using p.add_mem h h'))
    apply hmB _ h1
    rw [map_sub, map_one, he₀]
    have h2 := m.neg_mem he1
    simpa using h2
  have hkill : ∀ b : B, algebraMap B Q b ∈ m → e₀ * b = 0 := fun b hb =>
    hinj (by rw [map_mul, he₀, map_zero]; exact he _ hb)
  have hunit : ∀ t : p.primeCompl, IsUnit ((Ideal.Quotient.mk m).comp (algebraMap B Q) t) := by
    intro t
    apply isUnit_iff_ne_zero.mpr
    rw [RingHom.comp_apply, ne_eq, Ideal.Quotient.eq_zero_iff_mem]
    exact hmB t t.2
  let φ : Localization.AtPrime p →+* (Q ⧸ m) :=
    IsLocalization.lift (M := p.primeCompl) (S := Localization.AtPrime p) hunit
  have hφeq : ∀ b : B, φ (algebraMap B (Localization.AtPrime p) b) =
      Ideal.Quotient.mk m (algebraMap B Q b) := fun b => IsLocalization.lift_eq hunit b
  have hφinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨⟨b, t⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl z
    dsimp only at hz ⊢
    have hspec := IsLocalization.mk'_spec (Localization.AtPrime p) b t
    have hb : φ (algebraMap B (Localization.AtPrime p) b) = 0 := by
      rw [← hspec, map_mul, hz, zero_mul]
    rw [hφeq, Ideal.Quotient.eq_zero_iff_mem] at hb
    exact (IsLocalization.mk'_eq_zero_iff b t).mpr ⟨⟨e₀, he₀p⟩, hkill b hb⟩
  have hdom : IsDomain (Localization.AtPrime p) := Function.Injective.isDomain φ hφinj
  refine ⟨hdom, NormalizationIsNormal.isIntegrallyClosed_of_localization p.primeCompl φ hφinj ?_⟩
  intro y f hf hfy
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective y
  have hcomp : φ.comp (algebraMap B (Localization.AtPrime p)) =
      (Ideal.Quotient.mk m).comp (algebraMap B Q) := IsLocalization.lift_comp hunit
  rw [hcomp, ← Polynomial.hom_eval₂, Ideal.Quotient.eq_zero_iff_mem] at hfy
  have hz : IsIntegral B (q * e) := by
    refine ⟨X * f, monic_X.mul hf, ?_⟩
    rw [eval₂_mul, eval₂_X]
    have h1 : e * eval₂ (algebraMap B Q) q f = 0 := he _ hfy
    have h2 : e * (eval₂ (algebraMap B Q) (q * e) f - eval₂ (algebraMap B Q) q f) = 0 := by
      obtain ⟨c, hc⟩ := Polynomial.sub_dvd_eval_sub (q * e) q (f.map (algebraMap B Q))
      rw [Polynomial.eval_map, Polynomial.eval_map] at hc
      rw [hc]
      linear_combination (q * c) * hee
    linear_combination q * h2 + q * h1
  obtain ⟨b, hb⟩ := hcl _ hz
  refine ⟨b, ?_⟩
  have hmk : Ideal.Quotient.mk m e = 1 := by
    rw [← map_one (Ideal.Quotient.mk m), Ideal.Quotient.eq]
    exact he1
  rw [hφeq, hb, map_mul, hmk, mul_one]

theorem normalization_isNormal_of_totalFractionRing (hT : Ingredients.TotalFractionRingArtinianReduced.{u}) : Ingredients.NormalizationIsNormal.{u} := by
  intro A _ _ _ p _
  obtain ⟨hart, hred⟩ := hT A
  have := hart
  have := hred
  have := NormalizationIsNormal.isLocalization_map_nonZeroDivisors A
  refine NormalizationIsNormal.localization_atPrime_normal_of_integrallyClosed
    (B := integralClosure A (FractionRing A)) (Q := FractionRing A) Subtype.val_injective
    (Submonoid.map (algebraMap A (integralClosure A (FractionRing A))) (nonZeroDivisors A))
    (fun q hq => ?_) p
  have hq' : q ∈ integralClosure (integralClosure A (FractionRing A)) (FractionRing A) := hq
  rw [integralClosure_idem, Algebra.mem_bot] at hq'
  obtain ⟨b, hb⟩ := hq'
  exact ⟨b, hb⟩

theorem normalization_isNormal : Ingredients.NormalizationIsNormal.{u} := by
  exact normalization_isNormal_of_totalFractionRing TotalFractions.total_fractions

end Desingularization.FunctorialResolution
