import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.NormalizedBlowupProjectionHypotheses
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.AscendingCharts.BlowupProjection.ProductChartBlowup

namespace IntegralSaturation

universe u

namespace IntegralSubring

theorem isIntegral_subring_of_isIntegral {E B : Type*} [CommRing E] [CommRing B] [Algebra B E] (D : Subring E)
    (h : ∀ b : B, algebraMap B E b ∈ D) {x : E} (hx : IsIntegral B x) : IsIntegral D x := by
  let : Algebra B D := ((algebraMap B E).codRestrict D h).toAlgebra
  have : IsScalarTower B D E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact hx.tower_top

theorem isIntegral_of_isIntegral_range {T E : Type*} [CommRing T] [CommRing E] (g : T →+* E) {x : E}
    (hx : IsIntegral g.range x) : @IsIntegral T E _ _ g.toAlgebra x := by
  let : Algebra T E := g.toAlgebra
  let : Algebra T g.range := g.rangeRestrict.toAlgebra
  have : IsScalarTower T g.range E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.IsIntegral T g.range := ⟨fun y => by
    obtain ⟨y, t, rfl⟩ := y
    have : (⟨g t, t, rfl⟩ : g.range) = algebraMap T g.range t := rfl
    rw [this]; exact isIntegral_algebraMap⟩
  exact isIntegral_trans x hx

end IntegralSubring

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.AscendingCharts.BlowupProjection.ProductChartBlowup.IntegralSaturation.IntegralSubring in
attribute [local instance] MvPolynomial.algebraMvPolynomial in
theorem mem_adjoin_integralClosure_of_isIntegral_adjoin : ∀ (k K K' : Type u) [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
    (ι : K →ₐ[k] K') {N : ℕ} (z : Fin N → K') (A : Subalgebra k K),
    AlgebraicIndependent ι.toRingHom.fieldRange z → Subfield.closure (Set.range ι ∪ Set.range z) = ⊤ →
    ∀ x : K', IsIntegral (Algebra.adjoin k (ι '' (A : Set K) ∪ Set.range z)) x →
      x ∈ Algebra.adjoin k (ι '' {y : K | IsIntegral A y} ∪ Set.range z) := by
  intro k K K' _ _ _ _ _ ι N z A hz hcl x hx
  classical
  set Θ : MvPolynomial (Fin N) K →+* K' := MvPolynomial.eval₂Hom ι.toRingHom z with hΘ
  have hρ : Function.Injective ι.toRingHom.rangeRestrictField := fun a b h => by
    have := congrArg Subtype.val h
    exact ι.toRingHom.injective this
  have hΘinj : Function.Injective Θ := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    have h1 : MvPolynomial.aeval z (MvPolynomial.map ι.toRingHom.rangeRestrictField p) = 0 := by
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
      exact hp
    have h2 := (algebraicIndependent_iff.mp hz) _ h1
    exact (MvPolynomial.map_injective _ hρ) (by rw [h2, map_zero])
  set D : Subring K' := Θ.range with hD
  let eD : MvPolynomial (Fin N) K ≃+* D :=
    RingEquiv.ofBijective Θ.rangeRestrict ⟨fun a b h => hΘinj (congrArg Subtype.val h), Θ.rangeRestrict_surjective⟩
  have : UniqueFactorizationMonoid D := eD.toMulEquiv.uniqueFactorizationMonoid inferInstance
  have : IsIntegrallyClosed D := UniqueFactorizationMonoid.instIsIntegrallyClosed
  have hSD : Subring.closure (Set.range ι ∪ Set.range z) ≤ D := by
    rw [Subring.closure_le]
    rintro y (⟨c, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨MvPolynomial.C c, by simp [hΘ]⟩
    · exact ⟨MvPolynomial.X i, by simp [hΘ]⟩
  have : FaithfulSMul D K' := (faithfulSMul_iff_algebraMap_injective D K').mpr Subtype.val_injective
  have : IsFractionRing D K' := IsFractionRing.of_field _ _ fun y => by
    have hy : y ∈ Subfield.closure (Set.range ι ∪ Set.range z) := by rw [hcl]; trivial
    obtain ⟨a, ha, b, hb, rfl⟩ := Subfield.mem_closure_iff.mp hy
    exact ⟨⟨a, hSD ha⟩, ⟨b, hSD hb⟩, rfl⟩
  set B := Algebra.adjoin k (ι '' (A : Set K) ∪ Set.range z) with hB
  let g : MvPolynomial (Fin N) A →+* K' := Θ.comp (MvPolynomial.map (algebraMap A K))
  have hBg : ∀ b : B, algebraMap B K' b ∈ g.range := by
    have hk : ∀ c : k, algebraMap k K' c ∈ g.range.toSubsemiring := fun c =>
      ⟨MvPolynomial.C (algebraMap k A c), by simp [g, hΘ]⟩
    let S' : Subalgebra k K' := ⟨g.range.toSubsemiring, hk⟩
    have hle : B ≤ S' := Algebra.adjoin_le (by
      rintro y (⟨a, ha, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨MvPolynomial.C ⟨a, ha⟩, by simp [g, hΘ]⟩
      · exact ⟨MvPolynomial.X i, by simp [g, hΘ]⟩)
    intro b; exact hle b.2
  have hxg : IsIntegral g.range x := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.AscendingCharts.BlowupProjection.ProductChartBlowup.IntegralSaturation.IntegralSubring.isIntegral_subring_of_isIntegral _ hBg hx
  have hxD : IsIntegral D x := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.AscendingCharts.BlowupProjection.ProductChartBlowup.IntegralSaturation.IntegralSubring.isIntegral_subring_of_isIntegral D (fun y => by
    obtain ⟨y, t, rfl⟩ := y
    exact ⟨MvPolynomial.map (algebraMap A K) t, rfl⟩) hxg
  obtain ⟨⟨_, f, rfl⟩, hf⟩ := IsIntegrallyClosed.isIntegral_iff.mp hxD
  change Θ f = x at hf
  let _ : Algebra (MvPolynomial (Fin N) A) K' := g.toAlgebra
  have hxT : IsIntegral (MvPolynomial (Fin N) A) x := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.AscendingCharts.BlowupProjection.ProductChartBlowup.IntegralSaturation.IntegralSubring.isIntegral_of_isIntegral_range g hxg
  let Θ' : MvPolynomial (Fin N) K →ₐ[MvPolynomial (Fin N) A] K' := { Θ with commutes' := fun _ => rfl }
  have hfT : IsIntegral (MvPolynomial (Fin N) A) f :=
    (isIntegral_algHom_iff Θ' hΘinj).mp (by rw [show Θ' f = x from hf]; exact hxT)
  have hc := MvPolynomial.isIntegral_iff_isIntegral_coeff.mp hfT
  rw [← hf, hΘ, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq']
  set S₁ := Algebra.adjoin k (ι '' {y : K | IsIntegral A y} ∪ Set.range z)
  have h1 : ∀ d, ι.toRingHom (f.coeff d) ∈ S₁ := fun d =>
    Algebra.subset_adjoin (Set.mem_union_left _ ⟨_, hc d, rfl⟩)
  have h2 : ∀ i, z i ∈ S₁ := fun i => Algebra.subset_adjoin (Set.mem_union_right _ ⟨i, rfl⟩)
  exact Subalgebra.sum_mem S₁ fun d _ => Subalgebra.mul_mem S₁ (h1 d)
    (Subalgebra.prod_mem S₁ fun i _ => Subalgebra.pow_mem S₁ (h2 i) _)

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_isIntegral_pow_mul (E D : Subalgebra k K) {h : K} (hE : h ∈ E) (hhD : h ∈ D)
    (hD : ∀ d ∈ D, ∃ n : ℕ, h ^ n * d ∈ E) {x : K} (hx : IsIntegral D x) :
    ∃ n : ℕ, IsIntegral E (h ^ n * x) := by
  classical
  obtain ⟨p, hmon, hp⟩ := hx
  choose nf hnf using fun i => hD _ (p.coeff i).2
  set n := ∑ i ∈ Finset.range (p.natDegree + 1), nf i with hn
  have hcoef : ∀ i, h ^ n * ((p.coeff i : D) : K) ∈ E := by
    intro i
    by_cases hi : i ≤ p.natDegree
    · have hle : nf i ≤ n :=
        Finset.single_le_sum (fun j _ => Nat.zero_le (nf j)) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
      have : h ^ n * ((p.coeff i : D) : K) = h ^ (n - nf i) * (h ^ nf i * (p.coeff i : K)) := by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
      rw [this]; exact E.mul_mem (E.pow_mem hE _) (hnf i)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.1 hi)]
      simp
  set s : D := ⟨h ^ n, D.pow_mem hhD n⟩ with hs
  set q := p.scaleRoots s with hq
  have hq0 : Polynomial.aeval (algebraMap D K s * x) q = 0 :=
    Polynomial.scaleRoots_aeval_eq_zero (by rwa [Polynomial.aeval_def])
  have hqmon : q.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hq, Polynomial.natDegree_scaleRoots,
      Polynomial.coeff_scaleRoots_natDegree]
    exact hmon
  set qK := q.map (algebraMap D K) with hqK
  have hlift : qK ∈ Polynomial.lifts (algebraMap E K) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    rw [hqK, Polynomial.coeff_map, hq, Polynomial.coeff_scaleRoots]
    have hmem : (((p.coeff i * s ^ (p.natDegree - i) : D)) : K) ∈ E := by
      by_cases hi : i < p.natDegree
      · obtain ⟨m, hm⟩ : ∃ m, p.natDegree - i = m + 1 := ⟨p.natDegree - i - 1, by omega⟩
        have : (((p.coeff i * s ^ (p.natDegree - i) : D)) : K) = h ^ (n * m) * (h ^ n * (p.coeff i : K)) := by
          rw [hm]; simp only [MulMemClass.coe_mul, SubmonoidClass.coe_pow, hs]; ring
        rw [this]; exact E.mul_mem (E.pow_mem hE _) (hcoef i)
      · by_cases hi' : i = p.natDegree
        · subst hi'
          rw [Nat.sub_self, pow_zero, mul_one]
          have h1 : p.coeff p.natDegree = 1 := hmon
          rw [h1]; exact E.one_mem
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
          simp
    exact ⟨⟨_, hmem⟩, rfl⟩
  obtain ⟨q', hq'map, -, hq'mon⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift (hqmon.map _)
  refine ⟨n, q', hq'mon, ?_⟩
  rw [← Polynomial.eval_map, hq'map, hqK, Polynomial.eval_map, ← Polynomial.aeval_def]
  exact hq0

def saturationByPowers (E : Subalgebra k K) {h : K} (hE : h ∈ E) : Subalgebra k K where
  carrier := {w | ∃ n : ℕ, h ^ n * w ∈ E}
  mul_mem' := by
    rintro a b ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    have : h ^ (n + m) * (a * b) = (h ^ n * a) * (h ^ m * b) := by ring
    rw [this]; exact E.mul_mem hn hm
  add_mem' := by
    rintro a b ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    have : h ^ (n + m) * (a + b) = h ^ m * (h ^ n * a) + h ^ n * (h ^ m * b) := by ring
    rw [this]
    exact E.add_mem (E.mul_mem (E.pow_mem hE m) hn) (E.mul_mem (E.pow_mem hE n) hm)
  algebraMap_mem' := fun c => ⟨0, by rw [pow_zero, one_mul]; exact E.algebraMap_mem c⟩

theorem isIntegral_map_of_forall_mem {Kb : Type u} [Field Kb] [Algebra k Kb] (ι : Kb →ₐ[k] K) (C : Subalgebra k Kb)
    (D : Subalgebra k K) (hCD : ∀ c ∈ C, ι c ∈ D) {t : Kb} (ht : IsIntegral C t) : IsIntegral D (ι t) := by
  obtain ⟨p, hmon, hp⟩ := ht
  let g : C →+* D := (ι.toRingHom.comp (algebraMap C Kb)).codRestrict D.toSubsemiring (fun c => hCD c c.2)
  refine ⟨p.map g, hmon.map g, ?_⟩
  rw [Polynomial.eval₂_map]
  have hcomp : (algebraMap D K).comp g = ι.toRingHom.comp (algebraMap C Kb) := by
    ext c; rfl
  rw [hcomp]
  have := Polynomial.hom_eval₂ p (algebraMap C Kb) ι.toRingHom t
  rw [hp, map_zero] at this
  exact this.symm

end IntegralSaturation

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.AscendingCharts.BlowupProjection.ProductChartBlowup
