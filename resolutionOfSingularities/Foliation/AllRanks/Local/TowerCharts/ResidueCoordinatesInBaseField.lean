import Foliation.AllRanks.Local.TowerCharts.IntegralityOverBase

universe u

namespace Foliation.AllRanks.Local.TowerCharts

open Statement.RationalCharts Curves.Local.Derivations IsLocalRing

section Gen

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem isIntegral_self_of_mem (O : Subalgebra k E) {z : E} (hz : z ∈ O) : IsIntegral O z := by
  have : z = algebraMap O E ⟨z, hz⟩ := rfl
  rw [this]; exact isIntegral_algebraMap

theorem isIntegral_algEquiv_apply {K : IntermediateField k E} {O : Subalgebra k E} (hOK : ∀ z ∈ O, z ∈ K)
    (τ : E ≃ₐ[K] E) {x : E} (hx : IsIntegral O x) : IsIntegral O (τ x) := by
  obtain ⟨p, hp, hev⟩ := hx
  refine ⟨p, hp, ?_⟩
  have h := Polynomial.hom_eval₂ p (algebraMap O E) (τ : E →+* E) x
  have hc : (τ : E →+* E).comp (algebraMap O E) = algebraMap O E := by
    ext z
    show τ (z : E) = (z : E)
    exact τ.commutes ⟨(z : E), hOK _ z.2⟩
  rw [hc] at h
  calc Polynomial.eval₂ (algebraMap O E) (τ x) p = (τ : E →+* E) (Polynomial.eval₂ (algebraMap O E) x p) := h.symm
    _ = 0 := by rw [hev, map_zero]

theorem false_of_aut_unit_eq_nontrivial_root_mul [CharZero k] {K : IntermediateField k E} (O Os : Subalgebra k E) [IsLocalRing Os]
    (hOK : ∀ z ∈ O, z ∈ K) (hOOs : O ≤ Os) (hOsint : ∀ z ∈ Os, IsIntegral O z)
    (τ : E ≃ₐ[K] E) {f a ζ : E} {M : ℕ} (hM : 0 < M) (hf : f ∈ Os) (hfu : IsUnit (⟨f, hf⟩ : Os))
    (ha : a ∈ O) (u : Os) (hu : (u : E) = f - a) (hum : u ∈ maximalIdeal Os)
    (hζ : ζ ^ M = 1) (hζ1 : ζ ≠ 1) (hτ : τ f = ζ * f) : False := by
  classical
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  let B : Subalgebra O E := integralClosure O E
  let ψ : B →+* B :=
    { toFun := fun x => ⟨τ x, isIntegral_algEquiv_apply hOK τ x.2⟩
      map_one' := by ext; simp
      map_mul' := by intros; ext; simp
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp }
  have hψ : ∀ x : B, (ψ x : E) = τ x := fun _ => rfl
  have hψs : Function.Surjective ψ := fun y =>
    ⟨⟨τ.symm y, isIntegral_algEquiv_apply hOK τ.symm y.2⟩, Subtype.ext (by rw [hψ]; simp)⟩
  let φ : Os →+* B :=
    { toFun := fun z => ⟨z, hOsint z z.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hφ : ∀ z : Os, (φ z : E) = z := fun _ => rfl
  have hφint : φ.IsIntegral := by
    intro b
    obtain ⟨p, hp, hev⟩ := b.2
    let i : O →+* Os := (Subalgebra.inclusion hOOs).toRingHom
    refine ⟨p.map i, hp.map i, ?_⟩
    rw [Polynomial.eval₂_map]
    apply Subtype.ext
    have h := Polynomial.hom_eval₂ p (φ.comp i) (B.val : B →+* E) b
    have hc : (B.val : B →+* E).comp (φ.comp i) = algebraMap O E := by ext; rfl
    rw [hc] at h
    exact h.trans hev
  have key : ∀ Q : Ideal B, Q.IsMaximal → φ u ∈ Q := by
    intro Q hQ
    have hmax := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal' φ hφint Q
    have he : Q.comap φ = maximalIdeal Os := IsLocalRing.eq_maximalIdeal hmax
    have : u ∈ Q.comap φ := by rw [he]; exact hum
    exact this
  obtain ⟨N, hN⟩ := Ideal.exists_maximal B
  have h1 : φ u ∈ N := key N hN
  have h2 : ψ (φ u) ∈ N := key (N.comap ψ) (Ideal.comap_isMaximal_of_surjective ψ hψs)
  have hfB : IsIntegral O f := hOsint f hf
  have hζB : IsIntegral O ζ := IsIntegral.of_pow hM (by rw [hζ]; exact isIntegral_one)
  let fB : B := ⟨f, hfB⟩
  let ζB : B := ⟨ζ, hζB⟩
  have hτa : τ a = a := τ.commutes ⟨a, hOK a ha⟩
  have h3 : (ζB - 1) * fB ∈ N := by
    have : (ζB - 1) * fB = ψ (φ u) - φ u := by
      apply Subtype.ext
      simp only [Subalgebra.coe_mul, Subalgebra.coe_sub, Subalgebra.coe_one, hψ, hφ, hu, map_sub, hτ, hτa]
      show (ζ - 1) * f = ζ * f - a - (f - a)
      ring
    rw [this]; exact N.sub_mem h2 h1
  have hfN : fB ∉ N := by
    intro h
    obtain ⟨v, hv⟩ := hfu.exists_right_inv
    have : fB * φ v = 1 := by
      apply Subtype.ext
      have := congrArg Subtype.val hv
      simpa [hφ] using this
    exact hN.ne_top (Ideal.eq_top_of_isUnit_mem _ (N.mul_mem_right (φ v) h) (by rw [this]; exact isUnit_one))
  have hζN : ζB - 1 ∈ N := (hN.isPrime.mem_or_mem h3).resolve_right hfN
  have hζBM : ζB ^ M = 1 := Subtype.ext (by simp [ζB, hζ])
  have hζB1 : ζB - 1 ≠ 0 := fun h => hζ1 (by
    have := congrArg Subtype.val h
    simpa [ζB, sub_eq_zero] using this)
  have hsum : ∑ i ∈ Finset.range M, ζB ^ i = 0 := by
    have := mul_geom_sum ζB M
    rw [hζBM, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_left hζB1
  have hMN : ((M : ℕ) : B) ∈ N := by
    have hs : ∑ i ∈ Finset.range M, (ζB ^ i - 1) ∈ N := by
      refine N.sum_mem (fun i _ => ?_)
      obtain ⟨c, hc⟩ := sub_one_dvd_pow_sub_one ζB i
      rw [hc]; exact N.mul_mem_right c hζN
    rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      zero_sub] at hs
    exact neg_mem_iff.1 hs
  have hMinv : ((M : E))⁻¹ ∈ O := by
    have := O.algebraMap_mem ((M : k)⁻¹)
    simpa using this
  have hMu : ((M : ℕ) : B) * ⟨((M : E))⁻¹, isIntegral_of_subalgebra_le (le_refl O) (isIntegral_self_of_mem O hMinv)⟩ = 1 := by
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, Subalgebra.coe_one]
    have : ((((M : ℕ) : B)) : E) = (M : E) := by simp
    rw [this]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Nat.pos_iff_ne_zero.1 hM))
  exact hN.ne_top (Ideal.eq_top_of_isUnit_mem _ (N.mul_mem_right _ hMN) (by rw [hMu]; exact isUnit_one))

end Gen

section Data

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E} {n ρ : ℕ} {C : RationalChart D}

theorem prod_zpow_n_pow_rootOrder_mem_K (hV : D.IsValidWithoutGoodOrDensity n ρ) (al : Fin D.numBoundary → ℤ) :
    (∏ i, D.n i ^ al i) ^ D.rootOrder ∈ D.K := by
  rw [← Finset.prod_pow]
  refine D.K.toSubfield.prod_mem (fun i _ => ?_)
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
  exact D.K.toSubfield.zpow_mem (n_pow_rootOrder_mem_K hV i) _

theorem eps_ne_zero_of_isUnitMulMonomial (hA : C.MonomialCondition) {z : E} (hz : z ∈ C.R) (hU : C.IsUnitMulMonomial z) :
    C.toAmbient ⟨z, hz⟩ ≠ 0 := by
  obtain ⟨w, hw, b, hzb⟩ := hU
  have he : (⟨z, hz⟩ : C.R) = w * ∏ j, C.monomialParam j ^ b j := by
    apply Subtype.ext
    show z = _
    rw [hzb]; simp [RationalChart.monomial]
  rw [he, map_mul, map_prod]
  refine mul_ne_zero (hw.map C.toAmbient).ne_zero (Finset.prod_ne_zero_iff.2 (fun j _ => ?_))
  rw [map_pow]; exact pow_ne_zero _ (hA.2.2.2.1 j)

theorem tt_mem_R (hCh : C.IsChart) (j : Fin C.d) : C.transcendenceBasis j ∈ C.R := hCh.isHenselizationAtOrigin.1 _ (hCh.transcendenceBasis_mem j)

theorem eps_tt_ne_zero (hCh : C.IsChart) (j : Fin C.d) : C.toAmbient ⟨C.transcendenceBasis j, tt_mem_R hCh j⟩ ≠ 0 := by
  have h0 : C.transcendenceBasis j ≠ 0 := fun h => hCh.transcendenceBasis_algebraicIndependent.transcendental j (h ▸ isAlgebraic_zero)
  have hinv : (C.transcendenceBasis j)⁻¹ ∈ C.R := hCh.isHenselizationAtOrigin.1 _ (C.κ.inv_mem (hCh.transcendenceBasis_mem j))
  have hu : IsUnit (⟨C.transcendenceBasis j, tt_mem_R hCh j⟩ : C.R) :=
    IsUnit.of_mul_eq_one ⟨_, hinv⟩ (Subtype.ext (by simp [mul_inv_cancel₀ h0]))
  exact (hu.map C.toAmbient).ne_zero

theorem tt_mem_K [CharZero k] (hV : D.IsValidWithoutGoodOrDensity n ρ) (hR : C.IsOfRationalType) (j : Fin C.d) : C.transcendenceBasis j ∈ D.K := by
  obtain ⟨hCh, hA, -, hQ, -⟩ := hR
  obtain ⟨f, g, hfg, ⟨k₀, hk₀, al, hf⟩, hfint, hgA, hg0, hgU⟩ := hQ.2.1 j
  have hgK : g ∈ D.K := hV.A_subset_K hgA
  suffices hfK : f ∈ D.K by rw [hfg]; exact D.K.div_mem hfK hgK
  by_cases hνK : (∏ i, D.n i ^ al i) ∈ D.K
  · rw [hf]; exact D.K.mul_mem hk₀ hνK
  by_cases hk0 : k₀ = 0
  · rw [hf, hk0, zero_mul]; exact D.K.zero_mem
  exfalso
  have hν0 : (∏ i, D.n i ^ al i) ≠ 0 := fun h => hνK (h ▸ D.K.zero_mem)
  have hf0 : f ≠ 0 := by rw [hf]; exact mul_ne_zero hk0 hν0
  have hfOs : f ∈ D.boundaryNormalization := by
    refine ⟨?_, ?_⟩
    · show IsIntegral D.localRing f
      exact isIntegral_of_subalgebra_le (A_le_O hV) hfint
    · show f ∈ D.adjoinBoundary
      rw [hf]; exact mul_prod_zpow_n_mem_Kn hk₀ al
  have hm : 0 < D.rootOrder := hV.isWeakKummerData.1
  have hfm : f ^ D.rootOrder ∈ D.K := by
    rw [hf, mul_pow]; exact D.K.mul_mem (pow_mem hk₀ D.rootOrder) (prod_zpow_n_pow_rootOrder_mem_K hV al)
  have hfmA : f ^ D.rootOrder ∈ D.A := mem_A_of_mem_K_of_isIntegral hV hfm (hfint.pow _)
  have hgR : g ∈ C.R := hCh.A_subset_R ⟨g, hgA⟩
  have hfeq : f = C.transcendenceBasis j * g := by rw [hfg, div_mul_cancel₀ _ hg0]
  have hfR : f ∈ C.R := by rw [hfeq]; exact C.R.mul_mem (tt_mem_R hCh j) hgR
  obtain ⟨hloc, hnorm⟩ := hV.isNormalized

  have hunit : IsUnit (⟨f, hfOs⟩ : D.boundaryNormalization) := by
    by_contra hnu
    have hpT : (⟨f ^ D.rootOrder, hfmA⟩ : D.A) ∈ D.supportPrime := by
      by_contra hnp
      apply hnu
      have hinv : (f ^ D.rootOrder)⁻¹ ∈ D.localRing := Algebra.subset_adjoin ⟨1, ⟨f ^ D.rootOrder, hfmA⟩, hnp, by simp⟩
      refine IsUnit.of_mul_eq_one ⟨f ^ (D.rootOrder - 1) * (f ^ D.rootOrder)⁻¹,
        D.boundaryNormalization.mul_mem (D.boundaryNormalization.pow_mem hfOs _) (mem_boundaryNormalization_of_mem_O hV hinv)⟩ (Subtype.ext ?_)
      show f * (f ^ (D.rootOrder - 1) * (f ^ D.rootOrder)⁻¹) = 1
      rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hm, mul_inv_cancel₀ (pow_ne_zero _ hf0)]
    have hρ : D.ρ ⟨f ^ D.rootOrder, hfmA⟩ = 0 := by
      have h' : (⟨f ^ D.rootOrder, hfmA⟩ : D.A) ∈ RingHom.ker D.ρ := by rw [hV.ker_ρ]; exact hpT
      exact (RingHom.mem_ker).1 h'
    have hε : C.toAmbient ⟨f ^ D.rootOrder, C.R.pow_mem hfR _⟩ = 0 := by
      rw [← hρ]; exact hCh.toAmbient_A ⟨f ^ D.rootOrder, hfmA⟩ _
    have hpow : (⟨f ^ D.rootOrder, C.R.pow_mem hfR _⟩ : C.R) = (⟨f, hfR⟩ : C.R) ^ D.rootOrder := rfl
    rw [hpow, map_pow] at hε
    have hε0 : C.toAmbient ⟨f, hfR⟩ = 0 := pow_eq_zero_iff (Nat.pos_iff_ne_zero.1 hm) |>.1 hε
    have hsplit : (⟨f, hfR⟩ : C.R) = ⟨C.transcendenceBasis j, tt_mem_R hCh j⟩ * ⟨g, hgR⟩ := Subtype.ext hfeq
    rw [hsplit, map_mul] at hε0
    exact mul_ne_zero (eps_tt_ne_zero hCh j) (eps_ne_zero_of_isUnitMulMonomial hA hgR hgU) hε0

  obtain ⟨a', ha'O, ha'm⟩ := hnorm ⟨f, hfOs⟩
  have : CharZero D.K := charZero_of_injective_algebraMap (algebraMap k D.K).injective
  have := hV.isAlgClosed
  have := hV.isAlgebraic
  have : IsAlgClosure D.K E := ⟨hV.isAlgClosed, hV.isAlgebraic⟩
  have hgal : IsGalois D.K E := isGalois_iff.2 ⟨inferInstance, IsAlgClosure.normal D.K E⟩
  have hfix : ¬ ∀ τ : E ≃ₐ[D.K] E, τ (∏ i, D.n i ^ al i) = ∏ i, D.n i ^ al i := by
    intro h
    obtain ⟨x, hx⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (∏ i, D.n i ^ al i)).2 h
    exact hνK (by rw [← hx]; exact x.2)
  push_neg at hfix
  obtain ⟨τ, hτν⟩ := hfix
  obtain ⟨ζ, hζm, hτζ⟩ := exists_rootOfUnity_mul_of_pow_mem (τ : E →ₐ[D.K] E) (prod_zpow_n_pow_rootOrder_mem_K hV al)
  have hτζ' : τ (∏ i, D.n i ^ al i) = ζ * ∏ i, D.n i ^ al i := hτζ
  have hζ1 : ζ ≠ 1 := fun h => hτν (by rw [hτζ', h, one_mul])
  have hτk : τ k₀ = k₀ := τ.commutes ⟨k₀, hk₀⟩
  have hτf : τ f = ζ * f := by rw [hf, map_mul, hτk, hτζ']; ring
  exact false_of_aut_unit_eq_nontrivial_root_mul D.localRing D.boundaryNormalization (K := D.K) (fun z hz => mem_K_of_mem_O hV hz) (fun z hz => mem_boundaryNormalization_of_mem_O hV hz)
    (fun z hz => hz.1) τ hm hfOs hunit ha'O (⟨f, hfOs⟩ - a') rfl ha'm hζm hζ1 hτf

end Data

end Foliation.AllRanks.Local.TowerCharts
