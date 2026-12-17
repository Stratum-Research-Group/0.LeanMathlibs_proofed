import Foliation.AllRanks.Local.TowerCharts.HomogeneousUnitsInBaseField
import Foliation.AllRanks.Local.Slicing.FirstGrading
import Foliation.AllRanks.Local.Slicing.SliceDataForLowerRank

universe u

namespace Foliation.AllRanks.Local.TerminalCase

set_option linter.style.haveILetI false

open IsLocalRing Statement.RationalCharts Slicing Polynomial

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E} {n ρ : ℕ}

theorem isGalois_of_intermediateField [CharZero k] (hV : D.IsValidWithoutGoodOrDensity n ρ) (F : IntermediateField D.K E) : IsGalois F E := by
  haveI := hV.isAlgClosed
  haveI := hV.isAlgebraic
  haveI : CharZero D.K := charZero_of_injective_algebraMap (algebraMap k D.K).injective
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap D.K F).injective
  haveI : Algebra.IsAlgebraic F E := Algebra.IsAlgebraic.tower_top (K := D.K) F
  haveI : IsAlgClosure F E := ⟨hV.isAlgClosed, inferInstance⟩
  exact isGalois_iff.2 ⟨inferInstance, IsAlgClosure.normal F E⟩

theorem isGalois_base [CharZero k] (hV : D.IsValidWithoutGoodOrDensity n ρ) : IsGalois D.K E := by
  haveI := hV.isAlgClosed
  haveI := hV.isAlgebraic
  haveI : CharZero D.K := charZero_of_injective_algebraMap (algebraMap k D.K).injective
  haveI : IsAlgClosure D.K E := ⟨hV.isAlgClosed, hV.isAlgebraic⟩
  exact isGalois_iff.2 ⟨inferInstance, IsAlgClosure.normal D.K E⟩

theorem mem_of_forall_algEquiv_fixed [CharZero k] (hV : D.IsValidWithoutGoodOrDensity n ρ) (F : IntermediateField D.K E) {x : E}
    (h : ∀ τ : E ≃ₐ[F] E, τ x = x) : x ∈ F := by
  haveI := isGalois_of_intermediateField hV F
  obtain ⟨y, hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed x).2 h
  rw [← hy]; exact y.2

theorem mem_K_of_forall_algEquiv_fixed [CharZero k] (hV : D.IsValidWithoutGoodOrDensity n ρ) {x : E} (h : ∀ τ : E ≃ₐ[D.K] E, τ x = x) :
    x ∈ D.K := by
  haveI := isGalois_base hV
  obtain ⟨y, hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed x).2 h
  rw [← hy]; exact y.2

noncomputable def adjoinKummerRoots (D : UniformizationData k Ω E) : IntermediateField D.K E := IntermediateField.adjoin D.K (Set.range D.n)

theorem mem_adjoinKummerRoots_iff {x : E} : x ∈ adjoinKummerRoots D ↔ x ∈ D.adjoinBoundary := Iff.rfl

theorem mem_K_of_mem_Kn_isIntegral [CharZero k] (hV : D.IsValidWithoutGoodOrDensity n ρ) {β : E} (hβ : β ∈ D.adjoinBoundary) (hk : IsIntegral k β) :
    β ∈ D.K := by
  classical
  by_contra hβK
  obtain ⟨τ, hτ⟩ : ∃ τ : E ≃ₐ[D.K] E, τ β ≠ β := by
    by_contra hc
    push Not at hc
    exact hβK (mem_K_of_forall_algEquiv_fixed hV hc)
  obtain ⟨hloc, hnorm⟩ := hV.isNormalized
  haveI := hloc
  have hOK : ∀ z ∈ D.localRing, z ∈ D.K := fun z hz => TowerCharts.mem_K_of_mem_O hV hz
  have hβO : IsIntegral D.localRing β := hk.tower_top
  have hβs : β ∈ D.boundaryNormalization := ⟨hβO, hβ⟩
  obtain ⟨a', ha'O, ha'm⟩ := hnorm ⟨β, hβs⟩
  let B : Subalgebra D.localRing E := integralClosure D.localRing E
  let ψ : B →+* B :=
    { toFun := fun x => ⟨τ x, TowerCharts.isIntegral_algEquiv_apply hOK τ x.2⟩
      map_one' := by ext; simp
      map_mul' := by intros; ext; simp
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp }
  have hψ : ∀ x : B, (ψ x : E) = τ x := fun _ => rfl
  have hψs : Function.Surjective ψ := fun y =>
    ⟨⟨τ.symm y, TowerCharts.isIntegral_algEquiv_apply hOK τ.symm y.2⟩, Subtype.ext (by rw [hψ]; simp)⟩
  let φ : D.boundaryNormalization →+* B :=
    { toFun := fun z => ⟨z, z.2.1⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hφ : ∀ z : D.boundaryNormalization, (φ z : E) = z := fun _ => rfl
  have hOOs : D.localRing ≤ D.boundaryNormalization := fun z hz => TowerCharts.mem_boundaryNormalization_of_mem_O hV hz
  have hφint : φ.IsIntegral := by
    intro b
    obtain ⟨p, hp, hev⟩ := b.2
    let i : D.localRing →+* D.boundaryNormalization := (Subalgebra.inclusion hOOs).toRingHom
    refine ⟨p.map i, hp.map i, ?_⟩
    rw [Polynomial.eval₂_map]
    apply Subtype.ext
    have h := Polynomial.hom_eval₂ p (φ.comp i) (B.val : B →+* E) b
    have hc : (B.val : B →+* E).comp (φ.comp i) = algebraMap D.localRing E := by ext; rfl
    rw [hc] at h
    exact h.trans hev
  set u : D.boundaryNormalization := ⟨β, hβs⟩ - a' with hu
  have key : ∀ Q : Ideal B, Q.IsMaximal → φ u ∈ Q := by
    intro Q hQ
    have hmax := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal' φ hφint Q
    have he : Q.comap φ = maximalIdeal D.boundaryNormalization := IsLocalRing.eq_maximalIdeal hmax
    have : u ∈ Q.comap φ := by rw [he]; exact ha'm
    exact this
  obtain ⟨N, hN⟩ := Ideal.exists_maximal B
  have h1 : φ u ∈ N := key N hN
  have h2 : ψ (φ u) ∈ N := key (N.comap ψ) (Ideal.comap_isMaximal_of_surjective ψ hψs)
  have hτa : τ (a' : E) = a' := τ.commutes ⟨a', hOK _ ha'O⟩

  have hdk : IsIntegral k (τ β - β) := by
    have h1 : IsIntegral k (τ β) := by
      have := hk.map ((τ : E →ₐ[D.K] E).restrictScalars k)
      exact this
    exact h1.sub hk
  have hd0 : τ β - β ≠ 0 := sub_ne_zero.2 hτ
  have hdiB : IsIntegral D.localRing (τ β - β)⁻¹ := hdk.inv.tower_top
  have hdN : ψ (φ u) - φ u ∈ N := N.sub_mem h2 h1
  have hdE : ((ψ (φ u) - φ u : B) : E) = τ β - β := by
    simp only [Subalgebra.coe_sub, hψ, hφ, hu, RingHom.map_sub, map_sub τ, hτa]
    ring
  have hone : (ψ (φ u) - φ u) * ⟨(τ β - β)⁻¹, hdiB⟩ = 1 := by
    apply Subtype.ext
    rw [Subalgebra.coe_mul, hdE]
    exact mul_inv_cancel₀ hd0
  exact hN.ne_top (Ideal.eq_top_of_isUnit_mem _ (N.mul_mem_right _ hdN) (by rw [hone]; exact isUnit_one))

open Classical in

theorem algEquiv_apply_mem_nthRoots {m : ℕ} (hm : 0 < m) {ζ : E} (hζ : ζ ^ m = 1) {F : IntermediateField D.K E}
    (σ : E ≃ₐ[F] E) : σ ζ ∈ (nthRoots m (1 : E)).toFinset := by
  rw [Multiset.mem_toFinset, mem_nthRoots hm, ← _root_.map_pow, hζ, _root_.map_one]

theorem mem_K_of_mem_Kn_of_mem_adjoin_rootOfUnity [CharZero k] (hV : D.IsValidWithoutGoodOrDensity n ρ) {m : ℕ} (hm : 0 < m) {ζ : E} (hζ : ζ ^ m = 1)
    {θ : E} (hθn : θ ∈ D.adjoinBoundary) (hθ : θ ∈ IntermediateField.adjoin D.K {ζ}) : θ ∈ D.K := by
  classical
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective

  have hζint : IsIntegral D.K ζ := by
    refine ⟨X ^ m - 1, monic_X_pow_sub_C 1 hm.ne', ?_⟩
    simp [hζ]
  have hθ' : θ ∈ Algebra.adjoin D.K {ζ} := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hζint.isAlgebraic]
    exact hθ
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hθ'
  obtain ⟨p, hp⟩ := hθ'
  have hθsum : θ = ∑ j ∈ Finset.range (p.natDegree + 1), (p.coeff j : E) * ζ ^ j := by
    rw [← hp]
    show aeval ζ p = _
    rw [aeval_eq_sum_range]
    rfl

  set Orb : Finset E := (nthRoots m (1 : E)).toFinset.filter (fun ω => ∃ σ : E ≃ₐ[adjoinKummerRoots D] E, σ ζ = ω) with hOrb
  have hmemOrb : ∀ ω, ω ∈ Orb ↔ ∃ σ : E ≃ₐ[adjoinKummerRoots D] E, σ ζ = ω := by
    intro ω
    rw [hOrb, Finset.mem_filter]
    constructor
    · exact fun h => h.2
    · rintro ⟨σ, rfl⟩; exact ⟨algEquiv_apply_mem_nthRoots hm hζ σ, σ, rfl⟩
  have hζOrb : ζ ∈ Orb := (hmemOrb ζ).2 ⟨1, rfl⟩
  have hcard : (Orb.card : E) ≠ 0 := Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨ζ, hζOrb⟩)

  have hθω : ∀ ω ∈ Orb, θ = ∑ j ∈ Finset.range (p.natDegree + 1), (p.coeff j : E) * ω ^ j := by
    intro ω hω
    obtain ⟨σ, rfl⟩ := (hmemOrb ω).1 hω
    have hσθ : σ θ = θ := σ.commutes ⟨θ, hθn⟩
    conv_lhs => rw [← hσθ, hθsum]
    rw [_root_.map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [_root_.map_mul, _root_.map_pow]
    congr 1
    exact σ.commutes ⟨(p.coeff j : E), IntermediateField.algebraMap_mem _ (p.coeff j)⟩

  set β : ℕ → E := fun j => ∑ ω ∈ Orb, ω ^ j with hβ
  have hβK : ∀ j, β j ∈ D.K := by
    intro j
    apply mem_K_of_mem_Kn_isIntegral hV
    ·
      apply mem_of_forall_algEquiv_fixed hV (adjoinKummerRoots D)
      intro σ
      have himg : Orb.image σ = Orb := by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.1 hx
          obtain ⟨σ', rfl⟩ := (hmemOrb ω).1 hω
          exact (hmemOrb _).2 ⟨σ'.trans σ, rfl⟩
        · rw [Finset.card_image_of_injective _ σ.injective]
      show σ (∑ ω ∈ Orb, ω ^ j) = ∑ ω ∈ Orb, ω ^ j
      rw [_root_.map_sum]
      conv_rhs => rw [← himg]
      rw [Finset.sum_image (fun x _ y _ h => σ.injective h)]
      simp only [_root_.map_pow]
    · refine IsIntegral.sum _ fun ω hω => IsIntegral.pow ?_ _
      have hω1 : ω ^ m = 1 := (mem_nthRoots hm).1 (Multiset.mem_toFinset.1 (Finset.mem_filter.1 hω).1)
      exact ⟨X ^ m - 1, monic_X_pow_sub_C 1 hm.ne', by simp [hω1]⟩
  have hsum : (Orb.card : E) * θ = ∑ j ∈ Finset.range (p.natDegree + 1), (p.coeff j : E) * β j := by
    calc (Orb.card : E) * θ = ∑ ω ∈ Orb, θ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ ω ∈ Orb, ∑ j ∈ Finset.range (p.natDegree + 1), (p.coeff j : E) * ω ^ j :=
          Finset.sum_congr rfl hθω
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hβ, Finset.mul_sum]
  have : θ = (Orb.card : E)⁻¹ * ∑ j ∈ Finset.range (p.natDegree + 1), (p.coeff j : E) * β j := by
    rw [← hsum, ← mul_assoc, inv_mul_cancel₀ hcard, one_mul]
  rw [this]
  refine D.K.mul_mem (D.K.inv_mem (D.K.natCast_mem _)) (D.K.sum_mem fun j _ => D.K.mul_mem (p.coeff j).2 (hβK j))

end Foliation.AllRanks.Local.TerminalCase
