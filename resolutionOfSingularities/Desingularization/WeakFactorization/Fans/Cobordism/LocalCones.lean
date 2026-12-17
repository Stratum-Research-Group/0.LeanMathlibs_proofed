import Desingularization.WeakFactorization.Fans.Cobordism.LocalHeightFunctional
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans.Cobordism
open Desingularization.WeakFactorization Desingularization.WeakFactorization.Fans

variable {m : ℕ}

theorem localHeightFunctional_lowerVertex (Δ₀ : RegularFan m) (D : ℚ) (b : Module.Basis (Fin m) ℤ (Fin m → ℤ))
    (B : Module.Basis (Fin m) ℚ (Fin m → ℚ)) (hB : ∀ i, B i = toRatVec (b i))
    (hB' : ∀ z i, B.repr (toRatVec z) i = (b.repr z i : ℚ)) (σ₀ : Finset (Fin m → ℤ)) (p : Fin m → ℤ)
    (G : (Fin m → ℚ) →ₗ[ℚ] ℚ) (j : Fin m) :
    localHeightFunctional Δ₀ D b B σ₀ p G (toRatVec (lowerVertex (b j))) = (if j ∈ indicesBelow b σ₀ p then lexHeight Δ₀ D (lowerVertex (b j)) else 0) +
      lexHeight Δ₀ D (lowerVertex p) / G (toRatVec p) * (if b j ∈ lexAbove σ₀ p then G (toRatVec (b j)) else 0) := by
  rw [localHeightFunctional_apply, projRat_toRatVec, projInt_lowerVertex, heightCoord_toRatVec,
    lowerVertex_last, projectionAbove_basis b B hB hB' σ₀ p j]
  simp_rw [basis_repr_toRatVec_basis b B hB' j, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
  split_ifs <;> simp

theorem localHeightFunctional_upperVertex (Δ₀ Δ' : RegularFan m) (ψ : (Fin m → ℚ) → ℚ) (D : ℚ) (b : Module.Basis (Fin m) ℤ (Fin m → ℤ))
    (B : Module.Basis (Fin m) ℚ (Fin m → ℚ)) (σ₀ : Finset (Fin m → ℤ)) (p : Fin m → ℤ)
    (G : (Fin m → ℚ) →ₗ[ℚ] ℚ) (w : Fin m → ℤ) :
    localHeightFunctional Δ₀ D b B σ₀ p G (toRatVec (upperVertex Δ₀ Δ' ψ w)) =
      ∑ i ∈ indicesBelow b σ₀ p, lexHeight Δ₀ D (lowerVertex (b i)) * B.repr (toRatVec w) i +
        lexHeight Δ₀ D (lowerVertex p) / G (toRatVec p) * (G (projectionAbove b B σ₀ p (toRatVec w)) - upperVertexHeight Δ₀ Δ' ψ w) := by
  rw [localHeightFunctional_apply, projRat_toRatVec, projInt_upperVertex, heightCoord_toRatVec,
    upperVertex_last]

theorem lowerVertex_mem_local_cone_iff {Δ₀ Δ' : RegularFan m} {ψ : (Fin m → ℚ) → ℚ} (h : CobordismHypotheses Δ₀ Δ' ψ) {σ₀ Q : Finset (Fin m → ℤ)}
    (hQ : Q ∈ Δ'.cones) (p v : Fin m → ℤ) :
    lowerVertex v ∈ (σ₀.filter (fun v => toLex v ≤ toLex p)).image lowerVertex ∪ Q.image (upperVertex Δ₀ Δ' ψ) ↔
      v ∈ σ₀ ∧ toLex v ≤ toLex p := by
  constructor
  · intro hv
    rcases Finset.mem_union.1 hv with h1 | h1
    · obtain ⟨u, hu, huv⟩ := Finset.mem_image.1 h1
      have hu' := Finset.mem_filter.1 hu
      rw [← lowerVertex_injective huv]
      exact hu'
    · obtain ⟨w, hw, hwv⟩ := Finset.mem_image.1 h1
      exact absurd hwv.symm (lowerVertex_ne_upperVertex h (mem_rays_iff.2 ⟨Q, hQ, hw⟩) v)
  · rintro ⟨hv, hvp⟩
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hv, hvp⟩))

theorem upperVertex_mem_local_cone_iff {Δ₀ Δ' : RegularFan m} {ψ : (Fin m → ℚ) → ℚ} (h : CobordismHypotheses Δ₀ Δ' ψ) {σ₀ Q : Finset (Fin m → ℤ)}
    (p : Fin m → ℤ) {w : Fin m → ℤ} (hw : w ∈ rays Δ') :
    upperVertex Δ₀ Δ' ψ w ∈ (σ₀.filter (fun v => toLex v ≤ toLex p)).image lowerVertex ∪ Q.image (upperVertex Δ₀ Δ' ψ) ↔ w ∈ Q := by
  constructor
  · intro hw'
    rcases Finset.mem_union.1 hw' with h1 | h1
    · obtain ⟨u, _, hu⟩ := Finset.mem_image.1 h1
      exact absurd hu (lowerVertex_ne_upperVertex h hw u)
    · obtain ⟨w', hw'Q, hw'w⟩ := Finset.mem_image.1 h1
      rw [upperVertex_injective Δ₀ Δ' ψ hw'w] at hw'Q
      exact hw'Q
  · intro hwQ
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hwQ)

theorem lexHeight_le_localHeightFunctional {Δ₀ Δ' : RegularFan m} {ψ : (Fin m → ℚ) → ℚ} (h : CobordismHypotheses Δ₀ Δ' ψ) {σ₀ : Finset (Fin m → ℤ)}
    (h0 : σ₀ ∈ Δ₀.cones)
    (b : Module.Basis (Fin m) ℤ (Fin m → ℤ)) (B : Module.Basis (Fin m) ℚ (Fin m → ℚ))
    (hb : (σ₀ : Set (Fin m → ℤ)) ⊆ Set.range b) (hB : ∀ i, B i = toRatVec (b i))
    (hB' : ∀ z i, B.repr (toRatVec z) i = (b.repr z i : ℚ))
    {p : Fin m → ℤ} (hp : p ∈ σ₀) {Q : Finset (Fin m → ℤ)} (hQ : Q ∈ Δ'.cones) (hQs : rationalCone Q ⊆ rationalCone (lexAbove σ₀ p))
    (G : (Fin m → ℚ) →ₗ[ℚ] ℚ)
    (hG : ∀ x ∈ rationalCone (lexAbove σ₀ p), upperHeight Δ₀ Δ' ψ x ≤ G x ∧ (upperHeight Δ₀ Δ' ψ x = G x ↔ x ∈ rationalCone Q))
    {D : ℚ} (hD : 1 ≤ D)
    (hA : ∀ v ∈ σ₀, toLex p < toLex v → G (toRatVec p) / G (toRatVec v) < D)
    (hK : ∀ w ∈ rays Δ', toRatVec w ∈ rationalCone σ₀ → (upperHeight Δ₀ Δ' ψ (toRatVec w) - G (projectionAbove b B σ₀ p (toRatVec w))) / G (toRatVec p) < D) :
    ∀ q ∈ verticesOver Δ₀ Δ' ψ σ₀, lexHeight Δ₀ D q ≤ localHeightFunctional Δ₀ D b B σ₀ p G (toRatVec q) ∧
      (lexHeight Δ₀ D q = localHeightFunctional Δ₀ D b B σ₀ p G (toRatVec q) ↔
        q ∈ (σ₀.filter (fun v => toLex v ≤ toLex p)).image lowerVertex ∪ Q.image (upperVertex Δ₀ Δ' ψ)) := by
  have hpA : p ∈ lexAbove σ₀ p := by
    simp only [lexAbove, Finset.mem_filter]
    exact ⟨hp, le_rfl⟩
  have hGpos : ∀ v ∈ lexAbove σ₀ p, 0 < G (toRatVec v) := by
    intro v hv
    have hvσ : v ∈ σ₀ := by
      simp only [lexAbove, Finset.mem_filter] at hv
      exact hv.1
    have h1 := upperHeight_pos_of_mem_cone' upperHeightIntegralOnRays upperHeightConcave
      refinementCoversCones h h0 hvσ
    have h2 := (hG (toRatVec v) (toRatVec_mem_cone hv)).1
    linarith
  have hGp := hGpos p hpA
  have hLp := lexHeight_lowerVertex_pos Δ₀ hD p
  have hc : 0 < lexHeight Δ₀ D (lowerVertex p) / G (toRatVec p) := div_pos hLp hGp
  have hpr : p ∈ rays Δ₀ := mem_rays_iff.2 ⟨σ₀, h0, hp⟩
  intro q hq
  simp only [verticesOver, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at hq
  rcases hq with ⟨v, hv, rfl⟩ | ⟨w, ⟨hw, hx⟩, rfl⟩
  · 
    have hvr : v ∈ rays Δ₀ := mem_rays_iff.2 ⟨σ₀, h0, hv⟩
    obtain ⟨j, rfl⟩ := hb (Finset.mem_coe.2 hv)
    rw [localHeightFunctional_lowerVertex Δ₀ D b B hB hB' σ₀ p G j,
      lowerVertex_mem_local_cone_iff h hQ p (b j)]
    rcases lt_trichotomy (toLex (b j)) (toLex p) with hlt | heq | hgt
    · have hj : j ∈ indicesBelow b σ₀ p := by
        simp only [indicesBelow, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hv, hlt⟩
      have hnA : b j ∉ lexAbove σ₀ p := by
        intro hm
        simp only [lexAbove, Finset.mem_filter] at hm
        exact absurd hm.2 (not_le.2 hlt)
      rw [if_pos hj, if_neg hnA]
      simp [hv, hlt.le]
    · have hbp : b j = p := toLex.injective heq
      have hj : j ∉ indicesBelow b σ₀ p := by
        simp only [indicesBelow, Finset.mem_filter, Finset.mem_univ, true_and, heq]
        exact fun h' => lt_irrefl _ h'.2
      have hA' : b j ∈ lexAbove σ₀ p := by
        simp only [lexAbove, Finset.mem_filter]
        exact ⟨hv, heq.ge⟩
      rw [if_neg hj, if_pos hA', hbp, zero_add, div_mul_cancel₀ _ hGp.ne']
      exact ⟨le_rfl, iff_of_true rfl ⟨hp, le_rfl⟩⟩
    · have hj : j ∉ indicesBelow b σ₀ p := by
        simp only [indicesBelow, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
        exact fun _ h' => absurd hgt (not_lt.2 h'.le)
      have hA' : b j ∈ lexAbove σ₀ p := by
        simp only [lexAbove, Finset.mem_filter]
        exact ⟨hv, hgt.le⟩
      have hGv := hGpos (b j) hA'
      have hk := mul_lexHeight_lowerVertex_le Δ₀ hD hvr hgt
      have hLv := lexHeight_lowerVertex_pos Δ₀ hD (b j)
      have hAD := hA (b j) hv hgt
      rw [div_lt_iff₀ hGv] at hAD
      have hlt' : lexHeight Δ₀ D (lowerVertex (b j)) <
          lexHeight Δ₀ D (lowerVertex p) / G (toRatVec p) * G (toRatVec (b j)) := by
        rw [div_mul_eq_mul_div, lt_div_iff₀ hGp]
        calc lexHeight Δ₀ D (lowerVertex (b j)) * G (toRatVec p)
            < lexHeight Δ₀ D (lowerVertex (b j)) * (D * G (toRatVec (b j))) :=
              mul_lt_mul_of_pos_left hAD hLv
          _ = (D * lexHeight Δ₀ D (lowerVertex (b j))) * G (toRatVec (b j)) := by ring
          _ ≤ lexHeight Δ₀ D (lowerVertex p) * G (toRatVec (b j)) :=
              mul_le_mul_of_nonneg_right hk hGv.le
      rw [if_neg hj, if_pos hA', zero_add]
      refine ⟨hlt'.le, ⟨fun e => absurd e hlt'.ne, ?_⟩⟩
      rintro ⟨_, hle⟩
      exact absurd hle (not_le.2 hgt)
  · 
    have hint := upperHeightIntegralOnRays Δ₀ Δ' ψ h w hw
    rw [lexHeight_upperVertex h hw D, localHeightFunctional_upperVertex,
      upperVertex_mem_local_cone_iff h p hw, ← hint.1]
    have hxc := (mem_cone_iff_basis_repr b B hB hB' hb (toRatVec w)).1 hx
    obtain ⟨W, hW, hwW⟩ := mem_rays_iff.1 hw
    by_cases hz : ∀ i ∈ indicesBelow b σ₀ p, B.repr (toRatVec w) i = 0
    · have hS : ∑ i ∈ indicesBelow b σ₀ p, lexHeight Δ₀ D (lowerVertex (b i)) * B.repr (toRatVec w) i = 0 :=
        Finset.sum_eq_zero (fun i hi => by rw [hz i hi, mul_zero])
      obtain ⟨hpr1, hxA⟩ := projectionAbove_eq_self_of_repr_eq_zero b B hB hB' hb hx hz
      obtain ⟨hle, hiff⟩ := hG (toRatVec w) hxA
      rw [hS, hpr1, zero_add]
      refine ⟨mul_nonneg hc.le (sub_nonneg.2 hle), ?_⟩
      constructor
      · intro e
        have e' : G (toRatVec w) - upperHeight Δ₀ Δ' ψ (toRatVec w) = 0 := by
          rcases mul_eq_zero.1 e.symm with h' | h'
          · exact absurd h' hc.ne'
          · exact h'
        exact mem_of_mem_of_toRatVec_mem_cone hW hQ hwW (hiff.1 (sub_eq_zero.1 e').symm)
      · intro hwQ
        rw [(hiff.2 (toRatVec_mem_cone hwQ)), sub_self, mul_zero]
    · push_neg at hz
      obtain ⟨i, hi, hne⟩ := hz
      have hi' := hi
      simp only [indicesBelow, Finset.mem_filter, Finset.mem_univ, true_and] at hi'
      have h0i := hxc.1 i
      rw [hB'] at h0i hne
      have hpos : (0 : ℤ) < b.repr w i := by
        rcases lt_trichotomy (b.repr w i) 0 with h' | h' | h'
        · exact absurd (by exact_mod_cast h' : ((b.repr w i : ℤ) : ℚ) < 0) (not_lt.2 h0i)
        · exact absurd (by rw [h']; simp) hne
        · exact h'
      have hri : (1 : ℚ) ≤ B.repr (toRatVec w) i := by
        rw [hB']
        exact_mod_cast hpos
      have hLbi := mul_lexHeight_lowerVertex_le Δ₀ hD hpr hi'.2
      have hLbipos := lexHeight_lowerVertex_pos Δ₀ hD (b i)
      have hS : lexHeight Δ₀ D (lowerVertex (b i)) ≤
          ∑ k ∈ indicesBelow b σ₀ p, lexHeight Δ₀ D (lowerVertex (b k)) * B.repr (toRatVec w) k := by
        calc lexHeight Δ₀ D (lowerVertex (b i)) = lexHeight Δ₀ D (lowerVertex (b i)) * 1 := (mul_one _).symm
          _ ≤ lexHeight Δ₀ D (lowerVertex (b i)) * B.repr (toRatVec w) i :=
              mul_le_mul_of_nonneg_left hri hLbipos.le
          _ ≤ _ := Finset.single_le_sum
              (f := fun k => lexHeight Δ₀ D (lowerVertex (b k)) * B.repr (toRatVec w) k)
              (fun k _ => mul_nonneg (lexHeight_lowerVertex_pos Δ₀ hD _).le (hxc.1 k)) hi
      have hK' := hK w hw hx
      rw [div_lt_iff₀ hGp] at hK'
      have hT : -(D * lexHeight Δ₀ D (lowerVertex p)) <
          lexHeight Δ₀ D (lowerVertex p) / G (toRatVec p) *
            (G (projectionAbove b B σ₀ p (toRatVec w)) - upperHeight Δ₀ Δ' ψ (toRatVec w)) := by
        have e : lexHeight Δ₀ D (lowerVertex p) / G (toRatVec p) * (-(D * G (toRatVec p))) =
            -(D * lexHeight Δ₀ D (lowerVertex p)) := by
          rw [div_mul_eq_mul_div, div_eq_iff hGp.ne']
          ring
        rw [← e]
        exact mul_lt_mul_of_pos_left (by linarith) hc
      have htot : 0 < ∑ k ∈ indicesBelow b σ₀ p, lexHeight Δ₀ D (lowerVertex (b k)) * B.repr (toRatVec w) k +
          lexHeight Δ₀ D (lowerVertex p) / G (toRatVec p) *
            (G (projectionAbove b B σ₀ p (toRatVec w)) - upperHeight Δ₀ Δ' ψ (toRatVec w)) := by
        linarith
      refine ⟨htot.le, ⟨fun e => absurd e htot.ne, ?_⟩⟩
      intro hwQ
      have hxA : toRatVec w ∈ rationalCone (lexAbove σ₀ p) := hQs (toRatVec_mem_cone hwQ)
      have hAsub : ((lexAbove σ₀ p : Finset (Fin m → ℤ)) : Set (Fin m → ℤ)) ⊆ Set.range b := by
        intro v hv
        simp only [Finset.mem_coe, lexAbove, Finset.mem_filter] at hv
        exact hb (Finset.mem_coe.2 hv.1)
      have hzero := ((mem_cone_iff_basis_repr b B hB hB' hAsub _).1 hxA).2 i (by
        intro hm
        simp only [lexAbove, Finset.mem_filter] at hm
        exact absurd hm.2 (not_le.2 hi'.2))
      rw [hB'] at hzero
      exact absurd hzero hne

end Desingularization.WeakFactorization.Fans.Cobordism
