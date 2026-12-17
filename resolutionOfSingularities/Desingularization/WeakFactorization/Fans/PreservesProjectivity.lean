import Desingularization.WeakFactorization.Fans.StarProjectivity.TentFunction
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
open Classical

namespace Desingularization.WeakFactorization.Fans.StarProjectivity
open Desingularization.WeakFactorization Desingularization.WeakFactorization.Fans

variable {m : ℕ}

private theorem ppw_mem_support {d : ℕ} (T : SimplicialFan d) {β : Finset (Fin d → ℤ)}
    (hβ : β ∈ T.cones) {x : Fin d → ℚ} (hx : x ∈ rationalCone β) : x ∈ T.support := by
  unfold SimplicialFan.support
  exact Set.mem_iUnion₂.2 ⟨β, hβ, hx⟩

private theorem ppw_supporting_family {Δ₀ : RegularFan m} {S : SimplicialFan (m + 1)}
    {F : (Fin (m + 1) → ℚ) → ℚ} (hF : IsProjectiveToricCobordism S Δ₀ F) :
    ∃ L : Finset (Fin m → ℤ) → Finset (Fin (m + 1) → ℤ) → ((Fin (m + 1) → ℚ) →ₗ[ℚ] ℚ),
      ∀ σ₀ ∈ Δ₀.cones, ∀ σ ∈ S.cones, LiesOver σ₀ σ → σ.card = σ₀.card + 1 →
        ∀ x ∈ S.support, projRat x ∈ rationalCone σ₀ →
          F x ≤ L σ₀ σ x ∧ (F x = L σ₀ σ x ↔ x ∈ rationalCone σ) := by
  have key : ∀ (σ₀ : Finset (Fin m → ℤ)) (σ : Finset (Fin (m + 1) → ℤ)),
      ∃ ℓ : (Fin (m + 1) → ℚ) →ₗ[ℚ] ℚ,
        σ₀ ∈ Δ₀.cones → σ ∈ S.cones → LiesOver σ₀ σ → σ.card = σ₀.card + 1 →
          ∀ x ∈ S.support, projRat x ∈ rationalCone σ₀ →
            F x ≤ ℓ x ∧ (F x = ℓ x ↔ x ∈ rationalCone σ) := by
    intro σ₀ σ
    by_cases hc : σ₀ ∈ Δ₀.cones ∧ σ ∈ S.cones ∧ LiesOver σ₀ σ ∧ σ.card = σ₀.card + 1
    · obtain ⟨ℓ, hℓ⟩ := hF.supporting_linear σ₀ hc.1 σ hc.2.1 hc.2.2.1 hc.2.2.2
      exact ⟨ℓ, fun _ _ _ _ => hℓ⟩
    · exact ⟨0, fun h1 h2 h3 h4 => absurd ⟨h1, h2, h3, h4⟩ hc⟩
  choose L hL using key
  exact ⟨L, fun σ₀ h1 σ h2 h3 h4 => hL σ₀ σ h1 h2 h3 h4⟩

private theorem ppw_linear_on_star {Δ₀ : RegularFan m} {S S' : SimplicialFan (m + 1)}
    {τ : Finset (Fin (m + 1) → ℤ)} {v : Fin (m + 1) → ℤ} {F : (Fin (m + 1) → ℚ) → ℚ}
    (h : IsStarSubdivision S' S τ v) (hF : IsProjectiveToricCobordism S Δ₀ F) :
    ∀ β ∈ S'.cones, ∃ ℓ : (Fin (m + 1) → ℚ) →ₗ[ℚ] ℚ, ∀ x ∈ rationalCone β, F x = ℓ x := by
  intro β hβ
  obtain ⟨σ, hσ, hsub, -⟩ := IsStarSubdivision.exists_cone_superset h hβ
  obtain ⟨ℓ, hℓ⟩ := hF.linear_on_cones σ hσ
  exact ⟨ℓ, fun x hx => hℓ x (hsub hx)⟩

theorem isProjectiveToricCobordism_of_isStarSubdivision {Δ₀ : RegularFan m} {S S' : SimplicialFan (m + 1)} {τ : Finset (Fin (m + 1) → ℤ)} {v : Fin (m + 1) → ℤ}
    {F : (Fin (m + 1) → ℚ) → ℚ} (h : IsStarSubdivision S' S τ v) (hF : IsProjectiveToricCobordism S Δ₀ F) :
    ∃ F' : (Fin (m + 1) → ℚ) → ℚ, IsProjectiveToricCobordism S' Δ₀ F' := by
  have hτS : τ ∈ S.cones := h.1
  have hrel : InRelativeInterior τ v := h.2.2.2.1
  have hsupp : S'.support = S.support := starSubdivision_support _ S S' τ v h
  have hlieS' := isStarSubdivision_cones_lie_over h hF
  have hlin := ppw_linear_on_star h hF
  obtain ⟨L, hL⟩ := ppw_supporting_family hF
  obtain ⟨ε₁, hε₁, hA⟩ := exists_pos_add_mul_neg (Δ₀.cones ×ˢ S.cones)
    (fun p => F (toRatVec v) - L p.1 p.2 (toRatVec v)) (fun _ => (1 : ℚ))
  obtain ⟨ε₂, hε₂, hB⟩ := exists_pos_add_mul_neg (Δ₀.cones ×ˢ (S.cones ×ˢ (τ ×ˢ S'.cones.biUnion id)))
    (fun p => F (toRatVec p.2.2.2) - L p.1 p.2.1 (toRatVec p.2.2.2))
    (fun p => -(tentFunctionOnCone S' v (insert v (p.2.1.erase p.2.2.1))) (toRatVec p.2.2.2))
  obtain ⟨ε, hε, hε1, hε2⟩ : ∃ ε : ℚ, 0 < ε ∧ ε ≤ ε₁ ∧ ε ≤ ε₂ :=
    ⟨min ε₁ ε₂, lt_min hε₁ hε₂, min_le_left _ _, min_le_right _ _⟩
  have hPW : ∀ ℓ₀ : (Fin (m + 1) → ℚ) →ₗ[ℚ] ℚ, ∀ β ∈ S'.cones,
      ∃ Λ : (Fin (m + 1) → ℚ) →ₗ[ℚ] ℚ, ∀ x ∈ rationalCone β,
        (F x + ε * tentFunction S' v x) - ℓ₀ x = Λ x := by
    intro ℓ₀ β hβ
    obtain ⟨ℓ, hℓ⟩ := hlin β hβ
    refine ⟨ℓ + ε • tentFunctionOnCone S' v β - ℓ₀, fun x hx => ?_⟩
    rw [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hℓ x hx,
      tentFunction_eq_on_cone S' v hβ hx]
  have hfacts : ∀ σ₀ ∈ Δ₀.cones, ∀ β ∈ S'.cones, LiesOver σ₀ β → ∀ w ∈ β,
      toRatVec w ∈ S.support ∧ projRat (toRatVec w) ∈ rationalCone σ₀ ∧
        w ∈ S'.cones.biUnion id := by
    intro σ₀ _ β hβ hβlie w hw
    refine ⟨?_, projection_mem_cone_of_liesOver hβlie hw, Finset.mem_biUnion.2 ⟨β, hβ, hw⟩⟩
    rw [← hsupp]
    exact ppw_mem_support S' hβ (cast_mem_cone hw)
  refine ⟨fun x => F x + ε * tentFunction S' v x, ⟨hlieS', ?_, ?_, isStarSubdivision_cones_thick h hF, ?_⟩⟩
  · intro β hβ
    obtain ⟨Λ, hΛ⟩ := hPW 0 β hβ
    refine ⟨Λ, fun x hx => ?_⟩
    have := hΛ x hx
    rw [LinearMap.zero_apply, sub_zero] at this
    exact this
  · intro σ₀ hσ₀ σ hσ hlie hcard
    rcases star_cone_cases h hσ with ⟨hσS, hτσ⟩ | ⟨ρ, hρS, hτρ, hρτ, rfl⟩
    · have hvσ : v ∉ σ := S.not_mem_of_inRelativeInterior hτS hσS hrel hτσ
      have hzero : ∀ w ∈ σ,
          (F (toRatVec w) + ε * tentFunction S' v (toRatVec w)) - L σ₀ σ (toRatVec w) = 0 := by
        intro w hw
        obtain ⟨hwS, hwp, -⟩ := hfacts σ₀ hσ₀ σ hσ hlie w hw
        have hwv : w ≠ v := fun e => hvσ (by rw [← e]; exact hw)
        rw [tentFunction_generator S' v hσ hw, if_neg hwv,
          (hL σ₀ hσ₀ σ hσS hlie hcard _ hwS hwp).2.mpr (cast_mem_cone hw)]
        ring
      have hgen : ∀ β ∈ S'.cones, LiesOver σ₀ β → ∀ w ∈ β,
          (F (toRatVec w) + ε * tentFunction S' v (toRatVec w)) - L σ₀ σ (toRatVec w) ≤ 0 ∧
            ((F (toRatVec w) + ε * tentFunction S' v (toRatVec w)) - L σ₀ σ (toRatVec w) = 0 →
              w ∈ σ) := by
        intro β hβ hβlie w hw
        obtain ⟨hwS, hwp, -⟩ := hfacts σ₀ hσ₀ β hβ hβlie w hw
        have hLw := hL σ₀ hσ₀ σ hσS hlie hcard _ hwS hwp
        rw [tentFunction_generator S' v hβ hw]
        by_cases hwv : w = v
        · rw [if_pos hwv, hwv]
          rw [hwv] at hLw
          have ha : F (toRatVec v) - L σ₀ σ (toRatVec v) < 0 :=
            lt_of_le_of_ne (sub_nonpos.2 hLw.1)
              (fun e => centre_not_mem_cone h hσS hτσ (hLw.2.mp (sub_eq_zero.1 e)))
          have hb := hA (σ₀, σ) (Finset.mem_product.2 ⟨hσ₀, hσS⟩) ha
          have hc : F (toRatVec v) - L σ₀ σ (toRatVec v) + ε * 1 < 0 :=
            add_mul_neg_of_le ha hb hε hε1
          have hlt : F (toRatVec v) + ε * 1 - L σ₀ σ (toRatVec v) < 0 := by linarith
          exact ⟨hlt.le, fun e => absurd e hlt.ne⟩
        · rw [if_neg hwv, mul_zero, add_zero]
          refine ⟨sub_nonpos.2 hLw.1, fun e => ?_⟩
          exact generator_mem_of_cast_mem_cone S' hβ hσ hw (hLw.2.mp (sub_eq_zero.1 e))
      have res := concave_of_generators Δ₀ S' hlieS' hσ₀ hσ
        (fun x => (F x + ε * tentFunction S' v x) - L σ₀ σ x) (hPW (L σ₀ σ)) hgen hzero
      refine ⟨L σ₀ σ, fun x hx hxp => ?_⟩
      have h1 : (F x + ε * tentFunction S' v x) - L σ₀ σ x ≤ 0 := (res x hx hxp).1
      have h2 : (F x + ε * tentFunction S' v x) - L σ₀ σ x = 0 ↔ x ∈ rationalCone σ :=
        (res x hx hxp).2
      show F x + ε * tentFunction S' v x ≤ L σ₀ σ x ∧
        (F x + ε * tentFunction S' v x = L σ₀ σ x ↔ x ∈ rationalCone σ)
      exact ⟨sub_nonpos.1 h1, ⟨fun e => h2.mp (sub_eq_zero.2 e), fun hm => sub_eq_zero.1 (h2.mpr hm)⟩⟩
    · obtain ⟨κ, hκS, hτκ, hκlie, hκcard, u, hu, hσeq⟩ :=
        exists_cone_liesOver_of_new_star_cone Δ₀ h hF hσ₀ hτρ hρτ hlie hcard
      rw [hσeq] at hσ hlie ⊢
      have hvκ : toRatVec v ∈ rationalCone κ := centre_mem_cone h hτκ
      have hvσ' : v ∈ insert v (κ.erase u) := Finset.mem_insert_self _ _
      have hvE : v ∉ κ.erase u := centre_not_mem_erase h hκS hτκ hu
      obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : (Fin (m + 1) → ℚ) →ₗ[ℚ] ℚ, ∀ x, ℓ x =
          L σ₀ κ x + ε * (tentFunctionOnCone S' v (insert v (κ.erase u))) x :=
        ⟨L σ₀ κ + ε • tentFunctionOnCone S' v (insert v (κ.erase u)), fun x => by
          rw [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]⟩
      have hzero : ∀ w ∈ insert v (κ.erase u),
          (F (toRatVec w) + ε * tentFunction S' v (toRatVec w)) - ℓ (toRatVec w) = 0 := by
        intro w hw
        obtain ⟨hwS, hwp, -⟩ := hfacts σ₀ hσ₀ _ hσ hlie w hw
        have hLw := hL σ₀ hσ₀ κ hκS hκlie hκcard _ hwS hwp
        rw [hℓ, tentFunction_generator S' v hσ hw, tentFunctionOnCone_generator S' v hσ w hw]
        rcases Finset.mem_insert.1 hw with hwv | hwE
        · have hwκ : toRatVec w ∈ rationalCone κ := by rw [hwv]; exact hvκ
          rw [if_pos hwv, hLw.2.mpr hwκ]
          ring
        · have hwv : w ≠ v := fun e => hvE (by rw [← e]; exact hwE)
          rw [if_neg hwv, hLw.2.mpr (cast_mem_cone (Finset.mem_of_mem_erase hwE))]
          ring
      have hgen : ∀ β ∈ S'.cones, LiesOver σ₀ β → ∀ w ∈ β,
          (F (toRatVec w) + ε * tentFunction S' v (toRatVec w)) - ℓ (toRatVec w) ≤ 0 ∧
            ((F (toRatVec w) + ε * tentFunction S' v (toRatVec w)) - ℓ (toRatVec w) = 0 →
              w ∈ insert v (κ.erase u)) := by
        intro β hβ hβlie w hw
        by_cases hwσ : w ∈ insert v (κ.erase u)
        · exact ⟨(hzero w hwσ).le, fun _ => hwσ⟩
        obtain ⟨hwS, hwp, hwG⟩ := hfacts σ₀ hσ₀ β hβ hβlie w hw
        have hLw := hL σ₀ hσ₀ κ hκS hκlie hκcard _ hwS hwp
        have hwv : w ≠ v := fun e => hwσ (by rw [e]; exact hvσ')
        rw [hℓ, tentFunction_generator S' v hβ hw, if_neg hwv, mul_zero, add_zero]
        have hneg : F (toRatVec w) - L σ₀ κ (toRatVec w) -
            ε * (tentFunctionOnCone S' v (insert v (κ.erase u))) (toRatVec w) < 0 := by
          by_cases hwκ : toRatVec w ∈ rationalCone κ
          · obtain ⟨σS, hσS, -, hsub⟩ := IsStarSubdivision.exists_cone_superset h hβ
            have hwσS : w ∈ σS := by
              rcases Finset.mem_insert.1 (hsub hw) with e | e
              · exact absurd e hwv
              · exact e
            have hwκ' : w ∈ κ := generator_mem_of_cast_mem_cone S hσS hκS hwσS hwκ
            have hwu : w = u := by
              by_contra hne
              exact hwσ (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hne, hwκ'⟩))
            rw [hLw.2.mpr hwκ, hwu]
            have hpos := tentFunctionOnCone_pos h hκS hτκ hu
            have := mul_pos hε hpos
            linarith
          · have ha : F (toRatVec w) - L σ₀ κ (toRatVec w) < 0 :=
              lt_of_le_of_ne (sub_nonpos.2 hLw.1)
                (fun e => hwκ (hLw.2.mp (sub_eq_zero.1 e)))
            have hb := hB (σ₀, κ, u, w)
              (Finset.mem_product.2 ⟨hσ₀, Finset.mem_product.2 ⟨hκS, Finset.mem_product.2 ⟨hu, hwG⟩⟩⟩) ha
            have hc : F (toRatVec w) - L σ₀ κ (toRatVec w) +
                ε * (-(tentFunctionOnCone S' v (insert v (κ.erase u))) (toRatVec w)) < 0 :=
              add_mul_neg_of_le ha hb hε hε2
            linarith
        have hlt : F (toRatVec w) - (L σ₀ κ (toRatVec w) +
            ε * (tentFunctionOnCone S' v (insert v (κ.erase u))) (toRatVec w)) < 0 := by linarith
        exact ⟨hlt.le, fun e => absurd e hlt.ne⟩
      have res := concave_of_generators Δ₀ S' hlieS' hσ₀ hσ
        (fun x => (F x + ε * tentFunction S' v x) - ℓ x) (hPW ℓ) hgen hzero
      refine ⟨ℓ, fun x hx hxp => ?_⟩
      have h1 : (F x + ε * tentFunction S' v x) - ℓ x ≤ 0 := (res x hx hxp).1
      have h2 : (F x + ε * tentFunction S' v x) - ℓ x = 0 ↔ x ∈ rationalCone (insert v (κ.erase u)) :=
        (res x hx hxp).2
      show F x + ε * tentFunction S' v x ≤ ℓ x ∧
        (F x + ε * tentFunction S' v x = ℓ x ↔ x ∈ rationalCone (insert v (κ.erase u)))
      exact ⟨sub_nonpos.1 h1, ⟨fun e => h2.mp (sub_eq_zero.2 e), fun hm => sub_eq_zero.1 (h2.mpr hm)⟩⟩
  · intro σ₀ hσ₀
    rw [hsupp]
    exact hF.convex_support_over σ₀ hσ₀

end Desingularization.WeakFactorization.Fans.StarProjectivity

namespace Desingularization.WeakFactorization.Fans

theorem starSubdivision_preserves_projectiveCobordism : StarSubdivisionPreservesProjectiveCobordism := by
  intro m Δ₀ S S' τ v F h hF
  exact StarProjectivity.isProjectiveToricCobordism_of_isStarSubdivision h hF

end Desingularization.WeakFactorization.Fans
