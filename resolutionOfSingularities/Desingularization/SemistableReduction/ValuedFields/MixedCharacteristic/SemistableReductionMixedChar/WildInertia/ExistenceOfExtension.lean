import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar.WildInertia.Conjugacy
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.FieldTowers
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

variable {k : Type u} [Field k] [CharZero k] {Ω : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] {w : Valuation Ω ℝ≥0}

theorem exists_extension_of_residue_degree {p : ℕ} (hp : p.Prime) (hp1 : w (p : Ω) < 1) : ExistsUnramifiedExtension (k := k) w := by
  intro K M hK hM hI
  obtain ⟨M', rfl, hfd, hgal⟩ := hM.exists_witness
  unfold IsInert at hI
  push Not at hI
  obtain ⟨x, hxM, hx1, x', hx', hlt⟩ := hI
  obtain ⟨σ₀, hσ₀⟩ := exists_algEquiv_of_isConj M' ⟨x, hxM⟩ hx'
  set v := w.comap (algebraMap M' Ω) with hv
  have hD : ∀ (σ : M' ≃ₐ[K] M') (y : M'), v (σ y) = v y := of_mulEquiv M' hK
  have hvp : v (p : M') < 1 := by
    rw [hv, Valuation.comap_apply, map_natCast]
    exact hp1
  obtain ⟨θ, hθ1, hθ0, hθ⟩ := abs_root_eq_of_residue_degree (x := (⟨x, hxM⟩ : M')) hp hvp hD hx1 (σ₀ := σ₀) (by
    rw [hv, Valuation.comap_apply, map_sub]
    change ¬ w (((σ₀ ⟨x, hxM⟩ : M') : Ω) - x) < 1
    rw [hσ₀]
    exact not_lt.2 hlt)
  refine ⟨θ, θ.2, ?_, ?_, hθ1, ?_⟩
  · intro hθK
    apply hθ0
    have hθeq : θ = algebraMap K M' ⟨θ, hθK⟩ := Subtype.ext rfl
    rw [hθeq, AlgEquiv.commutes]
  · exact (Algebra.IsIntegral.isIntegral (R := K) θ).map (IsScalarTower.toAlgHom K M' Ω)
  · intro a b ha hb hab
    obtain ⟨σ, rfl⟩ := exists_algEquiv_of_isConj M' θ ha
    obtain ⟨τ, rfl⟩ := exists_algEquiv_of_isConj M' θ hb
    have e1 : τ ((τ⁻¹ * σ) θ) = σ θ := by rw [← AlgEquiv.mul_apply, mul_inv_cancel_left]
    have e0 : τ ((τ⁻¹ * σ) θ - θ) = σ θ - τ θ := by rw [map_sub, e1]
    have e : v (σ θ - τ θ) = v ((τ⁻¹ * σ) θ - θ) := by rw [← e0, hD]
    change v (σ θ - τ θ) = 1
    rw [e]
    refine (hθ (τ⁻¹ * σ)).resolve_left fun h => hab ?_
    have hst : σ θ = τ θ := by rw [← e1, h]
    rw [hst]

theorem exists_extension_of_prime_degree [IsAlgClosed k] {p : ℕ} (hp : p.Prime) (hp1 : w (p : Ω) < 1) : ExistsKummerExtension (k := k) w p := by
  intro K M hK hM hI hne
  have hle := hM.le
  obtain ⟨M', rfl, hfd, hgal⟩ := hM.exists_witness
  set v := w.comap (algebraMap M' Ω) with hv
  have hD : ∀ (σ : M' ≃ₐ[K] M') (y : M'), v (σ y) = v y := of_mulEquiv M' hK
  have hvp : v (p : M') < 1 := by
    rw [hv, Valuation.comap_apply, map_natCast]
    exact hp1
  have hI' : ∀ (σ : M' ≃ₐ[K] M') (y : M'), v y ≤ 1 → v (σ y - y) < 1 := fun σ y hy =>
    hI y y.2 hy _ (isConj_of_algEquiv M' σ y)
  have hζ : ∀ n : ℕ, n.Prime → (primitiveRoots n K).Nonempty := by
    intro n hn
    have : NeZero n := ⟨hn.ne_zero⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k n
    exact ⟨algebraMap k K ζ, (mem_primitiveRoots hn.pos).2 (hζ.map_of_injective (algebraMap k K).injective)⟩
  have hnt : Nontrivial (M' ≃ₐ[K] M') := by
    by_contra hc
    rw [not_nontrivial_iff_subsingleton] at hc
    apply hne
    refine le_antisymm hle fun y hy => ?_
    obtain ⟨c, hc'⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := K) (⟨y, hy⟩ : M')).2 fun σ => by
      rw [Subsingleton.elim σ 1, AlgEquiv.one_apply]
    have hcy : (c : Ω) = y := congrArg (fun z : M' => (z : Ω)) hc'
    rw [← hcy]
    exact c.2
  obtain ⟨n, b, hn, ⟨a, ha⟩, hb, ⟨ε, hε, hdist⟩, htame⟩ := abs_root_eq_of_prime_degree hp hvp hD hI' hζ hnt
  refine ⟨n, b, b.2, fun hbK => hb ⟨⟨b, hbK⟩, Subtype.ext rfl⟩, hn, ?_, ?_, ?_⟩
  · have hab : (a : Ω) = (b : Ω) ^ n := congrArg (fun z : M' => (z : Ω)) ha
    rw [← hab]
    exact a.2
  · exact lt_of_lt_of_le hε (le_ciInf fun c => hdist c)
  · intro hnp c hc
    exact htame hnp ⟨c, hc⟩

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.FieldTowers
