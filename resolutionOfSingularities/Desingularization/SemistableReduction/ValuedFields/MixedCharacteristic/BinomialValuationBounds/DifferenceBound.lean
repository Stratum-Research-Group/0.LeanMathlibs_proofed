import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.BinomialValuationBounds.RootCloseness
open scoped NNReal Topology
open Polynomial IntermediateField

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.RootCloseness

open Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ReductionImplications.ReductionSteps

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

theorem exists_conj_pair [IsAlgClosed Ω] (E : IntermediateField k Ω) {τ β τ' : Ω}
    (hτ : IsIntegral E τ) (hβ : IsIntegral E β) (hτ' : aeval τ' (minpoly E τ) = 0) :
    ∃ β' : Ω, (∀ P : Polynomial E, aeval β P = 0 → aeval β' P = 0) ∧
      aeval (τ' - β') (minpoly E (τ - β)) = 0 := by
  have hK : ∀ s ∈ ({τ, β} : Set Ω), IsIntegral E s ∧
      ((minpoly E s).map (algebraMap E Ω)).Splits := fun s hs => by
    refine ⟨?_, IsAlgClosed.splits _⟩
    rcases hs with rfl | rfl
    · exact hτ
    · exact hβ
  have h1 : τ ∈ adjoin E ({τ, β} : Set Ω) := subset_adjoin _ _ (by simp)
  have h2 : β ∈ adjoin E ({τ, β} : Set Ω) := subset_adjoin _ _ (by simp)
  obtain ⟨φ, hφ⟩ := exists_algHom_adjoin_of_splits_of_aeval hK h1 hτ'
  refine ⟨φ ⟨β, h2⟩, fun P hP => ?_, ?_⟩
  · have : aeval (⟨β, h2⟩ : adjoin E ({τ, β} : Set Ω)) P = 0 := by
      have h4 := aeval_algHom_apply (adjoin E ({τ, β} : Set Ω)).val
        (⟨β, h2⟩ : adjoin E ({τ, β} : Set Ω)) P
      exact Subtype.ext (h4.symm.trans hP)
    rw [aeval_algHom_apply, this, map_zero]
  · have h3 : minpoly E (τ - β) = minpoly E ((⟨τ, h1⟩ - ⟨β, h2⟩ : adjoin E ({τ, β} : Set Ω))) :=
      minpoly.algebraMap_eq (A := E) (B' := Ω) (algebraMap (adjoin E ({τ, β} : Set Ω)) Ω).injective
        (⟨τ, h1⟩ - ⟨β, h2⟩ : adjoin E ({τ, β} : Set Ω))
    rw [h3, ← hφ, ← map_sub, aeval_algHom_apply, minpoly.aeval, map_zero]

theorem eventually_mul_pow_lt (ρ α β : ℝ≥0) (n : ℕ) (h : α * ρ ^ n < β) :
    ∀ᶠ s in 𝓝[>] ρ, α * s ^ n < β := by
  have hc : Continuous fun s : ℝ≥0 => α * s ^ n := by fun_prop
  exact (hc.continuousAt.eventually_lt continuousAt_const h).filter_mono nhdsWithin_le_nhds

theorem valuation_sub_bound_at_zero [IsAlgClosed Ω] {p : ℕ} (hp : p.Prime) {ϑ : ℝ≥0} (hpϑ : w (p : Ω) < ϑ) (hϑ : ϑ < 1)
    (hA1 : IsAffineOneReducible k Ω w p) : IsAffineTwoReducible k Ω w p ϑ := by
  classical
  intro E U c a j hIso hD G hG0 hGE hdeg τ hτ
  by_contra hlt
  rw [not_le] at hlt
  have hρ0 : 0 < LocalUniformization.dist w U E := lt_of_le_of_lt zero_le hlt
  have hRootBound := root_bound_at_zero (k := k) w hp hϑ E U c a j hD
  obtain ⟨ha, hc, _, _, hLeast⟩ := hD
  have hq : 0 < p ^ j := pow_pos hp.pos j
  obtain ⟨G', hG'⟩ := (mem_lifts G).1 ((lifts_iff_coeff_lifts G).2 (fun i => ⟨⟨_, hGE i⟩, rfl⟩) :
    G ∈ lifts (algebraMap E Ω))
  have hG'0 : G' ≠ 0 := fun h => hG0 (by rw [← hG', h, Polynomial.map_zero])
  have hG'τ : aeval τ G' = 0 := by rw [aeval_def, ← eval_map, hG', hτ]
  have hint : IsIntegral E τ := isAlgebraic_iff_isIntegral.1 ⟨G', hG'0, hG'τ⟩
  have hm : (minpoly E τ).natDegree < p ^ j := by
    refine lt_of_le_of_lt (natDegree_le_of_dvd (minpoly.dvd E τ hG'τ) hG'0) ?_
    rwa [← hG', natDegree_map] at hdeg
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq a hq
  have hzint : IsIntegral E z := IsIntegral.of_pow hq (by
    rw [hz]; exact isIntegral_algebraMap (R := E) (x := ⟨a, ha⟩))
  have hβint : IsIntegral E (c + z) :=
    (isIntegral_algebraMap (R := E) (x := ⟨c, hc⟩)).add hzint
  have hβ0 : w (U - (c + z)) < LocalUniformization.dist w U E := hRootBound _ (by rw [add_sub_cancel_left, hz])
  have hconj : ∀ τ', aeval τ' (minpoly E τ) = 0 → w (U - τ') < LocalUniformization.dist w U E := fun τ' hτ' => by
    obtain ⟨β', h1, h2⟩ := exists_conj_pair E hint hβint hτ'
    have h3 : (β' - c) ^ p ^ j = a := by
      have := h1 ((X - C (⟨c, hc⟩ : E)) ^ p ^ j - C (⟨a, ha⟩ : E)) (by
        simp only [map_sub, map_pow, aeval_X, aeval_C]
        change (c + z - c) ^ p ^ j - a = 0
        rw [add_sub_cancel_left, hz, sub_self])
      simp only [map_sub, map_pow, aeval_X, aeval_C] at this
      exact sub_eq_zero.1 this
    have h4 : w (τ' - β') = w (τ - (c + z)) := hIso _ _ (hint.sub hβint) h2
    have h5 : w (τ - (c + z)) < LocalUniformization.dist w U E := by
      have : τ - (c + z) = (U - (c + z)) - (U - τ) := by ring
      rw [this]; exact w.map_sub_lt hβ0 hlt
    have : U - τ' = (U - β') - (τ' - β') := by ring
    rw [this]
    exact w.map_sub_lt (hRootBound β' h3) (h4 ▸ h5)
  have hne : minpoly E τ ≠ 0 := minpoly.ne_zero hint
  have hρ' : ((minpoly E τ).aroots Ω).toFinset.sup (fun τ' => w (U - τ')) < LocalUniformization.dist w U E :=
    (Finset.sup_lt_iff (by simpa using hρ0)).2 (fun τ' h => hconj τ' (by
      rw [Multiset.mem_toFinset, mem_aroots'] at h; exact h.2))
  have hle : ∀ τ', aeval τ' (minpoly E τ) = 0 →
      w (U - τ') ≤ ((minpoly E τ).aroots Ω).toFinset.sup (fun τ' => w (U - τ')) := fun τ' h =>
    Finset.le_sup (f := fun τ' => w (U - τ')) (by
      rw [Multiset.mem_toFinset, mem_aroots']; exact ⟨(Polynomial.map_ne_zero_iff (algebraMap E Ω).injective).2 hne, h⟩)
  generalize ((minpoly E τ).aroots Ω).toFinset.sup (fun τ' => w (U - τ')) = ρ' at hρ' hle
  obtain ⟨i, m', hm', hdegτ⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (minpoly.natDegree_pos hint).ne' p hp.ne_one
  have hm'0 : 0 < m' := Nat.pos_of_ne_zero (fun h => hm' (h ▸ dvd_zero p))
  have hij : i < j := (Nat.pow_lt_pow_iff_right hp.one_lt).1
    (lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hm'0) (hdegτ ▸ hm))
  obtain ⟨_, hA⟩ := hA1 E U τ ρ' i m' hint hρ' hle hdegτ hm'
  have hqi : 0 < p ^ i := pow_pos hp.pos i
  have e1 : ρ' * LocalUniformization.dist w U E ^ (p ^ i - 1) < LocalUniformization.dist w U E ^ p ^ i := by
    calc ρ' * LocalUniformization.dist w U E ^ (p ^ i - 1) < LocalUniformization.dist w U E * LocalUniformization.dist w U E ^ (p ^ i - 1) :=
          mul_lt_mul_of_pos_right hρ' (pow_pos hρ0 _)
      _ = LocalUniformization.dist w U E ^ p ^ i := by rw [← pow_succ']; congr 1; omega
  have e2 : w (p : Ω) * LocalUniformization.dist w U E ^ p ^ i < ϑ * LocalUniformization.dist w U E ^ p ^ i :=
    mul_lt_mul_of_pos_right hpϑ (pow_pos hρ0 _)
  obtain ⟨s, hs1, hs2, hs3⟩ := ((eventually_mul_pow_lt _ _ _ _ e1).and
    ((eventually_mul_pow_lt _ _ _ _ e2).and self_mem_nhdsWithin)).exists
  obtain ⟨c₁, hc₁, hc₁s⟩ := Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.HenselizationClosure.exists_lt_of_dist_lt w U E hs3
  have f1 : ρ' * w (U - c₁) ^ (p ^ i - 1) < LocalUniformization.dist w U E ^ p ^ i :=
    lt_of_le_of_lt (by gcongr) hs1
  have f2 : w (p : Ω) * w (U - c₁) ^ p ^ i < ϑ * LocalUniformization.dist w U E ^ p ^ i :=
    lt_of_le_of_lt (by gcongr) hs2
  obtain ⟨b, hb, hb'⟩ := hA c₁ hc₁ f1
  exact absurd (hLeast i hij c₁ ⟨hc₁, f2⟩ b hb) (not_le.2 (lt_of_le_of_lt hb' f1))

theorem valuation_sub_bound_forall (hA1 : AllAffineOneReducible.{u}) : AllAffineTwoReducible.{u} :=
  fun p hp k _ _ Ω _ _ _ w hc hG hpw _ hpϑ hϑ => valuation_sub_bound_at_zero w hp.out hpϑ hϑ (hA1 p k Ω w hc hG hpw)

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.RootCloseness
