import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.IntegralMonomials
noncomputable section
open scoped BigOperators Classical
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids
universe u

variable {k : Type u} [Field k] {vk : Valuation k NNReal} {r c m : ℕ} (S₀ : Finset (k × (Fin r → ℤ))) (wt : ExponentLattice r c →+ ℤ)

def monomialWeight (v : Fin S₀.card ⊕ Fin c → ℕ) : ℤ := ∑ i, (v i : ℤ) * wt (generators S₀ c i).2

theorem weight_monomial_generators_eq_monomialWeight (v : Fin S₀.card ⊕ Fin c → ℕ) (n : ℤ) : wt (monomial (generators S₀ c) v n).2 = monomialWeight S₀ wt v + n * wt (0, 0, 1) :=
  weight_monomial _ wt v n

theorem monomialWeight_eq_mod_add_div (d : ℕ) (v : Fin S₀.card ⊕ Fin c → ℕ) :
    monomialWeight S₀ wt v = monomialWeight S₀ wt (fun i => v i % d) + (d : ℤ) * monomialWeight S₀ wt (fun i => v i / d) := by
  unfold monomialWeight
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : ((v i : ℕ) : ℤ) = ((v i % d : ℕ) : ℤ) + (d : ℤ) * ((v i / d : ℕ) : ℤ) := by
    exact_mod_cast (Nat.mod_add_div (v i) d).symm
  rw [h]; ring

theorem monomial_eq_pairMul_mod_div (d : ℕ) (v : Fin S₀.card ⊕ Fin c → ℕ) (n n' : ℤ) :
    monomial (generators S₀ c) v n = pairMul (monomial (generators S₀ c) (fun i => v i % d) n') (monomial (generators S₀ c) (d • fun i => v i / d) (n - n')) := by
  have hv : v = (fun i => v i % d) + d • (fun i => v i / d) := by
    funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; exact (Nat.mod_add_div (v i) d).symm
  have h := monomial_add (generators S₀ c) (fun i => v i % d) (d • fun i => v i / d) n' (n - n')
  rwa [← hv, add_sub_cancel] at h

def weightRepresentatives (l : ℤ) : Finset (k × ExponentLattice r c) :=
  (Finset.univ.filter fun ρ : Fin S₀.card ⊕ Fin c → Fin (wt (0, 0, 1)).natAbs =>
      wt (0, 0, 1) ∣ l - monomialWeight S₀ wt (fun i => (ρ i : ℕ))).image
    fun ρ => monomial (generators S₀ c) (fun i => (ρ i : ℕ)) ((l - monomialWeight S₀ wt (fun i => (ρ i : ℕ))) / wt (0, 0, 1))

variable {t : Fin m → Fin r → kˣ}

theorem mem_extendedExponentMonoid_of_mem_weightRepresentatives (hS : ∀ s ∈ S₀, s ∈ polytopeMonoid vk t ∧ s.1 ≠ 0) (l : ℤ) {s : k × ExponentLattice r c} (hs : s ∈ weightRepresentatives S₀ wt l) :
    s ∈ extendedExponentMonoid (polytopeMonoid vk t) c ∧ wt s.2 = l := by
  obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.1 hs
  refine ⟨monomial_mem_extendedExponentMonoid S₀ hS _ _, ?_⟩
  rw [weight_monomial_generators_eq_monomialWeight, Int.ediv_mul_cancel (Finset.mem_filter.1 hρ).2]; ring

theorem exists_weightRepresentative_mul_monomial (hS : ∀ s ∈ S₀, s ∈ polytopeMonoid vk t ∧ s.1 ≠ 0) (hgen : ∀ q ∈ polytopeMonoid vk t, GeneratedByIntegralConstantsAnd vk S₀ q)
    (hw0 : wt (0, 0, 1) ≠ 0) {l : ℤ} {x : k × ExponentLattice r c} (hx : x ∈ extendedExponentMonoid (polytopeMonoid vk t) c) (hl : wt x.2 = l) :
    ∃ s ∈ weightRepresentatives S₀ wt l, ∃ (u : k) (v : Fin S₀.card ⊕ Fin c → ℕ) (n : ℤ), u ≠ 0 ∧ vk u ≤ 1 ∧
      monomialWeight S₀ wt v + n * wt (0, 0, 1) = 0 ∧
      (∀ i, (wt (0, 0, 1)).natAbs ∣ v i) ∧ x.1 = u * (s.1 * (monomial (generators S₀ c) v n).1) ∧ x.2 = s.2 + (monomial (generators S₀ c) v n).2 := by
  obtain ⟨u, v, hu0, hu, h1, h2⟩ := exists_const_mul_monomial_of_mem S₀ hgen hx
  set d := (wt (0, 0, 1)).natAbs with hd_def
  have hd : 0 < d := Int.natAbs_pos.2 hw0
  let ρ : Fin S₀.card ⊕ Fin c → Fin d := fun i => ⟨v i % d, Nat.mod_lt _ hd⟩
  have hwv : monomialWeight S₀ wt v + x.2.2.2 * wt (0, 0, 1) = l := by rw [← weight_monomial_generators_eq_monomialWeight, ← h2, hl]
  have hdw : wt (0, 0, 1) ∣ (d : ℤ) := Int.dvd_natAbs.2 dvd_rfl
  have hdiv : wt (0, 0, 1) ∣ l - monomialWeight S₀ wt (fun i => (ρ i : ℕ)) := by
    have : l - monomialWeight S₀ wt (fun i => (ρ i : ℕ)) = (d : ℤ) * monomialWeight S₀ wt (fun i => v i / d) + x.2.2.2 * wt (0, 0, 1) := by
      rw [← hwv, monomialWeight_eq_mod_add_div S₀ wt d v]; ring
    rw [this]; exact dvd_add (dvd_mul_of_dvd_left hdw _) (dvd_mul_left _ _)
  set n' := (l - monomialWeight S₀ wt (fun i => (ρ i : ℕ))) / wt (0, 0, 1) with hn'
  have hsp := monomial_eq_pairMul_mod_div S₀ d v x.2.2.2 n'
  refine ⟨monomial (generators S₀ c) (fun i => (ρ i : ℕ)) n', Finset.mem_image.2 ⟨ρ, Finset.mem_filter.2 ⟨Finset.mem_univ _, hdiv⟩, rfl⟩,
    u, d • (fun i => v i / d), x.2.2.2 - n', hu0, hu, ?_, ?_, ?_, ?_⟩
  · have e1 : n' * wt (0, 0, 1) = l - monomialWeight S₀ wt (fun i => (ρ i : ℕ)) := Int.ediv_mul_cancel hdiv
    have e2 : monomialWeight S₀ wt (d • fun i => v i / d) = (d : ℤ) * monomialWeight S₀ wt (fun i => v i / d) := by
      unfold monomialWeight; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring
    have e3 := monomialWeight_eq_mod_add_div S₀ wt d v
    have e4 : monomialWeight S₀ wt (fun i => (ρ i : ℕ)) = monomialWeight S₀ wt (fun i => v i % d) := rfl
    rw [e2]; linear_combination hwv - e1 - e3 + e4
  · intro i; exact dvd_mul_right _ _
  · rw [h1, hsp]; rfl
  · exact h2.trans (congrArg Prod.snd hsp)

theorem exists_finite_set_weight_representatives (hS : ∀ s ∈ S₀, s ∈ polytopeMonoid vk t ∧ s.1 ≠ 0) (hgen : ∀ q ∈ polytopeMonoid vk t, GeneratedByIntegralConstantsAnd vk S₀ q)
    (hw0 : wt (0, 0, 1) ≠ 0) (l : ℤ) :
    ∃ S : Set (k × ExponentLattice r c), S.Finite ∧ (∀ s ∈ S, s ∈ extendedExponentMonoid (polytopeMonoid vk t) c ∧ wt s.2 = l) ∧
      ∀ x ∈ extendedExponentMonoid (polytopeMonoid vk t) c, wt x.2 = l → ∃ s ∈ S, (x.1 / s.1, x.2 - s.2) ∈ extendedExponentMonoid (polytopeMonoid vk t) c := by
  refine ⟨↑(weightRepresentatives S₀ wt l), Finset.finite_toSet _, fun s hs => mem_extendedExponentMonoid_of_mem_weightRepresentatives S₀ wt hS l hs, fun x hx hl => ?_⟩
  obtain ⟨s, hs, u, v, n, hu0, hu, -, -, h1, h2⟩ := exists_weightRepresentative_mul_monomial S₀ wt hS hgen hw0 hx hl
  refine ⟨s, hs, ?_⟩
  have hs0 : s.1 ≠ 0 := (mem_extendedExponentMonoid_of_mem_weightRepresentatives S₀ wt hS l hs).1.1
  have e : ((x.1 / s.1, x.2 - s.2) : k × ExponentLattice r c) = (u * (monomial (generators S₀ c) v n).1, (monomial (generators S₀ c) v n).2) := by
    refine Prod.ext ?_ ?_
    · simp only; rw [h1]; field_simp
    · simp only; rw [h2]; abel
  rw [e]; exact const_mul_mem_extendedExponentMonoid (monomial_mem_extendedExponentMonoid S₀ hS v n) hu0 hu

def weightZeroGenerators : Finset (k × ExponentLattice r c) :=
  Finset.univ.image fun i : Fin S₀.card ⊕ Fin c => monomial (generators S₀ c) (Pi.single i (wt (0, 0, 1)).natAbs)
    (-(((wt (0, 0, 1)).natAbs : ℤ) / wt (0, 0, 1) * wt (generators S₀ c i).2))

theorem exists_finset_generating_weight_zero (hS : ∀ s ∈ S₀, s ∈ polytopeMonoid vk t ∧ s.1 ≠ 0) (hgen : ∀ q ∈ polytopeMonoid vk t, GeneratedByIntegralConstantsAnd vk S₀ q)
    (hw0 : wt (0, 0, 1) ≠ 0) :
    ∃ S : Finset (k × ExponentLattice r c), (∀ s ∈ S, s ∈ extendedExponentMonoid (polytopeMonoid vk t) c ∧ wt s.2 = 0) ∧
      ∀ x ∈ extendedExponentMonoid (polytopeMonoid vk t) c, wt x.2 = 0 → ∃ (e : k × ExponentLattice r c → ℕ) (u : k), vk u ≤ 1 ∧
        x.1 = u * ∏ s ∈ S, s.1 ^ e s ∧ x.2 = ∑ s ∈ S, e s • s.2 := by
  set d := (wt (0, 0, 1)).natAbs with hd_def
  have hdw : wt (0, 0, 1) ∣ (d : ℤ) := Int.dvd_natAbs.2 dvd_rfl
  have hD : (d : ℤ) / wt (0, 0, 1) * wt (0, 0, 1) = d := Int.ediv_mul_cancel hdw
  set nI : Fin S₀.card ⊕ Fin c → ℤ := fun i => -((d : ℤ) / wt (0, 0, 1) * wt (generators S₀ c i).2) with hnI
  have hsingle : ∀ i, monomialWeight S₀ wt (Pi.single i d) = d * wt (generators S₀ c i).2 := by
    intro i; unfold monomialWeight
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp)]
    simp
  refine ⟨weightRepresentatives S₀ wt 0 ∪ weightZeroGenerators S₀ wt, fun s hs => ?_, fun x hx hl => ?_⟩
  · rcases Finset.mem_union.1 hs with hs | hs
    · exact mem_extendedExponentMonoid_of_mem_weightRepresentatives S₀ wt hS 0 hs
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hs
      refine ⟨monomial_mem_extendedExponentMonoid S₀ hS _ _, ?_⟩
      rw [weight_monomial_generators_eq_monomialWeight, hsingle]
      linear_combination (-(wt (generators S₀ c i).2)) * hD
  obtain ⟨s, hs, u, v, n, -, hu, hvn, hdv, h1, h2⟩ := exists_weightRepresentative_mul_monomial S₀ wt hS hgen hw0 hx hl
  have hgb : IsIntegralMonomialIn vk (weightRepresentatives S₀ wt 0 ∪ weightZeroGenerators S₀ wt) (monomial (generators S₀ c) v n) := by
    have hv : v = ∑ i, (v i / d) • Pi.single i d := by
      funext j
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_zero]
      rw [Finset.sum_ite_eq]; simp only [Finset.mem_univ, if_true]; exact (Nat.div_mul_cancel (hdv j)).symm
    have hn : n = ∑ i, ((v i / d : ℕ) : ℤ) * nI i := by
      refine mul_right_cancel₀ hw0 ?_
      rw [Finset.sum_mul]
      have e1 : ∀ i, ((v i / d : ℕ) : ℤ) * nI i * wt (0, 0, 1) = -(d * ((v i / d : ℕ) : ℤ) * wt (generators S₀ c i).2) := by
        intro i; simp only [hnI]; linear_combination (-(((v i / d : ℕ) : ℤ) * wt (generators S₀ c i).2)) * hD
      rw [Finset.sum_congr rfl fun i _ => e1 i, Finset.sum_neg_distrib]
      have e2 : monomialWeight S₀ wt v = ∑ i, (d : ℤ) * ((v i / d : ℕ) : ℤ) * wt (generators S₀ c i).2 := by
        unfold monomialWeight; refine Finset.sum_congr rfl fun i _ => ?_
        have : ((v i : ℕ) : ℤ) = (d : ℤ) * ((v i / d : ℕ) : ℤ) := by exact_mod_cast (Nat.mul_div_cancel' (hdv i)).symm
        rw [this]
      linear_combination hvn - e2
    have key : ∀ T : Finset (Fin S₀.card ⊕ Fin c), IsIntegralMonomialIn vk (weightRepresentatives S₀ wt 0 ∪ weightZeroGenerators S₀ wt)
        (monomial (generators S₀ c) (∑ i ∈ T, (v i / d) • Pi.single i d) (∑ i ∈ T, ((v i / d : ℕ) : ℤ) * nI i)) := by
      intro T
      induction T using Finset.induction_on with
      | empty => simpa [monomial_zero] using isIntegralMonomialIn_one (vk := vk) (weightRepresentatives S₀ wt 0 ∪ weightZeroGenerators S₀ wt)
      | insert a T ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, monomial_add]
        refine isIntegralMonomialIn_pairMul (isIntegralMonomialIn_monomial_nsmul _ (isIntegralMonomialIn_of_mem (Finset.mem_union_right _ (Finset.mem_image.2 ⟨a, Finset.mem_univ _, rfl⟩))) _) ih
    rw [hv, hn]; exact key Finset.univ
  have hx' : x = (u * (pairMul s (monomial (generators S₀ c) v n)).1, (pairMul s (monomial (generators S₀ c) v n)).2) := Prod.ext h1 h2
  rw [hx']
  exact isIntegralMonomialIn_const_mul (isIntegralMonomialIn_pairMul (isIntegralMonomialIn_of_mem (Finset.mem_union_left _ hs)) hgb) hu

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants
