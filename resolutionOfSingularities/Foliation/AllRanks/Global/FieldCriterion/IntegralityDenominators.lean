import Foliation.AllRanks.Global.FieldCriterion.ConjugateChartsUnderAutomorphism
import Foliation.AllRanks.Global.Stages.SubalgebraPrimesAndLocalizations
import Foliation.AllRanks.Global.Stages.NormalizationInside
import Foliation.AllRanks.Global.Stages.NormalizationFiniteType
import Foliation.AllRanks.Global.FieldCriterion.BlowupChainFacts

noncomputable section

namespace Foliation.AllRanks.Global.FieldCriterion

open Compat.Torification Statement.RationalCharts Stages Classical Polynomial

universe u

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem isIntegral_trans_of_le_subalgebra {R₀ A : Subalgebra k E} (h : R₀ ≤ A) (hA : ∀ a ∈ A, IsIntegral R₀ a) {x : E}
    (hx : IsIntegral A x) : IsIntegral R₀ x := by
  letI : Algebra R₀ A := (Subalgebra.inclusion h).toRingHom.toAlgebra
  haveI : IsScalarTower R₀ A E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.IsIntegral R₀ A :=
    ⟨fun a => (isIntegral_algHom_iff (IsScalarTower.toAlgHom R₀ A E) Subtype.val_injective).1 (hA a a.2)⟩
  exact isIntegral_trans x hx

theorem isIntegral_of_le_subalgebra {R₀ A : Subalgebra k E} (h : R₀ ≤ A) {x : E} (hx : IsIntegral R₀ x) :
    IsIntegral A x := by
  letI : Algebra R₀ A := (Subalgebra.inclusion h).toRingHom.toAlgebra
  haveI : IsScalarTower R₀ A E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact hx.tower_top

theorem exists_mul_isIntegral_of_denominators {R₀ T : Subalgebra k E} (hRT : R₀ ≤ T) (U : Set E) (hUR : U ⊆ R₀) (hU1 : (1 : E) ∈ U)
    (hUm : ∀ a ∈ U, ∀ b ∈ U, a * b ∈ U) (hden : ∀ c ∈ T, ∃ a ∈ U, a * c ∈ R₀) {d : E} (hd : IsIntegral T d) :
    ∃ a ∈ U, IsIntegral R₀ (a * d) := by
  obtain ⟨q, hqm, hq⟩ := hd

  have hall : ∀ s : Finset ℕ, ∃ a ∈ U, ∀ i ∈ s, a * ((q.coeff i : T) : E) ∈ R₀ := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, hU1, by simp⟩
    | insert j s hj ih =>
      obtain ⟨a, ha, hs⟩ := ih
      obtain ⟨b, hb, hbj⟩ := hden _ (q.coeff j).2
      refine ⟨a * b, hUm a ha b hb, ?_⟩
      intro i hi
      rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [mul_assoc]; exact R₀.mul_mem (hUR ha) hbj
      · rw [mul_comm a b, mul_assoc]; exact R₀.mul_mem (hUR hb) (hs i hi)
  obtain ⟨a, ha, hcl⟩ := hall (Finset.range (q.natDegree + 1))
  let aT : T := ⟨a, hRT (hUR ha)⟩
  set q' := q.scaleRoots aT with hq'
  have hq'm : q'.Monic := by
    unfold Polynomial.Monic Polynomial.leadingCoeff
    rw [hq', Polynomial.natDegree_scaleRoots, Polynomial.coeff_scaleRoots_natDegree]
    exact hqm
  let f : R₀ →+* T := (Subalgebra.inclusion hRT).toRingHom
  have hlifts : q' ∈ Polynomial.lifts f := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [hq', Polynomial.coeff_scaleRoots]
    by_cases hn : n ≤ q.natDegree
    · by_cases hnd : n = q.natDegree
      · subst hnd
        rw [Nat.sub_self, pow_zero, mul_one]
        have : q.coeff q.natDegree = 1 := hqm
        rw [this]; exact ⟨1, _root_.map_one f⟩
      · have hlt : n < q.natDegree := lt_of_le_of_ne hn hnd
        obtain ⟨m, hm⟩ : ∃ m, q.natDegree - n = m + 1 := ⟨q.natDegree - n - 1, by omega⟩
        rw [hm, pow_succ]
        have hmem : ((q.coeff n * (aT ^ m * aT) : T) : E) ∈ R₀ := by
          show ((q.coeff n : T) : E) * (a ^ m * a) ∈ R₀
          have h1 := hcl n (Finset.mem_range.2 (by omega))
          have : ((q.coeff n : T) : E) * (a ^ m * a) = a ^ m * (a * ((q.coeff n : T) : E)) := by ring
          rw [this]
          exact R₀.mul_mem (R₀.pow_mem (hUR ha) m) h1
        exact ⟨⟨_, hmem⟩, rfl⟩
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
      exact ⟨0, _root_.map_zero f⟩
  obtain ⟨q₀, hq₀, -, hq₀m⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlifts hq'm
  refine ⟨a, ha, q₀, hq₀m, ?_⟩
  have h0 : Polynomial.eval₂ (algebraMap T E) (algebraMap T E aT * d) q' = 0 :=
    Polynomial.scaleRoots_eval₂_eq_zero (algebraMap T E) hq
  rw [← hq₀, Polynomial.eval₂_map] at h0
  exact h0

theorem exists_mem_awayE_of_finset_fractions {A : Subalgebra k E} (U : Set E) (hUA : U ⊆ A) (hU1 : (1 : E) ∈ U)
    (hUm : ∀ a ∈ U, ∀ b ∈ U, a * b ∈ U) (hU0 : (0 : E) ∉ U) (s : Finset E)
    (hs : ∀ z ∈ s, ∃ c ∈ A, ∃ t ∈ U, z = c / t) : ∃ t ∈ U, ∀ z ∈ s, z ∈ awayE A t := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, hU1, by simp⟩
  | insert z s hz ih =>
    obtain ⟨t₀, ht₀, hs0⟩ := ih (fun w hw => hs w (Finset.mem_insert_of_mem hw))
    obtain ⟨c, hc, t₁, ht₁, rfl⟩ := hs z (Finset.mem_insert_self z s)
    have ht₀0 : t₀ ≠ 0 := fun h => hU0 (h ▸ ht₀)
    have ht₁0 : t₁ ≠ 0 := fun h => hU0 (h ▸ ht₁)
    refine ⟨t₀ * t₁, hUm _ ht₀ _ ht₁, ?_⟩
    have hinv : (t₀ * t₁)⁻¹ ∈ awayE A (t₀ * t₁) := inv_mem_awayE_self A _
    have hle : A ≤ awayE A (t₀ * t₁) := subalgebra_le_awayE A _
    have hsub : awayE A t₀ ≤ awayE A (t₀ * t₁) := by
      apply CoarseIdeal.awayE_le hle
      have : t₀⁻¹ = t₁ * (t₀ * t₁)⁻¹ := by field_simp
      rw [this]; exact mul_mem (hle (hUA ht₁)) hinv
    intro w hw
    rcases Finset.mem_insert.1 hw with rfl | hw
    · have : c / t₁ = c * t₀ * (t₀ * t₁)⁻¹ := by field_simp
      rw [this]; exact mul_mem (mul_mem (hle hc) (hle (hUA ht₀))) hinv
    · exact hsub (hs0 w hw)

theorem awayE_mul_eq_of_mutual_awayE {C₀ C' : Subalgebra k E} {t u : E} (ht : t ∈ C') (hu : u ∈ C₀) (ht0 : t ≠ 0) (hu0 : u ≠ 0)
    (h1 : C₀ ≤ awayE C' t) (h2 : C' ≤ awayE C₀ u) :
    ∃ v ∈ C₀, ∃ c ∈ C', ∃ n m : ℕ, u = c / t ^ n ∧ t = v / u ^ m ∧ v ≠ 0 ∧ c ≠ 0 ∧
      awayE C₀ (u * v) = awayE C' (t * c) := by
  obtain ⟨c, hc, n, hcu⟩ := KummerCharts.exists_eq_div_pow_of_mem_awayIn C' t ht ht0 (h1 hu)
  obtain ⟨v, hv, m, hvt⟩ := KummerCharts.exists_eq_div_pow_of_mem_awayIn C₀ u hu hu0 (h2 ht)
  have hc0 : c ≠ 0 := by rintro rfl; apply hu0; rw [hcu, zero_div]
  have hv0 : v ≠ 0 := by rintro rfl; apply ht0; rw [hvt, zero_div]
  refine ⟨v, hv, c, hc, n, m, hcu, hvt, hv0, hc0, le_antisymm ?_ ?_⟩
  ·
    have hle : C' ≤ awayE C' (t * c) := subalgebra_le_awayE C' _
    have hinv : (t * c)⁻¹ ∈ awayE C' (t * c) := inv_mem_awayE_self C' _
    have htinv : t⁻¹ ∈ awayE C' (t * c) := by
      have : t⁻¹ = c * (t * c)⁻¹ := by field_simp
      rw [this]; exact mul_mem (hle hc) hinv
    have hC₀ : C₀ ≤ awayE C' (t * c) := h1.trans (CoarseIdeal.awayE_le hle htinv)
    have huinv : u⁻¹ ∈ awayE C' (t * c) := by
      have : u⁻¹ = t ^ n * t * (t * c)⁻¹ := by rw [hcu]; field_simp
      rw [this]; exact mul_mem (mul_mem (pow_mem (hle ht) n) (hle ht)) hinv
    have hvinv : v⁻¹ ∈ awayE C' (t * c) := by
      have : v⁻¹ = t⁻¹ * (u⁻¹) ^ m := by
        have : v = t * u ^ m := by rw [hvt]; field_simp
        rw [this, mul_inv, inv_pow]
      rw [this]; exact mul_mem htinv (pow_mem huinv m)
    apply CoarseIdeal.awayE_le hC₀
    rw [mul_inv]; exact mul_mem huinv hvinv
  · have hle : C₀ ≤ awayE C₀ (u * v) := subalgebra_le_awayE C₀ _
    have hinv : (u * v)⁻¹ ∈ awayE C₀ (u * v) := inv_mem_awayE_self C₀ _
    have huinv : u⁻¹ ∈ awayE C₀ (u * v) := by
      have : u⁻¹ = v * (u * v)⁻¹ := by field_simp
      rw [this]; exact mul_mem (hle hv) hinv
    have hC' : C' ≤ awayE C₀ (u * v) := h2.trans (CoarseIdeal.awayE_le hle huinv)
    have hvinv : v⁻¹ ∈ awayE C₀ (u * v) := by
      have : v⁻¹ = u * (u * v)⁻¹ := by field_simp
      rw [this]; exact mul_mem (hle hu) hinv
    have htinv : t⁻¹ ∈ awayE C₀ (u * v) := by
      have : t⁻¹ = u ^ m * v⁻¹ := by rw [hvt]; field_simp
      rw [this]; exact mul_mem (pow_mem (hle hu) m) hvinv
    have hcinv : c⁻¹ ∈ awayE C₀ (u * v) := by
      have : c⁻¹ = u⁻¹ * (t⁻¹) ^ n := by
        have : c = u * t ^ n := by rw [hcu]; field_simp
        rw [this, mul_inv, inv_pow]
      rw [this]; exact mul_mem huinv (pow_mem htinv n)
    apply CoarseIdeal.awayE_le hC'
    rw [mul_inv]; exact mul_mem htinv hcinv

end Foliation.AllRanks.Global.FieldCriterion

end
