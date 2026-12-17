import Desingularization.SemistableReduction.ResidueCharP.IntegralClosureFiniteness.Defectless.GaussRingIntegralClosure
import Desingularization.LinearIndependenceDeterminant.DeterminantOfLinearIndependent

open scoped NNReal

universe u

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.NoDefectGalois

open Desingularization.SemistableReduction.LevelIdeals.GaussRingFiniteness Desingularization.SemistableReduction.LevelIdeals.GaussRingFiniteness.GaussValuation

variable {C : Type u} [Field C] (vC : Valuation C ℝ≥0) {M : Type u} [Field M] [Algebra C M] {n : ℕ} (t : Fin n → M)

abbrev adjoinRange (C : Type u) [Field C] {M : Type u} [Field M] [Algebra C M] {n : ℕ} (t : Fin n → M) : IntermediateField C M :=
  IntermediateField.adjoin C (Set.range t)

theorem mem_subfield_of_mem_gaussRing {x : M} (hx : x ∈ gaussRing vC t) : x ∈ adjoinRange C t := by
  unfold gaussRing at hx
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with ⟨i, rfl⟩ | ⟨Q, _, rfl⟩
    · exact IntermediateField.subset_adjoin C _ ⟨i, rfl⟩
    · refine inv_mem (IntermediateField.algebra_adjoin_le_adjoin C _ ?_)
      rw [Algebra.adjoin_range_eq_range_aeval]
      exact ⟨Q, rfl⟩
  | algebraMap r => exact (adjoinRange C t).algebraMap_mem (r : C)
  | add _ _ _ _ h1 h2 => exact add_mem h1 h2
  | mul _ _ _ _ h1 h2 => exact mul_mem h1 h2

variable {t}

theorem exists_eq_algebraMap_mul_unit_of_mem (ht : AlgebraicIndependent C t) {z : M} (hz : z ∈ adjoinRange C t) :
    ∃ c : C, ∃ u : M, IsUnitIn (gaussSubring vC t) u ∧ z = algebraMap C M c * u := by
  obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_range_iff C t z).mp hz
  rw [hrs]
  exact exists_aeval_div_aeval_eq_algebraMap_mul_isUnitIn vC ht r s

theorem exists_rank_of_finiteDimensional (ht : AlgebraicIndependent C t) [FiniteDimensional (adjoinRange C t) M] : ∃ N, HasUnitLinearRelation (gaussSubring vC t) N := by
  classical
  refine ⟨Module.finrank (adjoinRange C t) M, fun e => ?_⟩
  have hdep : ¬ LinearIndependent (adjoinRange C t) e := fun h => by
    have h1 := h.fintype_card_le_finrank
    simp at h1
  rw [Fintype.not_linearIndependent_iff] at hdep
  obtain ⟨gg, hsum, i0, hi0⟩ := hdep
  have hcu : ∀ i, ∃ c : C, ∃ u : M, IsUnitIn (gaussSubring vC t) u ∧ ((gg i : adjoinRange C t) : M) = algebraMap C M c * u :=
    fun i => exists_eq_algebraMap_mul_unit_of_mem vC ht (gg i).2
  choose c u hu hcu using hcu
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun i => vC (c i)) ⟨i0, Finset.mem_univ _⟩
  have hci0 : c i0 ≠ 0 := by
    intro h
    apply hi0
    have h1 := hcu i0
    rw [h, map_zero, zero_mul] at h1
    exact Subtype.ext h1
  have hcj : c j ≠ 0 := by
    intro h
    have h1 := hj i0 (Finset.mem_univ _)
    simp only [h, map_zero] at h1
    exact hci0 (vC.zero_iff.mp (le_antisymm h1 zero_le))
  refine ⟨fun i => algebraMap C M (c i / c j) * u i, ?_, ⟨j, ?_⟩, ?_⟩
  · intro i
    refine (gaussSubring vC t).mul_mem (algebraMap_mem_gaussRing_of_valuation_le_one vC _ ?_) (hu i).1
    rw [map_div₀]
    exact div_le_one_of_le₀ (hj i (Finset.mem_univ _)) zero_le
  · simp only [div_self hcj, map_one, one_mul]
    exact hu j
  · have h1 : ∑ i, algebraMap C M (c i / c j) * u i * e i = (algebraMap C M (c j))⁻¹ * ∑ i, gg i • e i := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Algebra.smul_def, IntermediateField.algebraMap_apply, hcu i, map_div₀]
      ring
    rw [h1, hsum, mul_zero]

theorem exists_valuationSubring_dominates (ht : AlgebraicIndependent C t) : ∃ V : ValuationSubring M, Dominates (gaussSubring vC t) V := by
  have := gaussSubring_isLocalRing vC ht
  let A : LocalSubring M := LocalSubring.mk (gaussSubring vC t)
  obtain ⟨V, hV⟩ := A.exists_le_valuationSubring
  obtain ⟨hle, hloc⟩ := LocalSubring.le_def.1 hV
  change gaussSubring vC t ≤ V.toSubring at hle
  refine ⟨V, hle, fun a ha hna => ?_⟩
  have hnu : ¬ IsUnit (⟨a, ha⟩ : gaussSubring vC t) := by
    intro hu
    obtain ⟨b, hb⟩ := hu.exists_right_inv
    apply hna
    have h1 : a * (b : M) = 1 := congrArg Subtype.val hb
    rw [inv_eq_of_mul_eq_one_right h1]
    exact b.2
  have h2 : ¬ IsUnit (Subring.inclusion hle ⟨a, ha⟩) := fun h => hnu (hloc.map_nonunit _ h)
  exact (V.valuation_lt_one_iff ⟨a, hle ha⟩).1 ((IsLocalRing.mem_maximalIdeal _).2 h2)

theorem valuation_algebraMap_le_one_iff (ht : AlgebraicIndependent C t) {V : ValuationSubring M} (hV : Dominates (gaussSubring vC t) V) (c : C) :
    V.valuation (algebraMap C M c) ≤ 1 ↔ vC c ≤ 1 := by
  constructor
  · intro h
    by_contra hcon
    have hlt : 1 < vC c := not_le.mp hcon
    have hc0 : c ≠ 0 := by
      rintro rfl
      simp at hlt
    have h1 : vC c⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hlt
    have h2 : V.valuation (algebraMap C M c⁻¹) < 1 := by
      apply hV.2 _ (algebraMap_mem_gaussRing_of_valuation_le_one vC _ h1.le)
      intro h3
      rw [map_inv₀, inv_inv] at h3
      exact hcon (valuation_le_one_of_algebraMap_mem_gaussRing vC ht c h3)
    have h4 := mul_lt_one_of_lt_of_le h2 h
    rw [← map_mul, ← map_mul, inv_mul_cancel₀ hc0, map_one, map_one] at h4
    exact lt_irrefl _ h4
  · intro h
    exact valuation_le_one_of_mem hV (algebraMap_mem_gaussRing_of_valuation_le_one vC c h)

theorem valuation_natCast_eq_one (hn : ∀ m : ℕ, 0 < m → vC (m : C) = 1) {V : ValuationSubring M} (hV : Dominates (gaussSubring vC t) V) (m : ℕ)
    (hm : 0 < m) : V.valuation (m : M) = 1 := by
  have h1 := hn m hm
  have hm0 : (m : C) ≠ 0 := fun h => by rw [h, map_zero] at h1; exact zero_ne_one h1
  apply valuation_eq_one_of_isUnitIn hV
  refine ⟨?_, ?_, ?_⟩
  · rw [← map_natCast (algebraMap C M)]
    exact algebraMap_mem_gaussRing_of_valuation_le_one vC _ h1.le
  · rw [← map_natCast (algebraMap C M), ← map_inv₀]
    exact algebraMap_mem_gaussRing_of_valuation_le_one vC _ (by rw [map_inv₀, h1, inv_one])
  · rw [← map_natCast (algebraMap C M)]
    exact (map_ne_zero _).2 hm0

theorem algEquiv_apply_eq_self_of_mem_gaussRing (σ : M ≃ₐ[adjoinRange C t] M) {x : M} (hx : x ∈ gaussRing vC t) : σ x = x :=
  σ.commutes ⟨x, mem_subfield_of_mem_gaussRing vC t hx⟩

theorem isIntegral_algEquiv_apply (σ : M ≃ₐ[adjoinRange C t] M) {x : M} (hx : IsIntegral (gaussSubring vC t) x) : IsIntegral (gaussSubring vC t) (σ x) := by
  let φ : M →ₐ[gaussSubring vC t] M := { σ.toRingHom with commutes' := fun r => algEquiv_apply_eq_self_of_mem_gaussRing vC σ r.2 }
  exact hx.map φ

theorem algEquiv_eq_one_of_valuation_sub_lt_one (hC : IsAlgClosed C) (hn : ∀ m : ℕ, 0 < m → vC (m : C) = 1) (ht : AlgebraicIndependent C t)
    [FiniteDimensional (adjoinRange C t) M] {V : ValuationSubring M} (hV : Dominates (gaussSubring vC t) V) (ρ : M ≃ₐ[adjoinRange C t] M)
    (hρ : ∀ b, IsIntegral (gaussSubring vC t) b → V.valuation (ρ b - b) < 1) : ρ = 1 := by
  have := hC
  obtain ⟨N, hN⟩ := exists_rank_of_finiteDimensional vC ht
  have hcu : ∀ y ∈ gaussSubring vC t, ∃ c : C, V.valuation y = V.valuation (algebraMap C M c) := fun y hy => by
    obtain ⟨c, u, hu, rfl⟩ := exists_eq_algebraMap_mul_isUnitIn_of_mem_gaussRing vC ht y hy
    exact ⟨c, by rw [map_mul, valuation_eq_one_of_isUnitIn hV hu, mul_one]⟩
  have hpos : ∀ z : M, z ≠ 0 → 0 < V.valuation z := fun z hz => zero_lt_iff.2 ((V.valuation.ne_zero_iff).2 hz)
  have hstep : ∀ z : M, z ≠ 0 → V.valuation (ρ z - z) < V.valuation z := by
    intro z hz
    obtain ⟨c, hc⟩ := exists_valuation_eq_valuation_algebraMap_of_linear_relation V.valuation hN hcu z
    have hvc : V.valuation (algebraMap C M c) ≠ 0 := by rw [← hc]; exact (hpos z hz).ne'
    have hc0 : algebraMap C M c ≠ 0 := fun h => hvc (by rw [h, map_zero])
    set u := z / algebraMap C M c with hu_def
    have hzu : z = algebraMap C M c * u := by rw [hu_def]; field_simp
    have hu1 : V.valuation u = 1 := by rw [hu_def, map_div₀, hc, div_self hvc]
    have huV : u ∈ V := (V.valuation_le_one_iff u).1 hu1.le
    obtain ⟨β, hβ, huβ, hβ1⟩ := exists_isIntegral_denominator_of_mem hN hV huV
    have hρc : ρ (algebraMap C M c) = algebraMap C M c := ρ.commutes ⟨_, (adjoinRange C t).algebraMap_mem c⟩
    have hβ0 : β ≠ 0 := fun h => by rw [h, map_zero] at hβ1; exact zero_ne_one hβ1
    have hρβ1 : V.valuation (ρ β) = 1 := by
      have h1 : ρ β = (ρ β - β) + β := by ring
      rw [h1, Valuation.map_add_eq_of_lt_right _ (by rw [hβ1]; exact hρ β hβ), hβ1]
    have hρβ0 : ρ β ≠ 0 := fun h => by rw [h, map_zero] at hρβ1; exact zero_ne_one hρβ1
    have hkey : ρ u - u = ((ρ (u * β) - u * β) * β - (u * β) * (ρ β - β)) / (β * ρ β) := by
      rw [map_mul]
      field_simp
      ring
    have huβV : V.valuation (u * β) ≤ 1 := (V.valuation_le_one_iff _).2 (mem_valuationSubring_of_isIntegral _ V hV.1 huβ)
    have hnum : V.valuation ((ρ (u * β) - u * β) * β - (u * β) * (ρ β - β)) < 1 := by
      refine lt_of_le_of_lt (V.valuation.map_sub _ _) (max_lt ?_ ?_)
      · rw [map_mul, hβ1, mul_one]
        exact hρ _ huβ
      · rw [map_mul]
        exact Right.mul_lt_one_of_le_of_lt huβV (hρ β hβ)
    have hu' : V.valuation (ρ u - u) < 1 := by
      rw [hkey, map_div₀, show V.valuation (β * ρ β) = 1 by rw [map_mul, hβ1, hρβ1, one_mul], div_one]
      exact hnum
    have h2 : ρ z - z = algebraMap C M c * (ρ u - u) := by
      rw [hzu, map_mul, hρc]
      ring
    rw [h2, map_mul]
    rw [hc]
    by_contra hge
    have h3 := mul_le_mul_right (not_lt.1 hge) (V.valuation (algebraMap C M c))⁻¹
    rw [← mul_assoc, inv_mul_cancel₀ hvc, one_mul] at h3
    exact not_le.2 hu' h3
  have hiter : ∀ k : ℕ, ∀ z : M, z ≠ 0 → V.valuation ((ρ ^ k) z - z) < V.valuation z := by
    intro k
    induction k with
    | zero =>
      intro z hz
      rw [pow_zero, AlgEquiv.one_apply, sub_self, map_zero]
      exact hpos z hz
    | succ k ih =>
      intro z hz
      have hw : V.valuation ((ρ ^ k) z) = V.valuation z := by
        have h1 : (ρ ^ k) z = ((ρ ^ k) z - z) + z := by ring
        rw [h1, Valuation.map_add_eq_of_lt_right _ (ih z hz)]
      have hw0 : (ρ ^ k) z ≠ 0 := fun h => by rw [h, map_zero] at hw; exact (hpos z hz).ne hw
      have h2 : (ρ ^ (k + 1)) z - z = (ρ ((ρ ^ k) z) - (ρ ^ k) z) + ((ρ ^ k) z - z) := by
        rw [pow_succ', AlgEquiv.mul_apply]
        ring
      rw [h2]
      refine lt_of_le_of_lt (V.valuation.map_add _ _) (max_lt ?_ (ih z hz))
      rw [← hw]
      exact hstep _ hw0
  apply AlgEquiv.ext
  intro y
  rw [AlgEquiv.one_apply]
  by_contra hne
  have hx : ρ y - y ≠ 0 := sub_ne_zero.2 hne
  set x := ρ y - y with hx_def
  let N0 := Nat.card (M ≃ₐ[adjoinRange C t] M)
  have hN0 : 0 < N0 := Nat.card_pos
  have htel : ∑ k ∈ Finset.range N0, (ρ ^ k) x = 0 := by
    have h1 : ∀ k, (ρ ^ k) x = (ρ ^ (k + 1)) y - (ρ ^ k) y := by
      intro k
      rw [hx_def, map_sub, pow_succ, AlgEquiv.mul_apply]
    simp_rw [h1]
    rw [Finset.sum_range_sub (fun k => (ρ ^ k) y), pow_card_eq_one', pow_zero, sub_self]
  have h3 : (N0 : M) * x = ∑ k ∈ Finset.range N0, (x - (ρ ^ k) x) := by
    rw [Finset.sum_sub_distrib, htel, sub_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h4 : V.valuation ((N0 : M) * x) < V.valuation x := by
    rw [h3]
    apply Valuation.map_sum_lt _ (hpos x hx).ne'
    intro k _
    rw [Valuation.map_sub_swap]
    exact hiter k x hx
  rw [map_mul, valuation_natCast_eq_one vC hn hV N0 hN0, one_mul] at h4
  exact lt_irrefl _ h4

theorem exists_finset_isIntegral_iff_mem_span_of_galois (hC : IsAlgClosed C) (hn : ∀ m : ℕ, 0 < m → vC (m : C) = 1) (ht : AlgebraicIndependent C t)
    [FiniteDimensional (adjoinRange C t) M] (hfix : ∀ z : M, (∀ σ : M ≃ₐ[adjoinRange C t] M, σ z = z) → z ∈ adjoinRange C t) :
    ∃ b : Finset M, ∀ x : M, IsIntegral (gaussRing vC t) x ↔ x ∈ Submodule.span (gaussRing vC t) (b : Set M) := by
  classical
  obtain ⟨V, hV⟩ := _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.NoDefectGalois.exists_valuationSubring_dominates vC ht
  let B := _root_.integralClosure (gaussSubring vC t) M
  let κ := IsLocalRing.ResidueField V
  let G := M ≃ₐ[adjoinRange C t] M
  have : Fintype G := Fintype.ofFinite G
  have hσV : ∀ (σ : G) {z : M}, IsIntegral (gaussSubring vC t) z → σ z ∈ V := fun σ _ hz =>
    mem_valuationSubring_of_isIntegral _ V hV.1 (isIntegral_algEquiv_apply vC σ hz)
  let χ : G → (B →* κ) := fun σ =>
    { toFun := fun b => IsLocalRing.residue V ⟨σ (b : M), hσV σ b.2⟩
      map_one' := by
        have h1 : (⟨σ ((1 : B) : M), hσV σ (1 : B).2⟩ : V) = 1 := Subtype.ext (by simp)
        simp only [h1, map_one]
      map_mul' := fun b c => by
        have h1 : (⟨σ ((b * c : B) : M), hσV σ (b * c).2⟩ : V) =
            ⟨σ (b : M), hσV σ b.2⟩ * ⟨σ (c : M), hσV σ c.2⟩ := Subtype.ext (by simp)
        simp only [h1, map_mul] }
  have hχinj : Function.Injective χ := by
    intro σ τ h
    have hρ : ∀ b, IsIntegral (gaussSubring vC t) b → V.valuation ((τ.symm.trans σ) b - b) < 1 := by
      intro b hb
      let b' : B := ⟨τ.symm b, isIntegral_algEquiv_apply vC τ.symm hb⟩
      have h1 := DFunLike.congr_fun h b'
      have h2 : IsLocalRing.residue V (⟨σ (τ.symm b), hσV σ b'.2⟩ - ⟨τ (τ.symm b), hσV τ b'.2⟩) = 0 := by
        rw [map_sub, sub_eq_zero]
        exact h1
      rw [IsLocalRing.residue_eq_zero_iff, V.valuation_lt_one_iff] at h2
      have h5 : τ (τ.symm b) = b := τ.apply_symm_apply b
      simp only [AddSubgroupClass.coe_sub] at h2
      rw [h5] at h2
      exact h2
    have h3 := algEquiv_eq_one_of_valuation_sub_lt_one vC hC hn ht hV _ hρ
    apply AlgEquiv.ext
    intro x
    have h4 := DFunLike.congr_fun h3 (τ x)
    have h5 : τ.symm (τ x) = x := τ.symm_apply_apply x
    simp only [AlgEquiv.trans_apply, h5] at h4
    exact h4
  have hli : LinearIndependent κ (fun σ : G => ((χ σ : B →* κ) : B → κ)) :=
    (linearIndependent_monoidHom B κ).comp χ hχinj
  obtain ⟨y, hy⟩ := Desingularization.SemistableModelConstruction.ToricModels.Nondegeneracy.exists_det_ne_zero_of_linearIndependent _ hli
  let A : Matrix G G V := Matrix.of fun σ τ => ⟨σ (y τ : M), hσV σ (y τ).2⟩
  have hAu : IsUnit A.det := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, RingHom.map_det]
    exact hy
  let AM : Matrix G G M := Matrix.of fun σ τ => σ (y τ : M)
  have hAM : AM = (V.subtype : V →+* M).mapMatrix A := rfl
  have hdetM : AM.det ≠ 0 := by
    rw [hAM, ← RingHom.map_det]
    intro h0
    have h1 : A.det = 0 := Subtype.ext h0
    rw [h1] at hAu
    exact not_isUnit_zero hAu
  refine ⟨Finset.univ.image (fun τ => (y τ : M)), fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · let r : G → V := fun σ => ⟨σ x, hσV σ hx⟩
    let a : G → V := (hAu.unit⁻¹ : Vˣ) • A.cramer r
    have hAa : A.mulVec a = r := by
      rw [Matrix.mulVec_smul, Matrix.mulVec_cramer, Units.smul_def, smul_smul, IsUnit.val_inv_mul, one_smul]
    let aM : G → M := fun τ => (a τ : M)
    have hAaM : ∀ σ : G, ∑ τ, σ (y τ : M) * aM τ = σ x := by
      intro σ
      have h1 := congrArg Subtype.val (congr_fun hAa σ)
      simpa [Matrix.mulVec, dotProduct, A, aM, r] using h1
    have hinv : ∀ ρ : G, ∀ τ, ρ (aM τ) = aM τ := by
      intro ρ
      have h1 : (fun τ => ρ (aM τ)) - aM = 0 := by
        apply Matrix.eq_zero_of_mulVec_eq_zero hdetM
        funext σ
        have h2 : ∑ τ, σ (y τ : M) * ρ (aM τ) = σ x := by
          have h3 := hAaM (ρ⁻¹ * σ)
          have h4 := congrArg ρ h3
          have hρσ : ∀ z, ρ ((ρ⁻¹ * σ) z) = σ z := fun z => by
            rw [AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply]
          rw [map_sum] at h4
          simp only [map_mul, hρσ] at h4
          exact h4
        simp only [Matrix.mulVec, dotProduct, AM, Matrix.of_apply, Pi.sub_apply, mul_sub,
          Finset.sum_sub_distrib, Pi.zero_apply]
        rw [h2, hAaM σ, sub_self]
      intro τ
      exact sub_eq_zero.1 (congr_fun h1 τ)
    have haO : ∀ τ, aM τ ∈ gaussSubring vC t := by
      intro τ
      have hF := hfix _ (fun ρ => hinv ρ τ)
      obtain ⟨c, u, hu, hcu⟩ := exists_eq_algebraMap_mul_unit_of_mem vC ht hF
      have h1 : V.valuation (aM τ) ≤ 1 := (V.valuation_le_one_iff _).2 (a τ).2
      rw [hcu, map_mul, valuation_eq_one_of_isUnitIn hV hu, mul_one, valuation_algebraMap_le_one_iff vC ht hV] at h1
      rw [hcu]
      exact (gaussSubring vC t).mul_mem (algebraMap_mem_gaussRing_of_valuation_le_one vC c h1) hu.1
    have hx1 : x = ∑ τ, (⟨aM τ, haO τ⟩ : gaussRing vC t) • (y τ : M) := by
      have h1 := hAaM 1
      simp only [show ∀ z : M, (1 : G) z = z from fun _ => rfl] at h1
      rw [← h1]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [Subalgebra.smul_def, smul_eq_mul, mul_comm]
    rw [hx1]
    refine Submodule.sum_mem _ fun τ _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    simp
  · have hle : Submodule.span (gaussRing vC t) (↑(Finset.univ.image (fun τ => (y τ : M))) : Set M) ≤
        (_root_.integralClosure (gaussRing vC t) M).toSubmodule := by
      rw [Submodule.span_le]
      intro z hz
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hz
      obtain ⟨τ, rfl⟩ := hz
      exact (y τ).2
    exact hle hx

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.NoDefectGalois
