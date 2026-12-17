import Desingularization.SemistableReduction.ResidueCharP.IntegralClosureFiniteness.Defectless.CenterInIntegralClosure

namespace Desingularization.SemistableReduction.LevelIdeals.GaussRingFiniteness.GaussValuation

variable {K : Type*} [Field K]

theorem exists_finset_isIntegral_iff_mem_span {O : Subring K} [IsLocalRing O] {N : ℕ} (hN : HasUnitLinearRelation O N)
    (hG : ∀ V : ValuationSubring K, Dominates O V → ∃ G : Finset K, (∀ g ∈ G, g ∈ V) ∧
      ∀ x ∈ V, ∃ a ∈ Subring.closure ((O : Set K) ∪ ↑G), ∃ b ∈ Subring.closure ((O : Set K) ∪ ↑G),
        V.valuation b = 1 ∧ x = a / b) :
    ∃ b : Finset K, ∀ x : K, IsIntegral O x ↔ x ∈ Submodule.span O (b : Set K) := by
  classical
  have hfin := finite_setOf_dominates hN
  choose! G hGV hGx using hG
  have hden : ∀ V, Dominates O V → ∀ g ∈ G V, ∃ β, IsIntegral O β ∧ IsIntegral O (g * β) ∧ V.valuation β = 1 :=
    fun V hV g hg => exists_isIntegral_denominator_of_mem hN hV (hGV V hV g hg)
  choose! β hβ1 hβ2 hβ3 using hden
  let T : Set K := ⋃ V ∈ {V : ValuationSubring K | Dominates O V}, ⋃ g ∈ (G V : Set K), {β V g, g * β V g}
  have hTfin : T.Finite := hfin.biUnion (fun V _ => (G V).finite_toSet.biUnion (fun g _ => Set.toFinite _))
  have hT1 : ∀ V, Dominates O V → ∀ g ∈ G V, β V g ∈ T ∧ g * β V g ∈ T := by
    intro V hV g hg
    constructor
    · exact Set.mem_biUnion (show V ∈ {V : ValuationSubring K | Dominates O V} from hV)
        (Set.mem_biUnion (show g ∈ (G V : Set K) from hg) (Set.mem_insert _ _))
    · exact Set.mem_biUnion (show V ∈ {V : ValuationSubring K | Dominates O V} from hV)
        (Set.mem_biUnion (show g ∈ (G V : Set K) from hg) (Set.mem_insert_of_mem _ rfl))
  have hTint : ∀ y ∈ T, IsIntegral O y := by
    intro y hy
    obtain ⟨V, hV, hy⟩ := Set.mem_iUnion₂.mp hy
    obtain ⟨g, hg, hy⟩ := Set.mem_iUnion₂.mp hy
    rcases hy with rfl | hy
    · exact hβ1 V hV g hg
    · rw [Set.mem_singleton_iff.mp hy]; exact hβ2 V hV g hg
  obtain ⟨B', hB'⟩ : ∃ B', B' = Algebra.adjoin O T := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ := fg_adjoin_of_finite hTfin hTint
  refine ⟨b, fun x => ?_⟩
  rw [hb, Subalgebra.mem_toSubmodule, ← hB']
  constructor
  swap
  · intro hx
    rw [hB'] at hx
    exact (Algebra.adjoin_le (S := integralClosure O K) hTint) hx
  intro hx
  have : Algebra.IsIntegral O B' := by rw [hB']; exact Algebra.IsIntegral.adjoin hTint
  have hGensMemAdjoin : ∀ y ∈ T, y ∈ B' := fun y hy => by rw [hB']; exact Algebra.subset_adjoin hy
  let I : Ideal B' :=
    { carrier := {s | (s : K) * x ∈ B'}
      add_mem' := fun {a b} ha hb => by
        show ((a + b : B') : K) * x ∈ B'
        rw [AddMemClass.coe_add, add_mul]; exact B'.add_mem ha hb
      zero_mem' := by
        show ((0 : B') : K) * x ∈ B'
        rw [ZeroMemClass.coe_zero, zero_mul]; exact B'.zero_mem
      smul_mem' := fun c s hs => by
        show ((c * s : B') : K) * x ∈ B'
        rw [MulMemClass.coe_mul, mul_assoc]; exact B'.mul_mem c.2 hs }
  by_cases hI : I = ⊤
  · have h0 : (1 : B') ∈ I := hI ▸ Submodule.mem_top
    have h1 : ((1 : B') : K) * x ∈ B' := h0
    rwa [OneMemClass.coe_one, one_mul] at h1
  exfalso
  obtain ⟨M, hM, hIM⟩ := I.exists_le_maximal hI
  let φ : B'.toSubring →+* B' := (B'.toSubring.subtype).codRestrict B' (fun y => y.2)
  have hM' : Ideal.comap φ M ≠ ⊤ := Ideal.comap_ne_top φ hM.ne_top
  obtain ⟨V, hAV, hMV⟩ := Ideal.image_subset_nonunits_valuationSubring (Ideal.comap φ M) hM'
  have hMlt : ∀ s : B', s ∈ M → V.valuation (s : K) < 1 := by
    intro s hs
    have h0 : (s : K) ∈ V.nonunits := hMV ⟨⟨s.1, s.2⟩, (show φ ⟨s.1, s.2⟩ ∈ M from hs), rfl⟩
    exact V.mem_nonunits_iff.mp h0
  have hOB : ∀ a ∈ O, a ∈ B' := fun a ha => B'.algebraMap_mem ⟨a, ha⟩
  have hV : Dominates O V := by
    refine ⟨fun a ha => hAV (hOB a ha), fun a ha hinv => ?_⟩
    have hcm : (M.comap (algebraMap O B')).IsMaximal := Ideal.isMaximal_under_of_isIntegral_of_isMaximal M
    have heq := IsLocalRing.eq_maximalIdeal hcm
    have hnu : (⟨a, ha⟩ : O) ∈ IsLocalRing.maximalIdeal O := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      obtain ⟨c, hc⟩ := hu.exists_right_inv
      apply hinv
      have h2 : a * (c : K) = 1 := congrArg Subtype.val hc
      have h3 : (c : K) = a⁻¹ := eq_inv_of_mul_eq_one_right h2
      rw [← h3]; exact c.2
    rw [← heq] at hnu
    exact hMlt _ hnu
  have hxV : x ∈ V := mem_valuationSubring_of_isIntegral O V hV.1 hx
  obtain ⟨p, hp, q, hq, hνq, hxpq⟩ := hGx V hV x hxV
  have hloc : ∀ y ∈ Subring.closure ((O : Set K) ∪ ↑(G V)), ∃ s ∈ B', V.valuation s = 1 ∧ y * s ∈ B' := by
    intro y hy
    induction hy using Subring.closure_induction with
    | mem y hy =>
      rcases hy with hy | hy
      · exact ⟨1, B'.one_mem, map_one _, by rw [mul_one]; exact hOB y hy⟩
      · exact ⟨β V y, hGensMemAdjoin _ (hT1 V hV y hy).1, hβ3 V hV y hy, hGensMemAdjoin _ (hT1 V hV y hy).2⟩
    | zero => exact ⟨1, B'.one_mem, map_one _, by rw [zero_mul]; exact B'.zero_mem⟩
    | one => exact ⟨1, B'.one_mem, map_one _, by rw [one_mul]; exact B'.one_mem⟩
    | add y z _ _ hy hz =>
      obtain ⟨s, hs, hνs, hys⟩ := hy
      obtain ⟨r, hr, hνr, hzr⟩ := hz
      refine ⟨s * r, B'.mul_mem hs hr, by rw [map_mul, hνs, hνr, one_mul], ?_⟩
      have h0 : (y + z) * (s * r) = (y * s) * r + (z * r) * s := by ring
      rw [h0]; exact B'.add_mem (B'.mul_mem hys hr) (B'.mul_mem hzr hs)
    | neg y _ hy =>
      obtain ⟨s, hs, hνs, hys⟩ := hy
      exact ⟨s, hs, hνs, by rw [neg_mul]; exact B'.neg_mem hys⟩
    | mul y z _ _ hy hz =>
      obtain ⟨s, hs, hνs, hys⟩ := hy
      obtain ⟨r, hr, hνr, hzr⟩ := hz
      refine ⟨s * r, B'.mul_mem hs hr, by rw [map_mul, hνs, hνr, one_mul], ?_⟩
      have h0 : (y * z) * (s * r) = (y * s) * (z * r) := by ring
      rw [h0]; exact B'.mul_mem hys hzr
  obtain ⟨s, hs, hνs, hps⟩ := hloc p hp
  obtain ⟨r, hr, hνr, hqr⟩ := hloc q hq
  have hq0 : q ≠ 0 := by
    rintro rfl
    simp at hνq
  have hσ : (q * r) * s * x ∈ B' := by
    have h0 : (q * r) * s * x = (p * s) * r := by rw [hxpq]; field_simp
    rw [h0]; exact B'.mul_mem hps hr
  have hσI : (⟨(q * r) * s, B'.mul_mem hqr hs⟩ : B') ∈ I := hσ
  have h9 := hMlt _ (hIM hσI)
  simp only [map_mul, hνq, hνr, hνs, mul_one] at h9
  exact lt_irrefl _ h9

end Desingularization.SemistableReduction.LevelIdeals.GaussRingFiniteness.GaussValuation
