import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolytopeMonoidSaturation.PolytopeMonoidFaceQuotient
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} {r m : ℕ}

theorem valuation_mul_prod_zpow_add (t : Fin m → Fin r → kˣ) (s : Fin m) (q q' : k × (Fin r → ℤ)) :
    vk (q.1 * q'.1 * ((∏ i, t s i ^ (q.2 + q'.2) i : kˣ) : k)) = vk (q.1 * ((∏ i, t s i ^ q.2 i : kˣ) : k)) * vk (q'.1 * ((∏ i, t s i ^ q'.2 i : kˣ) : k)) := by
  rw [mul_mul_prod_zpow_add, map_mul]

theorem valuation_pow_mul_prod_zpow_nsmul (t : Fin m → Fin r → kˣ) (s : Fin m) (q : k × (Fin r → ℤ)) (M : ℕ) :
    vk (q.1 ^ M * ((∏ i, t s i ^ (M • q.2) i : kˣ) : k)) = vk (q.1 * ((∏ i, t s i ^ q.2 i : kˣ) : k)) ^ M := by
  rw [prod_zpow_nsmul, Units.val_pow_eq_pow_val, ← mul_pow, map_pow]

end

theorem face_cut_out_by_vertices : FaceCutOutByVertices.{u} := by
  intro k _ vk _ r m t F hm hface
  classical
  obtain ⟨hFQ, h1, hmul, hconst⟩ := hface
  have hFm : ∀ f ∈ F, f ∈ polytopeMonoid vk t := fun f hf => (hFQ hf).1
  have hF0 : ∀ f ∈ F, f.1 ≠ 0 := fun f hf => (hFQ hf).2
  have hFmul : ∀ f ∈ F, ∀ g ∈ F, ((f.1 * g.1, f.2 + g.2) : k × (Fin r → ℤ)) ∈ F := fun f hf g hg =>
    (hmul f (hFm f hf) g (hFm g hg) (hF0 f hf) (hF0 g hg)).2 ⟨hf, hg⟩
  have hFpow : ∀ f ∈ F, ∀ M : ℕ, ((f.1 ^ M, M • f.2) : k × (Fin r → ℤ)) ∈ F := by
    intro f hf M
    induction M with
    | zero => simpa using h1
    | succ M ih =>
      have h2 := hFmul _ ih f hf
      rwa [← pow_succ, ← succ_nsmul] at h2
  let I : Finset (Fin m) := Finset.univ.filter fun s => ∀ f ∈ F, vk (f.1 * ((∏ i, t s i ^ f.2 i : kˣ) : k)) = 1
  have hI : ∀ s, s ∈ I ↔ ∀ f ∈ F, vk (f.1 * ((∏ i, t s i ^ f.2 i : kˣ) : k)) = 1 := fun s => by simp [I]
  have hJ : ∀ J : Finset (Fin m), ∃ f ∈ F, ∀ s ∈ J, s ∉ I → vk (f.1 * ((∏ i, t s i ^ f.2 i : kˣ) : k)) < 1 := by
    intro J
    induction J using Finset.induction_on with
    | empty => exact ⟨_, h1, fun s hs => absurd hs (Finset.notMem_empty s)⟩
    | insert s0 J _ ih =>
      obtain ⟨f, hf, hfJ⟩ := ih
      by_cases hs0 : s0 ∈ I
      · refine ⟨f, hf, fun s hs hsI => ?_⟩
        rcases Finset.mem_insert.1 hs with rfl | hs
        · exact absurd hs0 hsI
        · exact hfJ s hs hsI
      · have hex : ∃ g ∈ F, vk (g.1 * ((∏ i, t s0 i ^ g.2 i : kˣ) : k)) ≠ 1 := by
          by_contra hno
          exact hs0 ((hI s0).2 fun g hg => by
            by_contra hne; exact hno ⟨g, hg, hne⟩)
        obtain ⟨g, hg, hgne⟩ := hex
        refine ⟨_, hFmul f hf g hg, fun s hs hsI => ?_⟩
        show vk (f.1 * g.1 * ((∏ i, t s i ^ (f.2 + g.2) i : kˣ) : k)) < 1
        rw [valuation_mul_prod_zpow_add]
        rcases Finset.mem_insert.1 hs with rfl | hs
        · exact lt_of_le_of_lt (mul_le_of_le_one_left' (hFm f hf s)) (lt_of_le_of_ne (hFm g hg s) hgne)
        · exact lt_of_le_of_lt (mul_le_of_le_one_right' (hFm g hg s)) (hfJ s hs hsI)
  obtain ⟨fT, hfT, hfTlt⟩ := hJ Finset.univ
  have hL : ∀ q : k × (Fin r → ℤ), (∀ s ∈ I, vk (q.1 * ((∏ i, t s i ^ q.2 i : kˣ) : k)) ≤ 1) →
      ∃ M : ℕ, ((q.1 * fT.1 ^ M, q.2 + M • fT.2) : k × (Fin r → ℤ)) ∈ polytopeMonoid vk t := by
    intro q hq
    set ρ : NNReal := Finset.univ.sup fun s => if s ∈ I then 0 else vk (fT.1 * ((∏ i, t s i ^ fT.2 i : kˣ) : k)) with hρ
    have hρ1 : ρ < 1 := by
      rw [hρ, Finset.sup_lt_iff (by simp)]
      intro s _
      by_cases hs : s ∈ I
      · simp [hs]
      · simpa [hs] using hfTlt s (Finset.mem_univ s) hs
    set B : NNReal := ∑ s, vk (q.1 * ((∏ i, t s i ^ q.2 i : kˣ) : k))
    obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (inv_pos.2 (add_pos_of_nonneg_of_pos (zero_le (a := B)) zero_lt_one)) hρ1
    refine ⟨M, fun s => ?_⟩
    show vk (q.1 * fT.1 ^ M * ((∏ i, t s i ^ (q.2 + M • fT.2) i : kˣ) : k)) ≤ 1
    rw [valuation_mul_prod_zpow_add t s q (fT.1 ^ M, M • fT.2)]
    show vk (q.1 * ((∏ i, t s i ^ q.2 i : kˣ) : k)) * vk (fT.1 ^ M * ((∏ i, t s i ^ (M • fT.2) i : kˣ) : k)) ≤ 1
    rw [valuation_pow_mul_prod_zpow_nsmul]
    by_cases hs : s ∈ I
    · rw [(hI s).1 hs fT hfT, one_pow, mul_one]; exact hq s hs
    · have h2 : vk (fT.1 * ((∏ i, t s i ^ fT.2 i : kˣ) : k)) ≤ ρ := by
        have h3 : (if s ∈ I then 0 else vk (fT.1 * ((∏ i, t s i ^ fT.2 i : kˣ) : k))) ≤ ρ :=
          Finset.le_sup (f := fun s => if s ∈ I then 0 else vk (fT.1 * ((∏ i, t s i ^ fT.2 i : kˣ) : k))) (Finset.mem_univ s)
        rwa [if_neg hs] at h3
      have h4 : vk (q.1 * ((∏ i, t s i ^ q.2 i : kˣ) : k)) ≤ B :=
        Finset.single_le_sum (f := fun s => vk (q.1 * ((∏ i, t s i ^ q.2 i : kˣ) : k))) (fun _ _ => zero_le) (Finset.mem_univ s)
      calc vk (q.1 * ((∏ i, t s i ^ q.2 i : kˣ) : k)) * vk (fT.1 * ((∏ i, t s i ^ fT.2 i : kˣ) : k)) ^ M ≤ (B + 1) * (B + 1)⁻¹ :=
            mul_le_mul' (h4.trans (le_add_of_nonneg_right zero_le_one)) ((pow_le_pow_left' h2 M).trans hM.le)
        _ = 1 := mul_inv_cancel₀ (add_pos_of_nonneg_of_pos (zero_le (a := B)) zero_lt_one).ne'
  refine ⟨I, ?_, ?_, ?_⟩
  · by_contra hne
    have hemp : ∀ s, s ∉ I := fun s hs => hne ⟨s, hs⟩
    have hϖ0 := DiscretelyValuedBaseSubfield.ne (vk := vk)
    obtain ⟨M, hM⟩ := hL ((DiscretelyValuedBaseSubfield.ϖ₀ vk)⁻¹, 0) (fun s hs => absurd hs (hemp s))
    have hz0 : (DiscretelyValuedBaseSubfield.ϖ₀ vk)⁻¹ * fT.1 ^ M ≠ 0 := mul_ne_zero (inv_ne_zero hϖ0) (pow_ne_zero _ (hF0 fT hfT))
    have e : ((DiscretelyValuedBaseSubfield.ϖ₀ vk * ((DiscretelyValuedBaseSubfield.ϖ₀ vk)⁻¹ * fT.1 ^ M), 0 + (0 + M • fT.2)) : k × (Fin r → ℤ)) = (fT.1 ^ M, M • fT.2) := by
      rw [mul_inv_cancel_left₀ hϖ0, zero_add, zero_add]
    have h2 := (hmul (DiscretelyValuedBaseSubfield.ϖ₀ vk, 0) (const_mem_polytopeMonoid (DiscretelyValuedBaseSubfield.lt (vk := vk)).le) _ hM hϖ0 hz0).1 (by
      show ((DiscretelyValuedBaseSubfield.ϖ₀ vk * ((DiscretelyValuedBaseSubfield.ϖ₀ vk)⁻¹ * fT.1 ^ M), 0 + (0 + M • fT.2)) : k × (Fin r → ℤ)) ∈ F
      rw [e]; exact hFpow fT hfT M)
    exact absurd (hconst _ h2.1) (DiscretelyValuedBaseSubfield.lt (vk := vk)).ne
  · intro q hq hq0
    refine ⟨fun hqF s hs => (hI s).1 hs q hqF, fun hq1 => ?_⟩
    obtain ⟨M, hM⟩ := hL (q.1⁻¹, -q.2) (fun s hs => by
      show vk (q.1⁻¹ * ((∏ i, t s i ^ (-q.2) i : kˣ) : k)) ≤ 1
      rw [inv_mul_prod_zpow_neg, map_inv₀, hq1 s hs, inv_one])
    have hz0 : q.1⁻¹ * fT.1 ^ M ≠ 0 := mul_ne_zero (inv_ne_zero hq0) (pow_ne_zero _ (hF0 fT hfT))
    have e : ((q.1 * (q.1⁻¹ * fT.1 ^ M), q.2 + (-q.2 + M • fT.2)) : k × (Fin r → ℤ)) = (fT.1 ^ M, M • fT.2) := by
      rw [mul_inv_cancel_left₀ hq0, add_neg_cancel_left]
    exact ((hmul q hq _ hM hq0 hz0).1 (by
      show ((q.1 * (q.1⁻¹ * fT.1 ^ M), q.2 + (-q.2 + M • fT.2)) : k × (Fin r → ℤ)) ∈ F
      rw [e]; exact hFpow fT hfT M)).1
  · intro q
    constructor
    · intro hq
      obtain ⟨M, hM⟩ := hL q hq
      exact ⟨_, hFpow fT hfT M, hM⟩
    · rintro ⟨f, hf, hqf⟩ s hs
      have h2 : vk (q.1 * f.1 * ((∏ i, t s i ^ (q.2 + f.2) i : kˣ) : k)) ≤ 1 := hqf s
      rw [valuation_mul_prod_zpow_add, (hI s).1 hs f hf, mul_one] at h2
      exact h2

end Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids
