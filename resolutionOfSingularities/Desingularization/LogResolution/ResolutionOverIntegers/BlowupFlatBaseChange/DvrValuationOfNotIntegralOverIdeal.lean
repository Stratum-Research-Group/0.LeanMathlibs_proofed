import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.DvrValuationExistence
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.IntegralEquationIdeal

namespace Desingularization.LogResolution.ExistenceOfResolution.IntegralOverIdealValuation

variable {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]

theorem exists_dvr_valuation_lt_of_not_isIntegralOverIdeal (I : Ideal R) (h : R) (hh : h ≠ 0) (hni : ¬ IsIntegralOverIdeal I h)
    (𝔟 : Ideal R) (h𝔟 : ∀ b ∈ 𝔟, IsUnit (1 - b)) (hne : I ≠ ⊥ ∨ 𝔟 ≠ ⊥) :
    ∃ V : ValuationSubring (FractionRing R), IsDiscreteValuationRing V ∧
      (∀ r : R, algebraMap R (FractionRing R) r ∈ V) ∧
      (∀ b ∈ 𝔟, V.valuation (algebraMap R (FractionRing R) b) < 1) ∧
      ∀ a ∈ I, V.valuation (algebraMap R (FractionRing R) a) <
        V.valuation (algebraMap R (FractionRing R) h) := by
  classical
  set φ := algebraMap R (FractionRing R) with hφdef
  have hφ : Function.Injective φ := IsFractionRing.injective R _
  have hh' : φ h ≠ 0 := fun e => hh (hφ (by rw [e, map_zero]))
  obtain ⟨G, hG⟩ := (IsNoetherian.noetherian I : I.FG)
  let S : Subalgebra R (FractionRing R) :=
    Algebra.adjoin R (↑(G.image fun a => φ a / φ h) : Set (FractionRing R))
  have hft : Algebra.FiniteType R S :=
    (Subalgebra.fg_iff_finiteType _).mp (Subalgebra.fg_adjoin_finset _)
  have hnoeth : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing R S
  let T : Subring (FractionRing R) := S.toSubring
  have hTn : IsNoetherianRing T := hnoeth
  let ι : R →+* T := φ.codRestrict T (fun r => S.algebraMap_mem r)
  have hι : ∀ r, ((ι r : T) : FractionRing R) = φ r := fun r => rfl
  have hgen : ∀ a ∈ G, φ a / φ h ∈ T := fun a ha =>
    Algebra.subset_adjoin (by simp only [Finset.coe_image]; exact ⟨a, ha, rfl⟩)
  have hGI : ∀ a ∈ G, a ∈ I := fun a ha => hG ▸ Submodule.subset_span ha
  let gens : Set T := {t | ∃ a ∈ G, (t : FractionRing R) = φ a / φ h}
  let 𝔞₁ : Ideal T := Ideal.span gens
  let 𝔞 : Ideal T := 𝔞₁ ⊔ 𝔟.map ι
  let J : Ideal R := I ⊔ Ideal.span {h}
  have hhJ : h ∈ J := Ideal.mem_sup_right (Ideal.mem_span_singleton_self h)
  have hP : ∀ x ∈ S, ∃ d : ℕ, ∃ r ∈ J ^ d, φ r = x * φ h ^ d := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx
      obtain ⟨a, ha, rfl⟩ := hx
      refine ⟨1, a, ?_, ?_⟩
      · rw [pow_one]; exact Ideal.mem_sup_left (hGI a ha)
      · rw [pow_one, div_mul_cancel₀ _ hh']
    | algebraMap r => exact ⟨0, r, by simp, by simp [φ]⟩
    | add x y _ _ hx hy =>
      obtain ⟨d1, r1, hr1, e1⟩ := hx
      obtain ⟨d2, r2, hr2, e2⟩ := hy
      refine ⟨d1 + d2, r1 * h ^ d2 + r2 * h ^ d1, Ideal.add_mem _ ?_ ?_, ?_⟩
      · rw [pow_add]; exact Ideal.mul_mem_mul hr1 (Ideal.pow_mem_pow hhJ d2)
      · rw [add_comm d1 d2, pow_add]; exact Ideal.mul_mem_mul hr2 (Ideal.pow_mem_pow hhJ d1)
      · simp only [map_add, map_mul, map_pow, e1, e2]; ring
    | mul x y _ _ hx hy =>
      obtain ⟨d1, r1, hr1, e1⟩ := hx
      obtain ⟨d2, r2, hr2, e2⟩ := hy
      refine ⟨d1 + d2, r1 * r2, ?_, ?_⟩
      · rw [pow_add]; exact Ideal.mul_mem_mul hr1 hr2
      · simp only [map_mul, e1, e2]; ring
  have hQ : ∀ t ∈ 𝔞₁, ∃ d : ℕ, ∃ r ∈ I * J ^ d,
      φ r = (t : FractionRing R) * φ h ^ (d + 1) := by
    intro t ht
    induction ht using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, hxa⟩ := hx
      refine ⟨0, a, ?_, ?_⟩
      · rw [pow_zero, Ideal.one_eq_top, Ideal.mul_top]; exact hGI a ha
      · rw [hxa, zero_add, pow_one, div_mul_cancel₀ _ hh']
    | zero => exact ⟨0, 0, Ideal.zero_mem _, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨d1, r1, hr1, e1⟩ := hx
      obtain ⟨d2, r2, hr2, e2⟩ := hy
      refine ⟨d1 + d2, r1 * h ^ d2 + r2 * h ^ d1, Ideal.add_mem _ ?_ ?_, ?_⟩
      · rw [pow_add, ← mul_assoc]; exact Ideal.mul_mem_mul hr1 (Ideal.pow_mem_pow hhJ d2)
      · rw [add_comm d1 d2, pow_add, ← mul_assoc]
        exact Ideal.mul_mem_mul hr2 (Ideal.pow_mem_pow hhJ d1)
      · simp only [map_add, map_mul, map_pow, e1, e2, Subring.coe_add]; ring
    | smul s x _ hx =>
      obtain ⟨d2, r2, hr2, e2⟩ := hx
      obtain ⟨d1, r1, hr1, e1⟩ := hP s s.2
      refine ⟨d1 + d2, r1 * r2, ?_, ?_⟩
      · have h3 : r2 * r1 ∈ I * J ^ d2 * J ^ d1 := Ideal.mul_mem_mul hr2 hr1
        rw [mul_assoc, ← pow_add, add_comm d2 d1] at h3
        rw [mul_comm r1 r2]; exact h3
      · simp only [smul_eq_mul, Subring.coe_mul, map_mul, e1, e2]; ring
  have hF : ∀ x ∈ S, ∃ r : R, ∃ a ∈ 𝔞₁, x = φ r + (a : FractionRing R) := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx
      obtain ⟨a, ha, rfl⟩ := hx
      exact ⟨0, ⟨_, hgen a ha⟩, Ideal.subset_span ⟨a, ha, rfl⟩, by simp⟩
    | algebraMap r => exact ⟨r, 0, Ideal.zero_mem _, by simp [φ]⟩
    | add x y _ _ hx hy =>
      obtain ⟨r1, a1, ha1, e1⟩ := hx
      obtain ⟨r2, a2, ha2, e2⟩ := hy
      refine ⟨r1 + r2, a1 + a2, Ideal.add_mem _ ha1 ha2, ?_⟩
      rw [e1, e2, map_add, Subring.coe_add]; ring
    | mul x y _ hy' hx hy =>
      obtain ⟨r1, a1, ha1, e1⟩ := hx
      obtain ⟨r2, a2, ha2, e2⟩ := hy
      refine ⟨r1 * r2, ι r1 * a2 + a1 * ⟨y, hy'⟩,
        Ideal.add_mem _ (Ideal.mul_mem_left _ _ ha2) (Ideal.mul_mem_right _ _ ha1), ?_⟩
      rw [Subring.coe_add, Subring.coe_mul, Subring.coe_mul, hι, map_mul, e1]
      change (φ r1 + (a1 : FractionRing R)) * y =
        φ r1 * φ r2 + (φ r1 * (a2 : FractionRing R) + (a1 : FractionRing R) * y)
      rw [e2]; ring
  have hB : ∀ y ∈ 𝔟.map ι, ∃ b ∈ 𝔟, ∃ a ∈ 𝔞₁, (y : FractionRing R) = φ b + (a : FractionRing R) := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨b, hb, rfl⟩ := hx
      exact ⟨b, hb, 0, Ideal.zero_mem _, by simp [hι]⟩
    | zero => exact ⟨0, Ideal.zero_mem _, 0, Ideal.zero_mem _, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨b1, hb1, a1, ha1, e1⟩ := hx
      obtain ⟨b2, hb2, a2, ha2, e2⟩ := hy
      refine ⟨b1 + b2, Ideal.add_mem _ hb1 hb2, a1 + a2, Ideal.add_mem _ ha1 ha2, ?_⟩
      rw [Subring.coe_add, e1, e2, map_add, Subring.coe_add]; ring
    | smul t x _ hx =>
      obtain ⟨b, hb, a, ha, e⟩ := hx
      obtain ⟨r, a0, ha0, e0⟩ := hF t t.2
      refine ⟨r * b, Ideal.mul_mem_left _ r hb, ι r * a + a0 * x,
        Ideal.add_mem _ (Ideal.mul_mem_left _ _ ha) (Ideal.mul_mem_right _ _ ha0), ?_⟩
      rw [smul_eq_mul, Subring.coe_mul, Subring.coe_add, Subring.coe_mul, Subring.coe_mul, hι,
        map_mul, e0, e]
      ring
  have hprop : 𝔞 ≠ ⊤ := by
    intro htop
    have h1 : (1 : T) ∈ 𝔞 := htop ▸ Submodule.mem_top
    obtain ⟨y1, hy1, y2, hy2, hsum⟩ := Submodule.mem_sup.mp h1
    obtain ⟨b, hb, a, ha, hba⟩ := hB y2 hy2
    have hsum' : (y1 : FractionRing R) + (y2 : FractionRing R) = 1 := congrArg Subtype.val hsum
    have hmem : ι (1 - b) ∈ 𝔞₁ := by
      have he : ι (1 - b) = y1 + a := Subtype.ext (by
        rw [hι, map_sub, map_one, Subring.coe_add, ← hsum', hba]; ring)
      rw [he]; exact Ideal.add_mem _ hy1 ha
    obtain ⟨u, hu⟩ := h𝔟 b hb
    have h1mem : (1 : T) ∈ 𝔞₁ := by
      have he : (1 : T) = ι (↑u⁻¹ : R) * ι (1 - b) := by
        rw [← map_mul, ← hu, Units.inv_mul, map_one]
      rw [he]; exact Ideal.mul_mem_left _ _ hmem
    obtain ⟨d, r, hr, e⟩ := hQ 1 h1mem
    have hr' : r = h ^ (d + 1) := hφ (by rw [e, map_pow]; simp)
    exact hni (isIntegralOverIdeal_of_pow_succ_mem_mul_pow I h d (hr' ▸ hr))
  have hnz : 𝔞 ≠ ⊥ := by
    rcases hne with hI | hb
    · obtain ⟨a, haG, ha0⟩ : ∃ a ∈ G, a ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hI
        rw [← hG, Submodule.span_eq_bot]
        exact hall
      intro hbot
      have hmem : (⟨φ a / φ h, hgen a haG⟩ : T) ∈ 𝔞 :=
        Ideal.mem_sup_left (Ideal.subset_span ⟨a, haG, rfl⟩)
      rw [hbot, Ideal.mem_bot] at hmem
      have h2 : φ a / φ h = 0 := congrArg Subtype.val hmem
      rw [div_eq_zero_iff] at h2
      rcases h2 with h2 | h2
      · exact ha0 (hφ (by rw [h2, map_zero]))
      · exact hh' h2
    · obtain ⟨b, hb𝔟, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
      intro hbot
      have hmem : ι b ∈ 𝔞 := Ideal.mem_sup_right (Ideal.mem_map_of_mem ι hb𝔟)
      rw [hbot, Ideal.mem_bot] at hmem
      have h2 : φ b = 0 := by rw [← hι, hmem]; rfl
      exact hb0 (hφ (by rw [h2, map_zero]))
  have hfracT : ∀ z : FractionRing R, ∃ a b : T, b ≠ 0 ∧ z * b = a := by
    intro z
    obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := R) z
    have hb' : φ b ≠ 0 := fun e => nonZeroDivisors.ne_zero hb (hφ (by rw [e, map_zero]))
    refine ⟨ι a, ι b, fun e => hb' (by rw [← hι, e]; rfl), ?_⟩
    rw [hι, hι, ← hab, div_mul_cancel₀ _ hb']
  obtain ⟨V, hdvr, hTV, hV⟩ := exists_dvr_valuation_lt_one_of_ne_bot_ne_top T hfracT 𝔞 hnz hprop
  have hvh : 0 < V.valuation (φ h) := by rw [zero_lt_iff, Valuation.ne_zero_iff]; exact hh'
  refine ⟨V, hdvr, fun r => hTV (ι r),
    fun b hb => hV _ (Ideal.mem_sup_right (Ideal.mem_map_of_mem ι hb)), ?_⟩
  have hG' : ∀ a ∈ G, V.valuation (φ a) < V.valuation (φ h) := by
    intro a ha
    have h2 := hV ⟨φ a / φ h, hgen a ha⟩ (Ideal.mem_sup_left (Ideal.subset_span ⟨a, ha, rfl⟩))
    change V.valuation (φ a / φ h) < 1 at h2
    rwa [map_div₀, div_lt_one₀ hvh] at h2
  intro a ha
  rw [← hG] at ha
  induction ha using Submodule.span_induction with
  | mem x hx => exact hG' x hx
  | zero => rw [map_zero, map_zero]; exact hvh
  | add x y _ _ hx hy => rw [map_add]; exact V.valuation.map_add_lt hx hy
  | smul r x _ hx =>
    rw [smul_eq_mul, map_mul, map_mul]
    calc V.valuation (φ r) * V.valuation (φ x) ≤ 1 * V.valuation (φ x) :=
          mul_le_mul' ((V.valuation_le_one_iff _).mpr (hTV (ι r))) le_rfl
      _ = V.valuation (φ x) := one_mul _
      _ < V.valuation (φ h) := hx

end Desingularization.LogResolution.ExistenceOfResolution.IntegralOverIdealValuation
