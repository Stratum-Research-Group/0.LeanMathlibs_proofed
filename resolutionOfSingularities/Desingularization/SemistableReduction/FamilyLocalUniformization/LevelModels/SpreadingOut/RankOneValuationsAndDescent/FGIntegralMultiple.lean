import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.SpreadingOut.RankOneValuationsAndDescent.CurveValuation
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.RootsModuloPrime
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.AlgebraicOverUniformizer
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.LocalizationAtNonUnits
open scoped NNReal
open Polynomial

universe u
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings

section
variable {kk : Type u} [Field kk] [IsAlgClosed kk] {g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk}

theorem exists_fg_mul_eq_of_valuation_le_one (L : Desingularization.SemistableReduction.LevelSubrings.DiscretelyValuedSubfield g) : ∃ N : Subalgebra kk L.E, N.FG ∧ (∀ b ∈ N, L.familyValuation b ≤ 1) ∧ (⟨L.ϖ, L.mem⟩ : L.E) ∈ N ∧
    ∀ y : L.E, L.familyValuation y ≤ 1 → ∃ a ∈ N, ∃ b ∈ N, L.familyValuation b = 1 ∧ y * b = a := by
  classical
  obtain ⟨B, hBfg, hBfr, hB1, hπB, hϖB⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.exists_fg_spansFractionField_valuation_le_one L
  have hBase := Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties kk
  have hK := Desingularization.SemistableReduction.BirationalAlgebra.krullProperty_of_subalgebraSpectrumProperties kk hBase
  obtain ⟨hNch, -⟩ := Desingularization.SemistableReduction.BirationalAlgebra.normalizationFinite kk hBfg hBfr
  set N : Subalgebra kk L.E := Desingularization.LogRegularModels.normalization B with hN
  have hBN : B ≤ N := fun b hb => Algebra.subset_adjoin (isIntegral_algebraMap (R := B) (x := (⟨b, hb⟩ : B)))
  have hN1 : ∀ b ∈ N, L.familyValuation b ≤ 1 := by
    intro b hb
    induction hb using Algebra.adjoin_induction with
    | mem x hx => exact Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.valuation_le_one_of_isIntegral L.familyValuation B hB1 x hx
    | algebraMap c => exact g.valuation_algebraMap_le_one c
    | add x y _ _ hx hy => exact L.familyValuation.map_add_le hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_le_one' hx hy
  let 𝔭 : Ideal N :=
    { carrier := {x | L.familyValuation (x : L.E) < 1}
      add_mem' := fun {a b} ha hb => L.familyValuation.map_add_lt ha hb
      zero_mem' := by show L.familyValuation ((0 : N) : L.E) < 1; simp
      smul_mem' := fun c x hx => by
        show L.familyValuation ((c * x : N) : L.E) < 1
        rw [Subalgebra.coe_mul, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (hN1 _ c.2)) hx }
  have hmem𝔭 : ∀ x : N, x ∈ 𝔭 ↔ L.familyValuation (x : L.E) < 1 := fun x => Iff.rfl
  have h𝔭 : 𝔭.IsPrime := by
    refine ⟨fun h => ?_, fun {x y} hxy => ?_⟩
    · have h1 : (1 : N) ∈ 𝔭 := h ▸ Submodule.mem_top
      rw [hmem𝔭] at h1
      simp at h1
    · by_contra hcon
      push_neg at hcon
      have hx : L.familyValuation (x : L.E) = 1 := le_antisymm (hN1 _ x.2) (not_lt.mp hcon.1)
      have hy : L.familyValuation (y : L.E) = 1 := le_antisymm (hN1 _ y.2) (not_lt.mp hcon.2)
      rw [hmem𝔭, Subalgebra.coe_mul, map_mul, hx, hy, one_mul] at hxy
      exact lt_irrefl _ hxy
  set R : Subalgebra kk L.E := Desingularization.LogRegularModels.localizationAt N 𝔭 with hR
  have hPt : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint R := ⟨N, hNch, 𝔭, h𝔭, rfl⟩
  have hNR : N ≤ R := fun a ha => Algebra.subset_adjoin (Or.inl ha)
  have hfrac : ∀ x ∈ R, ∃ a b : N, L.familyValuation (b : L.E) = 1 ∧ x * b = a := by
    intro x hx
    obtain ⟨a, b, hb, hab⟩ := _root_.Desingularization.SemistableReduction.LevelSubrings.exists_mul_eq_of_mem_localizationAt h𝔭 hx
    exact ⟨a, b, le_antisymm (hN1 _ b.2) (not_lt.mp hb), hab⟩
  have hR1 : ∀ x ∈ R, L.familyValuation x ≤ 1 := by
    intro x hx
    obtain ⟨a, b, hb, hab⟩ := hfrac x hx
    have : L.familyValuation x * L.familyValuation (b : L.E) = L.familyValuation (a : L.E) := by rw [← map_mul, hab]
    rw [hb, mul_one] at this
    rw [this]; exact hN1 _ a.2
  have hRu : ∀ x ∈ R, L.familyValuation x = 1 → x⁻¹ ∈ R := by
    intro x hx h1
    obtain ⟨a, b, hb, hab⟩ := hfrac x hx
    have ha1 : L.familyValuation (a : L.E) = 1 := by rw [← hab, map_mul, h1, hb, one_mul]
    have ha𝔭 : a ∉ 𝔭 := fun h => by rw [hmem𝔭, ha1] at h; exact lt_irrefl _ h
    have hx0 : x ≠ 0 := fun h => by rw [h, map_zero] at h1; exact zero_ne_one h1
    have hb0 : (b : L.E) ≠ 0 := fun h => by rw [h, map_zero] at hb; exact zero_ne_one hb
    have : x⁻¹ = (b : L.E) * (a : L.E)⁻¹ := by rw [← hab, mul_inv, mul_comm x⁻¹, mul_inv_cancel_left₀ hb0]
    rw [this]
    exact mul_mem (hNR b.2) (Algebra.subset_adjoin (Or.inr ⟨a, ha𝔭, rfl⟩))
  have hnon : ∀ x ∈ R, L.familyValuation x < 1 → x ∈ Desingularization.LogRegularModels.nonUnits R := fun x hx h1 => ⟨hx, fun hu => by
    have h2 := hR1 _ hu.2.2
    rw [map_inv₀] at h2
    have h0 : L.familyValuation x ≠ 0 := (Valuation.ne_zero_iff _).mpr hu.2.1
    exact absurd h1 (not_lt.mpr ((inv_le_one₀ (pos_iff_ne_zero.mpr h0)).mp h2))⟩
  set πt : L.E := ⟨g.π, L.le g.π_mem⟩ with hπt
  have hπR : πt ∈ R := hNR (hBN hπB)
  have hπ0 : πt ≠ 0 := fun h => g.π_ne (congrArg Subtype.val h)
  obtain ⟨ξ, ⟨𝔮, h𝔮, rfl⟩, hdvr, hξπ⟩ := hK.ex hPt (hnon πt hπR g.π_lt) hπ0
  have hπ𝔮 : (⟨πt, hπR⟩ : R) ∈ 𝔮 := by
    by_contra h
    exact hξπ ⟨Algebra.subset_adjoin (Or.inl hπR), hπ0, Algebra.subset_adjoin (Or.inr ⟨⟨πt, hπR⟩, h, rfl⟩)⟩
  have h𝔮lt : ∀ x : R, x ∈ 𝔮 → L.familyValuation (x : L.E) < 1 := by
    intro x hx
    refine lt_of_le_of_ne (hR1 _ x.2) fun h1 => h𝔮.ne_top ?_
    have hx0 : (x : L.E) ≠ 0 := fun h => by rw [h, map_zero] at h1; exact zero_ne_one h1
    exact 𝔮.eq_top_of_isUnit_mem hx (isUnit_iff_exists_inv.mpr ⟨⟨_, hRu _ x.2 h1⟩, Subtype.ext (mul_inv_cancel₀ hx0)⟩)
  have h𝔮all : ∀ x : R, L.familyValuation (x : L.E) < 1 → x ∈ 𝔮 := by
    intro x hx
    obtain ⟨Q, hQ0, hQ⟩ := _root_.Desingularization.SemistableReduction.LevelSubrings.exists_eval₂_aeval_uniformizer_eq_zero g ((x : L.E) : g.Eb)
    let ι : R →+* g.Eb := (algebraMap L.E g.Eb).comp R.val.toRingHom
    have hι : Function.Injective ι := fun a b h => Subtype.ext (Subtype.ext h)
    have hcomp : ι.comp ((aeval (⟨πt, hπR⟩ : R) : kk[X] →ₐ[kk] R) : kk[X] →+* R) =
        ((aeval g.π : kk[X] →ₐ[kk] g.Eb) : kk[X] →+* g.Eb) := by
      refine Polynomial.ringHom_ext (fun a => ?_) ?_
      · simp [ι]
        try rfl
      · simp [ι]
        try rfl
    have hQR : eval₂ ((aeval (⟨πt, hπR⟩ : R) : kk[X] →ₐ[kk] R) : kk[X] →+* R) x Q = 0 := by
      apply hι
      rw [hom_eval₂, hcomp, map_zero]
      exact hQ
    have hπR0 : (⟨πt, hπR⟩ : R) ≠ 0 := fun h => hπ0 (congrArg Subtype.val h)
    obtain ⟨μ, hμ⟩ := _root_.Desingularization.SemistableReduction.LevelSubrings.exists_sub_algebraMap_mem_prime_of_eval₂_eq_zero (⟨πt, hπR⟩ : R) x hπR0 Q hQ0 hQR 𝔮 h𝔮 hπ𝔮
    have h1 := h𝔮lt _ hμ
    by_cases hμ0 : μ = 0
    · rw [hμ0, map_zero, sub_zero] at hμ; exact hμ
    · exfalso
      have h2 : L.familyValuation ((algebraMap kk R μ : R) : L.E) = 1 := g.triv μ hμ0
      have h3 : L.familyValuation ((algebraMap kk R μ : R) : L.E) < 1 := by
        have : ((algebraMap kk R μ : R) : L.E) = (x : L.E) - ((x - algebraMap kk R μ : R) : L.E) := by push_cast; ring
        rw [this]
        exact lt_of_le_of_lt (L.familyValuation.map_sub _ _) (max_lt hx h1)
      rw [h2] at h3; exact lt_irrefl _ h3
  have hξR : Desingularization.LogRegularModels.localizationAt R 𝔮 = R := by
    apply le_antisymm
    · refine Algebra.adjoin_le ?_
      rintro z (hz | ⟨b, hb, rfl⟩)
      · exact hz
      · exact hRu _ b.2 (le_antisymm (hR1 _ b.2) (not_lt.mp fun h => hb (h𝔮all b h)))
    · exact fun a ha => Algebra.subset_adjoin (Or.inl ha)
  rw [hξR] at hdvr
  have hval : Desingularization.SemistableReduction.BirationalAlgebra.IsValuationSubalgebra R := hK.val (hBase.pt hPt).2.2.1 hdvr
  refine ⟨N, hNch.1, hN1, hBN hϖB, fun y hy => ?_⟩
  have hyR : y ∈ R := by
    rcases hval y with h | h
    · exact h
    · by_cases hy0 : y = 0
      · rw [hy0]; exact R.zero_mem
      have h1 : L.familyValuation y⁻¹ = 1 := by
        refine le_antisymm (hR1 _ h) ?_
        rw [map_inv₀]
        exact (one_le_inv₀ (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hy0))).mpr hy
      have := hRu _ h h1
      rwa [inv_inv] at this
  obtain ⟨a, b, hb, hab⟩ := hfrac y hyR
  exact ⟨a, a.2, b, b.2, hb, hab⟩

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
