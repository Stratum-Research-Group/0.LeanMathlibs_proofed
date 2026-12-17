import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.NormalizationRadical
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GeneratedByMappedCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.SplitTorificMonoid
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolytopeMonoidSaturation.PolytopeMonoidGeneration
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolytopeMonoidSaturation.PolytopeMonoid
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators Pointwise
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GoodOfTorificBlowup
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

section
variable {K : Type*} [Field K] {Λ : Type} [AddCommGroup Λ] {χ : Λ → K}
  (h0 : χ 0 = 1) (hm : ∀ x y, χ (x + y) = χ x * χ y)
include h0 hm

theorem character_nsmul (x : Λ) (n : ℕ) : χ (n • x) = χ x ^ n := by
  induction n with
  | zero => simp [h0]
  | succ n ih => rw [succ_nsmul, hm, ih, pow_succ]

theorem character_apply_ne_zero (x : Λ) : χ x ≠ 0 := by
  intro h
  have := hm x (-x)
  rw [add_neg_cancel, h0, h, zero_mul] at this
  exact one_ne_zero this

theorem character_neg (x : Λ) : χ (-x) = (χ x)⁻¹ := by
  have := hm x (-x)
  rw [add_neg_cancel, h0] at this
  exact eq_inv_of_mul_eq_one_right this.symm

theorem character_sub (x y : Λ) : χ (x - y) = χ x / χ y := by
  rw [sub_eq_add_neg, hm, character_neg h0 hm, div_eq_mul_inv]

theorem character_zsmul (x : Λ) (n : ℤ) : χ (n • x) = χ x ^ n := by
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, natCast_zsmul, zpow_natCast, character_nsmul h0 hm]
  | negSucc n => rw [negSucc_zsmul, character_neg h0 hm, character_nsmul h0 hm, zpow_negSucc]

end

theorem exists_finset_generating_of_isSplitWithFreeConstants {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (hM1 : Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.PolytopeMonoidFinitelyGenerated.{u}) {Λ : Type} [AddCommGroup Λ]
    {Q' : Set (k × Λ)} {a₀ : k × Λ} (h : IsSplitWithFreeConstants vk Q' a₀) :
    ∃ G : Finset (k × Λ), (∀ g ∈ G, g ∈ Q') ∧ ∀ x ∈ Q', ∃ (n : k × Λ → ℕ) (c : k), vk c ≤ 1 ∧
      x.1 = c * ∏ g ∈ G, g.1 ^ n g ∧ x.2 = ∑ g ∈ G, n g • g.2 := by
  classical
  obtain ⟨r, f, m, ψ, t, κ, hm, hmem, -⟩ := h
  obtain ⟨S, hS, hgen⟩ := hM1 k vk r m t hm
  let φ₁ : (Fin r → ℤ) →+ Λ := ψ.symm.toAddMonoidHom.comp (AddMonoidHom.inl _ _)
  let φ₂ : (Fin f → ℤ) →+ Λ := ψ.symm.toAddMonoidHom.comp (AddMonoidHom.inr _ _)
  let e₁ : k × (Fin r → ℤ) → k × Λ := fun s => (s.1, φ₁ s.2)
  let e₂ : Fin f → k × Λ := fun j => (((κ j)⁻¹ : kˣ), φ₂ (Pi.single j 1))
  have hψ₁ : ∀ a, ψ (φ₁ a) = (a, 0) := fun a => by simp [φ₁]
  have hψ₂ : ∀ b, ψ (φ₂ b) = (0, b) := fun b => by simp [φ₂]
  have hs1 : ∀ j : Fin f, (Pi.single j (1 : ℤ) : Fin f → ℤ) ≠ 0 := fun j h => by
    have := congrFun h j
    rw [Pi.single_eq_same] at this
    exact one_ne_zero this
  have hinj₁ : ∀ s s', e₁ s = e₁ s' → s = s' := by
    intro s s' h
    have h1 : s.1 = s'.1 := (congrArg Prod.fst h : (e₁ s).1 = (e₁ s').1)
    have h2 : φ₁ s.2 = φ₁ s'.2 := (congrArg Prod.snd h : (e₁ s).2 = (e₁ s').2)
    have h3 : (ψ (φ₁ s.2)).1 = (ψ (φ₁ s'.2)).1 := by rw [h2]
    rw [hψ₁, hψ₁] at h3
    exact Prod.ext h1 h3
  have hinj₂ : ∀ j j', e₂ j = e₂ j' → j = j' := by
    intro j j' h
    have h2 : φ₂ (Pi.single j 1) = φ₂ (Pi.single j' 1) := (congrArg Prod.snd h : (e₂ j).2 = (e₂ j').2)
    have h3 : (ψ (φ₂ (Pi.single j 1))).2 = (ψ (φ₂ (Pi.single j' 1))).2 := by rw [h2]
    rw [hψ₂, hψ₂] at h3
    by_contra hne
    have h3' : (Pi.single j (1 : ℤ) : Fin f → ℤ) = Pi.single j' 1 := h3
    have h4 := congrFun h3' j
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at h4
    exact one_ne_zero h4
  have hdisj : Disjoint (S.image e₁) (Finset.univ.image e₂) := by
    rw [Finset.disjoint_left]
    intro g h1 h2
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨j, -, h⟩ := Finset.mem_image.1 h2
    have h2 : φ₂ (Pi.single j 1) = φ₁ s.2 := (congrArg Prod.snd h : (e₂ j).2 = (e₁ s).2)
    have h3 : (ψ (φ₂ (Pi.single j 1))).2 = (ψ (φ₁ s.2)).2 := by rw [h2]
    rw [hψ₂, hψ₁] at h3
    exact hs1 j h3
  refine ⟨S.image e₁ ∪ Finset.univ.image e₂, ?_, ?_⟩
  · intro g hg
    rcases Finset.mem_union.1 hg with hg | hg
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hg
      rw [hmem]
      show s.1 ≠ 0 ∧ (s.1 * ((∏ j, κ j ^ (ψ (φ₁ s.2)).2 j : kˣ) : k), (ψ (φ₁ s.2)).1) ∈ GlobalPrincipalization.polytopeMonoid vk t ∧ ∀ j, 0 ≤ (ψ (φ₁ s.2)).2 j
      rw [hψ₁]
      refine ⟨(hS s hs).2, ?_, fun _ => le_rfl⟩
      simpa using (hS s hs).1
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hg
      rw [hmem]
      show (((κ j)⁻¹ : kˣ) : k) ≠ 0 ∧ ((((κ j)⁻¹ : kˣ) : k) * ((∏ j', κ j' ^ (ψ (φ₂ (Pi.single j 1))).2 j' : kˣ) : k),
        (ψ (φ₂ (Pi.single j 1))).1) ∈ GlobalPrincipalization.polytopeMonoid vk t ∧ ∀ j', 0 ≤ (ψ (φ₂ (Pi.single j 1))).2 j'
      rw [hψ₂]
      have hκ : (∏ j', κ j' ^ (Pi.single j (1 : ℤ) : Fin f → ℤ) j') = κ j := by
        rw [Finset.prod_eq_single j]
        · rw [Pi.single_eq_same, zpow_one]
        · intro b _ hb; rw [Pi.single_eq_of_ne hb, zpow_zero]
        · intro h; exact absurd (Finset.mem_univ j) h
      refine ⟨Units.ne_zero _, ?_, fun j' => ?_⟩
      · show ((((κ j)⁻¹ : kˣ) : k) * ((∏ j', κ j' ^ (Pi.single j (1 : ℤ) : Fin f → ℤ) j' : kˣ) : k), (0 : Fin r → ℤ)) ∈ GlobalPrincipalization.polytopeMonoid vk t
        rw [hκ, ← Units.val_mul, inv_mul_cancel, Units.val_one]
        exact Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.one_mem_polytopeMonoid
      show 0 ≤ (Pi.single j (1 : ℤ) : Fin f → ℤ) j'
      by_cases hj : j' = j
      · subst hj; rw [Pi.single_eq_same]; exact zero_le_one
      · rw [Pi.single_eq_of_ne hj]
  · intro x hx
    obtain ⟨-, hxQ, hxb⟩ := (hmem x).1 hx
    obtain ⟨n₁, c, hc, h1, h2⟩ := hgen _ hxQ
    have h1'' : x.1 * ((∏ j, κ j ^ (ψ x.2).2 j : kˣ) : k) = c * ∏ s ∈ S, s.1 ^ n₁ s := h1
    have hκb : (((∏ j, κ j ^ (ψ x.2).2 j : kˣ) : k))⁻¹ = ∏ j : Fin f, (((κ j)⁻¹ : kˣ) : k) ^ ((ψ x.2).2 j).toNat := by
      rw [← Units.val_inv_eq_inv_val, ← Finset.prod_inv_distrib, Units.coe_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, Int.toNat_of_nonneg (hxb j), inv_zpow]
    have h1' : x.1 = c * ((∏ s ∈ S, s.1 ^ n₁ s) * ∏ j : Fin f, (((κ j)⁻¹ : kˣ) : k) ^ ((ψ x.2).2 j).toNat) := by
      rw [← hκb, ← mul_assoc, ← h1'', mul_assoc, mul_inv_cancel₀ (Units.ne_zero _), mul_one]
    have h2' : (ψ x.2).1 = ∑ s ∈ S, n₁ s • s.2 := h2
    let n : k × Λ → ℕ := fun g =>
      if (ψ g.2).2 = 0 then n₁ (g.1, (ψ g.2).1) else ∑ j, if g = e₂ j then ((ψ x.2).2 j).toNat else 0
    have hn₁ : ∀ s, n (e₁ s) = n₁ s := fun s => by
      have h0 : (ψ (e₁ s).2).2 = 0 := by show (ψ (φ₁ s.2)).2 = 0; rw [hψ₁]
      show (if (ψ (e₁ s).2).2 = 0 then n₁ ((e₁ s).1, (ψ (e₁ s).2).1) else _) = _
      rw [if_pos h0]
      show n₁ (s.1, (ψ (φ₁ s.2)).1) = n₁ s
      rw [hψ₁]
    have hn₂ : ∀ j, n (e₂ j) = ((ψ x.2).2 j).toNat := fun j => by
      have hne : (ψ (e₂ j).2).2 ≠ 0 := by show (ψ (φ₂ (Pi.single j 1))).2 ≠ 0; rw [hψ₂]; exact hs1 j
      show (if (ψ (e₂ j).2).2 = 0 then _ else ∑ j', if e₂ j = e₂ j' then ((ψ x.2).2 j').toNat else 0) = _
      rw [if_neg hne, Finset.sum_eq_single j]
      · rw [if_pos rfl]
      · intro j' _ hj'
        rw [if_neg (fun h => hj' (hinj₂ _ _ h).symm)]
      · intro h; exact absurd (Finset.mem_univ j) h
    have hx2 : x.2 = φ₁ (ψ x.2).1 + φ₂ (ψ x.2).2 := by apply ψ.injective; simp [φ₁, φ₂]
    have hA : φ₁ (ψ x.2).1 = ∑ s ∈ S, n₁ s • φ₁ s.2 := by rw [h2', map_sum]; simp only [map_nsmul]
    have hB : φ₂ (ψ x.2).2 = ∑ j, ((ψ x.2).2 j).toNat • φ₂ (Pi.single j 1) := by
      conv_lhs => rw [← Finset.univ_sum_single (ψ x.2).2]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← map_nsmul]
      congr 1
      ext j'
      by_cases h : j' = j
      · subst h
        rw [Pi.single_eq_same, Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul, mul_one, Int.toNat_of_nonneg (hxb _)]
      · rw [Pi.single_eq_of_ne h, Pi.smul_apply, Pi.single_eq_of_ne h, smul_zero]
    refine ⟨n, c, hc, ?_, ?_⟩
    · rw [Finset.prod_union hdisj, Finset.prod_image (fun a _ b _ h => hinj₁ a b h),
        Finset.prod_image (fun a _ b _ h => hinj₂ a b h)]
      simp only [hn₁, hn₂]
      exact h1'
    · rw [Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ h => hinj₁ a b h),
        Finset.sum_image (fun a _ b _ h => hinj₂ a b h)]
      simp only [hn₁, hn₂]
      show x.2 = (∑ s ∈ S, n₁ s • φ₁ s.2) + ∑ j : Fin f, ((ψ x.2).2 j).toNat • φ₂ (Pi.single j 1)
      rw [← hA, ← hB]
      exact hx2

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.GoodOfTorificBlowup
