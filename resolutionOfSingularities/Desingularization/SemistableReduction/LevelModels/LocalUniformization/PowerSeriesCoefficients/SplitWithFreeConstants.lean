import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.TorificChartMonoid
noncomputable section
open scoped BigOperators Classical
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit
universe u

variable {k : Type u} [Field k] {r c M m : ℕ}
variable {vk : Valuation k NNReal} {t : Fin m → Fin r → kˣ} {wt : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExponentLattice r c →+ ℤ} {g : Fin M → k × Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExponentLattice r c} {q : ℤ} {hM : 0 < M}

theorem isSplitWithFreeConstants_of_basisMiddleSubShiftedGenerator_mem [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (hgP : ∀ l, g l ∈ Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.extendedExponentMonoid (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk t) c) (hgw : ∀ l, wt (g l).2 = (l : ℕ)) (hq : q * wt (0, 0, 1) = M)
    (hQ2 : ∃ (r' m' : ℕ) (ι : (Fin r' → ℤ) ≃+ Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.freeLattice (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.latticeParts g)) (t' : Fin m' → Fin r' → kˣ), 0 < m' ∧
      ∀ (a : k) (z : Fin r' → ℤ), a ≠ 0 → ((a, ((ι z : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.freeLattice (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.latticeParts g)) : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExponentLattice r c)) ∈ Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.torificChartMonoid vk (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk t) wt g ↔ (a, z) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk t'))
    (K : AddSubgroup (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExponentLattice r c)) (hyK : ∀ j, Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.basisMiddleSubShiftedGenerator wt (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.latticeParts g) q hM j ∈ K) :
    Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.IsSplitWithFreeConstants vk {x : k × K | (x.1, (x.2 : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExponentLattice r c)) ∈ Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.torificChartMonoid vk (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk t) wt g} (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk, 0) := by
  obtain ⟨r', m', ι, t', hm', hQ⟩ := hQ2
  obtain ⟨r₀, ⟨ι₀⟩⟩ := Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.exists_addEquiv_fin_arrow_int (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.freeLattice (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.latticeParts g) ⊓ K)
  let φ : (Fin r₀ → ℤ) →+ (Fin r' → ℤ) :=
    ι.symm.toAddMonoidHom.comp ((AddSubgroup.inclusion (inf_le_left : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.freeLattice (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.latticeParts g) ⊓ K ≤ Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.freeLattice (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.latticeParts g))).comp ι₀.symm.toAddMonoidHom)
  obtain ⟨t₀, ht₀⟩ := Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.exists_polytopeMonoid_comap (vk := vk) t' φ
  let σ : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.freeDirections (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.latticeParts g) ≃ Fin (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.freeDirections (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.latticeParts g)).card := (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.freeDirections (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.latticeParts g)).equivFin
  let ψ : K ≃+ (Fin r₀ → ℤ) × (Fin (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.freeDirections (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.latticeParts g)).card → ℤ) :=
    (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.equivFreeLatticeInfProd wt (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.latticeParts g) q hM K hyK).trans (AddEquiv.prodCongr ι₀ (AddEquiv.arrowCongr σ (AddEquiv.refl ℤ)))
  let κ : Fin (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.freeDirections (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.latticeParts g)).card → kˣ := fun j => Units.mk0 (g (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.weightResidue wt hM (σ.symm j))).1 (hgP _).1
  have hψ1 : ∀ x : K, (ψ x).1 = ι₀ ⟨Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.projFreeLattice wt (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.latticeParts g) q hM x, Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.projFreeLattice_mem_freeLattice_inf wt (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.latticeParts g) q hM K hyK x.2⟩ := fun x => rfl
  have hψ2 : ∀ (x : K) j, (ψ x).2 j = (x : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExponentLattice r c).2.1 (σ.symm j) := fun x j => rfl
  have hιφ : ∀ x : K, ((ι (φ (ψ x).1) : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.freeLattice (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.latticeParts g)) : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExponentLattice r c) = Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.projFreeLattice wt (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.latticeParts g) q hM x := by
    intro x
    show ((ι (ι.symm (AddSubgroup.inclusion inf_le_left (ι₀.symm (ψ x).1))) : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.freeLattice (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.latticeParts g)) : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExponentLattice r c) = _
    rw [AddEquiv.apply_symm_apply, hψ1, AddEquiv.symm_apply_apply]
    rfl
  have hκ : ∀ x : K, ((∏ j, κ j ^ (ψ x).2 j : kˣ) : k) = ∏ j ∈ Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.freeDirections (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.latticeParts g), (g (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.weightResidue wt hM j)).1 ^ (x : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExponentLattice r c).2.1 j := by
    intro x
    rw [Units.coe_prod, ← Finset.prod_coe_sort (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.freeDirections (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.latticeParts g)) (fun j => (g (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.weightResidue wt hM j)).1 ^ (x : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExponentLattice r c).2.1 j),
      ← σ.symm.prod_comp]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Units.val_zpow_eq_zpow_val, hψ2]
    rfl
  have hiff : ∀ x : k × K, (x.1, (x.2 : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExponentLattice r c)) ∈ Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.torificChartMonoid vk (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk t) wt g ↔
      x.1 ≠ 0 ∧ (x.1 * ((∏ j, κ j ^ (ψ x.2).2 j : kˣ) : k), (ψ x.2).1) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk t₀ ∧ ∀ j, 0 ≤ (ψ x.2).2 j := by
    intro x
    have hpr : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.projFreeLatticePair wt g q hM (x.1, (x.2 : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExponentLattice r c)) =
        (x.1 * ((∏ j, κ j ^ (ψ x.2).2 j : kˣ) : k), ((ι (φ (ψ x.2).1) : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.freeLattice (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.latticeParts g)) : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExponentLattice r c)) := by
      rw [hκ, hιφ]; rfl
    rw [Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.mem_torificChartMonoid_iff_projFreeLatticePair (hM := hM) hgP hgw hq, hpr]
    constructor
    · rintro ⟨h1, h2⟩
      have hne : x.1 * ((∏ j, κ j ^ (ψ x.2).2 j : kˣ) : k) ≠ 0 := Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.fst_ne_zero_of_mem_torificChartMonoid hgP h1
      exact ⟨left_ne_zero_of_mul hne, (ht₀ _).2 ((hQ _ _ hne).1 h1), fun j => h2 _ (σ.symm j).2⟩
    · rintro ⟨h0, h1, h2⟩
      refine ⟨(hQ _ _ (mul_ne_zero h0 (Units.ne_zero _))).2 ((ht₀ _).1 h1), fun j hj => ?_⟩
      have h3 := h2 (σ ⟨j, hj⟩)
      rw [hψ2, Equiv.symm_apply_apply] at h3
      exact h3
  refine ⟨r₀, _, m', ψ, t₀, κ, hm', hiff, ?_, ?_, ?_⟩
  · show (ψ 0).2 = 0
    rw [map_zero]; rfl
  · show (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk, ((0 : K) : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExponentLattice r c)) ∈ Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.torificChartMonoid vk (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk t) wt g
    exact Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.const_mem_torificChartMonoid (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ne (vk := vk)) (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.lt (vk := vk)).le
  · intro x hx hx2
    have hx0 : x.1 ≠ 0 := ((hiff x).1 hx).1
    obtain ⟨n, hn⟩ := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.exists_uniformizer_pow_mul_mem_polytopeMonoid (vk := vk) t₀ (x.1⁻¹, -(ψ x.2).1)
    have e : ψ (n • (0 : K) - x.2) = -ψ x.2 := by rw [smul_zero, zero_sub, map_neg]
    have e2 : (ψ (n • (0 : K) - x.2)).2 = 0 := by rw [e, Prod.snd_neg, hx2, neg_zero]
    refine ⟨n, (hiff (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk ^ n / x.1, n • (0 : K) - x.2)).2
      ⟨div_ne_zero (pow_ne_zero _ (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ne (vk := vk))) hx0, ?_, fun j => ?_⟩⟩
    · show (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk ^ n / x.1 * ((∏ j, κ j ^ (ψ (n • (0 : K) - x.2)).2 j : kˣ) : k), (ψ (n • (0 : K) - x.2)).1) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk t₀
      rw [e2, e, Prod.fst_neg]
      simp only [Pi.zero_apply, zpow_zero, Finset.prod_const_one, Units.val_one, mul_one]
      rw [div_eq_mul_inv]
      exact hn
    · show 0 ≤ (ψ (n • (0 : K) - x.2)).2 j
      rw [e2]; rfl

theorem isSplitWithFreeConstants_of_top {Q' : Set (k × Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExponentLattice r c)} {a : k}
    (h : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.IsSplitWithFreeConstants vk {x : k × (⊤ : AddSubgroup (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExponentLattice r c)) | (x.1, (x.2 : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExponentLattice r c)) ∈ Q'} (a, 0)) : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.IsSplitWithFreeConstants vk Q' (a, 0) := by
  obtain ⟨r', f, m', ψ, t', κ, hm', hiff, h1, h2, h3⟩ := h
  refine ⟨r', f, m', AddSubgroup.topEquiv.symm.trans ψ, t', κ, hm', fun x => hiff (x.1, ⟨x.2, trivial⟩), h1, h2, ?_⟩
  intro x hx hx2
  obtain ⟨n, hn⟩ := h3 (x.1, ⟨x.2, trivial⟩) hx hx2
  exact ⟨n, hn⟩

theorem exists_isSplitWithFreeConstants_torificChartMonoid [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (hM : 0 < M) (hgP : ∀ l, g l ∈ Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.extendedExponentMonoid (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk t) c) (hgw : ∀ l, wt (g l).2 = (l : ℕ))
    (hq : q * wt (0, 0, 1) = M)
    (hQ2 : ∃ (r' m' : ℕ) (ι : (Fin r' → ℤ) ≃+ Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.freeLattice (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.latticeParts g)) (t' : Fin m' → Fin r' → kˣ), 0 < m' ∧
      ∀ (a : k) (z : Fin r' → ℤ), a ≠ 0 → ((a, ((ι z : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.freeLattice (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.latticeParts g)) : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExponentLattice r c)) ∈ Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.torificChartMonoid vk (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk t) wt g ↔ (a, z) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk t')) :
    ∃ ϖ : k, ϖ ≠ 0 ∧ vk ϖ < 1 ∧ Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.IsSplitWithFreeConstants vk (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.torificChartMonoid vk (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk t) wt g) (ϖ, 0) ∧
      Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.IsSplitWithFreeConstants vk {x : k × wt.ker | (x.1, (x.2 : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExponentLattice r c)) ∈ Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.torificChartMonoid vk (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk t) wt g} (ϖ, 0) :=
  ⟨Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk, Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ne (vk := vk), Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.lt (vk := vk),
    Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.isSplitWithFreeConstants_of_top (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.isSplitWithFreeConstants_of_basisMiddleSubShiftedGenerator_mem (hM := hM) hgP hgw hq hQ2 ⊤ fun _ => trivial),
    Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.isSplitWithFreeConstants_of_basisMiddleSubShiftedGenerator_mem (hM := hM) hgP hgw hq hQ2 wt.ker fun j => AddMonoidHom.mem_ker.2 (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplit.weight_basisMiddleSubShiftedGenerator wt (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants.latticeParts g) q hM hgw hq j)⟩

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.TorificMonoidFiniteAndSplitWithConstants
