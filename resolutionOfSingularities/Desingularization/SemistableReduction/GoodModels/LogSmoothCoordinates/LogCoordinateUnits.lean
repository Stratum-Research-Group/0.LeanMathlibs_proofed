import Desingularization.SemistableReduction.GoodModels.LogSmoothCoordinates.LatticeMonomial

open scoped NNReal

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.ToricMonomials

universe u

section
variable {k : Type u} [Field k] {vk : Valuation k ℝ≥0} {Ks : Type u} [Field Ks] [Algebra k Ks]
  {n k' : ℕ} (nr : Fin k' → (Fin n → ℤ) →+ ℤ) (I : Finset (Fin k')) {r : ℕ} (b : Fin r → (Fin n → ℤ))

noncomputable def uniformizerPowerUnits (ϖu : kˣ) : Fin I.card → Fin r → kˣ := fun s j => ϖu ^ nr (I.equivFin.symm s) (b j)

theorem prod_zpow_eq_zpow_sum {G : Type*} [CommGroup G] (x : G) {ι : Type*} (t : Finset ι) (f : ι → ℤ) :
    ∏ j ∈ t, x ^ f j = x ^ ∑ j ∈ t, f j := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert j t hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, zpow_add]

theorem prod_zpow_twistedUnitPowers (ϖu : kˣ) (s : Fin I.card) (γ : Fin r → ℤ) :
    (∏ j, uniformizerPowerUnits nr I b ϖu s j ^ γ j) = ϖu ^ nr (I.equivFin.symm s) (∑ j, γ j • b j) := by
  simp only [uniformizerPowerUnits, ← zpow_mul, prod_zpow_eq_zpow_sum, map_sum, map_zsmul, smul_eq_mul]
  congr 1
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

theorem mem_integralMonomials_iff (ϖu : kˣ) (q : k × (Fin r → ℤ)) :
    q ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk (uniformizerPowerUnits nr I b ϖu) ↔
      ∀ i ∈ I, vk (q.1 * ((ϖu ^ nr i (∑ j, q.2 j • b j) : kˣ) : k)) ≤ 1 := by
  constructor
  · intro h i hi
    have := h (I.equivFin ⟨i, hi⟩)
    rwa [prod_zpow_twistedUnitPowers, Equiv.symm_apply_apply] at this
  · intro h s
    rw [prod_zpow_twistedUnitPowers]
    exact h _ (I.equivFin.symm s).2

end

section
variable {k : Type u} [Field k] {vk : Valuation k ℝ≥0} {O' : Type u} [CommRing O'] [IsDomain O']
  [IsDiscreteValuationRing O'] (κ' : O' ≃+* vk.integer) {ϖ : O'} (hϖ : Irreducible ϖ)

noncomputable def ϖu : kˣ := Units.mk0 (κ' ϖ : k) (Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.map_uniformizer_ne_zero κ' hϖ)

theorem valuation_unit_mul_zpow_le_one_iff {c u : k} {v : ℤ} (hu : vk u = 1) (hc : c = u * ((κ' ϖ : vk.integer) : k) ^ v)
    (z : ℤ) : vk (c * ((ϖu κ' hϖ ^ z : kˣ) : k)) ≤ 1 ↔ 0 ≤ v + z := by
  rw [hc, Units.val_zpow_eq_zpow_val, ϖu, Units.val_mk0, map_mul, map_mul, hu, one_mul, map_zpow₀, map_zpow₀,
    ← zpow_add₀ (ne_of_gt (Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.valuation_map_uniformizer_pos κ' hϖ)), Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.zpow_valuation_map_uniformizer_le_one_iff κ' hϖ]

end

section
variable {k : Type u} [Field k] {vk : Valuation k ℝ≥0} {O' : Type u} [CommRing O'] [IsDomain O']
  [IsDiscreteValuationRing O'] {Ks : Type u} [Field Ks] [Algebra k Ks]
  {A : Subalgebra vk.integer Ks} {n k' s : ℕ} {nr : Fin k' → (Fin n → ℤ) →+ ℤ} {q₀ : Fin n → ℤ}
  (hq : ∀ i, nr i q₀ = 1) {ϖ : O'} {κ' : O' ≃+* vk.integer}
  {φ : Desingularization.SemistableModelConstruction.ToricModels.ToricModel O' (Desingularization.SemistableModelConstruction.ToricModels.monomialCone nr) ⟨q₀, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one hq⟩ s ϖ →+* A} {p : Ideal A}
  (hc : ∀ y : O', ((φ (algebraMap O' _ y) : A) : Ks) = algebraMap k Ks (κ' y : k)) (hϖ : Irreducible ϖ)
  {r : ℕ} (b : Fin r → (Fin n → ℤ))

noncomputable def latticeMonomialUnit : Fin r → Ksˣ := fun j => Units.mk0 (eps hq κ' φ (b j)) (latticeMonomial_ne_zero hq hc hϖ (b j))

theorem monomialTerm_eq (q : k × (Fin r → ℤ)) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm (latticeMonomialUnit hq hc hϖ b) q = algebraMap k Ks q.1 * eps hq κ' φ (∑ j, q.2 j • b j) := by
  rw [Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm, latticeMonomial_sum hq hc hϖ, Units.coe_prod]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Units.val_zpow_eq_zpow_val, latticeMonomialUnit, Units.val_mk0, latticeMonomial_zsmul hq hc hϖ]

include hc hϖ in
theorem algebraMap_uniformizer_zpow (v : ℤ) :
    algebraMap k Ks (((κ' ϖ : vk.integer) : k) ^ v) = eps hq κ' φ (v • q₀) := by
  rw [latticeMonomial_zsmul hq hc hϖ, latticeMonomial_basePoint hq hc hϖ, map_zpow₀]

theorem mul_mem_nonUnits {R : Subalgebra vk.integer Ks} {x y : Ks} (hx : x ∈ R) (hy : y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R) :
    x * y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R := by
  refine ⟨Subalgebra.mul_mem _ hx hy.1, fun ⟨_, h0, hi⟩ => hy.2 ⟨hy.1, right_ne_zero_of_mul h0, ?_⟩⟩
  have : y⁻¹ = x * (x * y)⁻¹ := by
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (left_ne_zero_of_mul h0), one_mul]
  rw [this]; exact Subalgebra.mul_mem _ hx hi

variable (hp : p.IsPrime)
include hp

theorem monomialTerm_mem_nonunitsIn (q : k × (Fin r → ℤ))
    (hq1 : q ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk (uniformizerPowerUnits nr (faceIndices hq φ p) b (ϖu κ' hϖ))) (h0 : q.1 ≠ 0)
    (hn : (q.1⁻¹, -q.2) ∉ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk (uniformizerPowerUnits nr (faceIndices hq φ p) b (ϖu κ' hϖ))) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm (latticeMonomialUnit hq hc hϖ b) q ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) := by
  obtain ⟨u, v, hu, hcu⟩ := Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.exists_unit_zpow κ' hϖ h0
  set w := v • q₀ + ∑ j, q.2 j • b j with hw
  have hnw : ∀ i, nr i w = v + nr i (∑ j, q.2 j • b j) := fun i => by
    rw [hw, map_add, map_zsmul, hq i, smul_eq_mul, mul_one]
  rw [mem_integralMonomials_iff] at hq1 hn
  have hpos : ∀ i ∈ faceIndices hq φ p, 0 ≤ nr i w := fun i hi => by
    rw [hnw]; exact (valuation_unit_mul_zpow_le_one_iff κ' hϖ hu hcu _).1 (hq1 i hi)
  have hne : ∃ i ∈ faceIndices hq φ p, nr i w ≠ 0 := by
    by_contra hall
    push_neg at hall
    apply hn
    intro i hi
    have hu' : vk u⁻¹ = 1 := by rw [map_inv₀, hu, inv_one]
    have hcu' : q.1⁻¹ = u⁻¹ * ((κ' ϖ : vk.integer) : k) ^ (-v) := by rw [hcu, mul_inv, zpow_neg]
    rw [valuation_unit_mul_zpow_le_one_iff κ' hϖ hu' hcu']
    have := hall i hi
    rw [hnw] at this
    simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, map_neg]
    linarith
  rw [monomialTerm_eq hq hc hϖ, hcu, map_mul, mul_assoc, algebraMap_uniformizer_zpow hq hc hϖ, ← latticeMonomial_add hq hc hϖ, ← hw]
  refine mul_mem_nonUnits ?_ (latticeMonomial_mem_nonUnits hq hc hϖ hp w hpos hne)
  exact Desingularization.SemistableReduction.LevelIdeals.RestrictedLocalization.mem_localizationAt_of_mem p (A.algebraMap_mem (⟨u, hu.le⟩ : vk.integer))

omit hp in
include hϖ in

theorem snd_eq_zero_of_mem_polytopeMonoid_of_inv_mem {ℓ : ℕ} (l : Fin ℓ → (Fin n → ℤ)) (I : Finset (Fin k'))
    (hq' : ∀ i ∈ I, nr i q₀ = 1)
    (huniq : ∀ (α : Fin ℓ → ℤ) (β : ℤ) (γ : Fin r → ℤ), ∑ j, α j • l j + β • q₀ + ∑ j, γ j • b j = 0 →
      α = 0 ∧ β = 0 ∧ γ = 0)
    (hLspan : ∀ a, (∀ i ∈ I, nr i a = 0) → ∃ α : Fin ℓ → ℤ, a = ∑ j, α j • l j)
    (q : k × (Fin r → ℤ)) (hq1 : q ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk (uniformizerPowerUnits nr I b (ϖu κ' hϖ))) (h0 : q.1 ≠ 0)
    (hq2 : (q.1⁻¹, -q.2) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk (uniformizerPowerUnits nr I b (ϖu κ' hϖ))) : q.2 = 0 := by
  obtain ⟨u, v, hu, hcu⟩ := Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.exists_unit_zpow κ' hϖ h0
  have hu' : vk u⁻¹ = 1 := by rw [map_inv₀, hu, inv_one]
  have hcu' : q.1⁻¹ = u⁻¹ * ((κ' ϖ : vk.integer) : k) ^ (-v) := by rw [hcu, mul_inv, zpow_neg]
  rw [mem_integralMonomials_iff] at hq1 hq2
  have hL : ∀ i ∈ I, nr i (v • q₀ + ∑ j, q.2 j • b j) = 0 := by
    intro i hi
    have h1 := (valuation_unit_mul_zpow_le_one_iff κ' hϖ hu hcu _).1 (hq1 i hi)
    have h2 := (valuation_unit_mul_zpow_le_one_iff κ' hϖ hu' hcu' _).1 (hq2 i hi)
    simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, map_neg] at h2
    rw [map_add, map_zsmul, hq' i hi, smul_eq_mul, mul_one]
    linarith
  obtain ⟨α, hα⟩ := hLspan _ hL
  have := huniq (-α) v q.2 (by
    rw [add_assoc, hα, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun j _ => by simp)
  exact this.2.2

theorem latticeMonomial_mem_span_monomialTerm {ℓ : ℕ} (l : Fin ℓ → (Fin n → ℤ)) (hlL : ∀ i ∈ faceIndices hq φ p, ∀ j, nr i (l j) = 0)
    (hdec : ∀ a, ∃ (α : Fin ℓ → ℤ) (β : ℤ) (γ : Fin r → ℤ), a = ∑ j, α j • l j + β • q₀ + ∑ j, γ j • b j)
    (w : Fin n → ℤ) (hpos : ∀ i ∈ faceIndices hq φ p, 0 ≤ nr i w) (hne : ∃ i ∈ faceIndices hq φ p, nr i w ≠ 0) :
    eps hq κ' φ w ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)
      {f | ∃ q ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk (uniformizerPowerUnits nr (faceIndices hq φ p) b (ϖu κ' hϖ)), q.1 ≠ 0 ∧
        (q.1⁻¹, -q.2) ∉ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk (uniformizerPowerUnits nr (faceIndices hq φ p) b (ϖu κ' hϖ)) ∧
        f = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm (latticeMonomialUnit hq hc hϖ b) q} := by
  obtain ⟨α, β, γ, hw⟩ := hdec w
  have hnl : ∀ i ∈ faceIndices hq φ p, nr i (∑ j, α j • l j) = 0 := fun i hi => by
    rw [map_sum]; exact Finset.sum_eq_zero fun j _ => by rw [map_zsmul, hlL i hi j, smul_zero]
  have hnw : ∀ i ∈ faceIndices hq φ p, nr i w = β + nr i (∑ j, γ j • b j) := fun i hi => by
    rw [hw, map_add, map_add, hnl i hi, map_zsmul, hq i, smul_eq_mul, mul_one, zero_add]
  set q : k × (Fin r → ℤ) := (((κ' ϖ : vk.integer) : k) ^ β, γ) with hqd
  have hq0 : q.1 ≠ 0 := zpow_ne_zero _ (Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.map_uniformizer_ne_zero κ' hϖ)
  have hcu : q.1 = 1 * ((κ' ϖ : vk.integer) : k) ^ β := by rw [one_mul]
  have hmem : q ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk (uniformizerPowerUnits nr (faceIndices hq φ p) b (ϖu κ' hϖ)) := by
    rw [mem_integralMonomials_iff]
    intro i hi
    rw [valuation_unit_mul_zpow_le_one_iff κ' hϖ (map_one vk) hcu, ← hnw i hi]
    exact hpos i hi
  have hnot : (q.1⁻¹, -q.2) ∉ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk (uniformizerPowerUnits nr (faceIndices hq φ p) b (ϖu κ' hϖ)) := by
    rw [mem_integralMonomials_iff]
    intro hall
    obtain ⟨i, hi, hne'⟩ := hne
    have hcu' : q.1⁻¹ = 1 * ((κ' ϖ : vk.integer) : k) ^ (-β) := by rw [one_mul, hqd, zpow_neg]
    have h2 := (valuation_unit_mul_zpow_le_one_iff κ' hϖ (map_one vk) hcu' _).1 (hall i hi)
    simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, map_neg] at h2
    have h1 := hpos i hi
    rw [hnw i hi] at h1 hne'
    exact hne' (by linarith)
  have heq : eps hq κ' φ w = eps hq κ' φ (∑ j, α j • l j) * Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm (latticeMonomialUnit hq hc hϖ b) q := by
    rw [monomialTerm_eq hq hc hϖ, hqd, algebraMap_uniformizer_zpow hq hc hϖ, ← latticeMonomial_add hq hc hϖ, ← latticeMonomial_add hq hc hϖ, hw, add_assoc]
  rw [heq]
  have hsm : eps hq κ' φ (∑ j, α j • l j) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p :=
    latticeMonomial_mem_localizationAt hq hc hϖ hp _ fun i hi => (hnl i hi).ge
  have hspan := Submodule.subset_span (R := Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)
    (s := {f | ∃ q ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk (uniformizerPowerUnits nr (faceIndices hq φ p) b (ϖu κ' hϖ)), q.1 ≠ 0 ∧
        (q.1⁻¹, -q.2) ∉ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid vk (uniformizerPowerUnits nr (faceIndices hq φ p) b (ϖu κ' hϖ)) ∧
        f = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm (latticeMonomialUnit hq hc hϖ b) q}) ⟨q, hmem, hq0, hnot, rfl⟩
  exact Submodule.smul_mem _ (⟨_, hsm⟩ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) hspan

end

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.ToricMonomials
