import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.MonomialTermScaling
open scoped BigOperators NNReal
namespace Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.ScaledExponents
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.BlowupChartAlgebra
universe u

def scaledExponent {k : Type u} [Field k] {r : ℕ} (ϖ : k) (n : Fin r → ℕ) (c : k) (b : Fin r → ℕ) : k × (Fin r → ℤ) :=
  (c * ∏ i, ϖ ^ (n i * b i), fun i => (b i : ℤ))

theorem exists_mul_scaledExponent_eq_and_inv_mem {k : Type u} [Field k] {vk : Valuation k NNReal} (ϖ : k) (hϖ0 : ϖ ≠ 0) {r : ℕ} (Q : Set (k × (Fin r → ℤ)))
    (hunit : ∀ q : k × (Fin r → ℤ), ∃ n : ℕ, (ϖ ^ n * q.1, q.2) ∈ Q) (harch : ∀ x : k, ∃ M : ℕ, vk (ϖ ^ M * x) ≤ 1)
    (n : Fin r → ℕ) (s : k × (Fin r → ℤ)) :
    ∃ (b b'' : Fin r → ℕ) (M : ℕ) (c'' : k) (Ns : ℕ), vk c'' ≤ 1 ∧
      (s.1 * (scaledExponent ϖ n (ϖ ^ M) b).1, s.2 + (scaledExponent ϖ n (ϖ ^ M) b).2) = scaledExponent ϖ n c'' b'' ∧
      (ϖ ^ Ns * (scaledExponent ϖ n c'' b'').1⁻¹, -(scaledExponent ϖ n c'' b'').2) ∈ Q := by
  obtain ⟨M, hM⟩ := harch (s.1 * (∏ i, ϖ ^ (n i * (-(s.2 i)).toNat)) / ∏ i, ϖ ^ (n i * (s.2 i).toNat))
  obtain ⟨Ns, hNs⟩ := hunit ((scaledExponent ϖ n (ϖ ^ M * (s.1 * (∏ i, ϖ ^ (n i * (-(s.2 i)).toNat)) / ∏ i, ϖ ^ (n i * (s.2 i).toNat)))
    (fun i => (s.2 i).toNat)).1⁻¹, -(scaledExponent ϖ n (ϖ ^ M * (s.1 * (∏ i, ϖ ^ (n i * (-(s.2 i)).toNat)) / ∏ i, ϖ ^ (n i * (s.2 i).toNat)))
    (fun i => (s.2 i).toNat)).2)
  refine ⟨fun i => (-(s.2 i)).toNat, fun i => (s.2 i).toNat, M, _, Ns, hM, ?_, hNs⟩
  have h0 : (∏ i, ϖ ^ (n i * (s.2 i).toNat)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ hϖ0
  refine Prod.ext ?_ ?_
  · simp only [scaledExponent]; field_simp
  · funext i; simp only [scaledExponent, Pi.add_apply]; omega

theorem exists_units_lift_monomialTerm_mem {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (ϖ : k) (hϖ0 : ϖ ≠ 0) (hϖ1 : vk ϖ ≤ 1) {r : ℕ}
    (Q : Set (k × (Fin r → ℤ))) (hmul : ∀ q ∈ Q, ∀ q' ∈ Q, (q.1 * q'.1, q.2 + q'.2) ∈ Q) (hcst : ∀ c, vk c ≤ 1 → (c, (0 : Fin r → ℤ)) ∈ Q)
    (hunit : ∀ q : k × (Fin r → ℤ), ∃ n : ℕ, (ϖ ^ n * q.1, q.2) ∈ Q) (harch : ∀ x : k, ∃ M : ℕ, vk (ϖ ^ M * x) ≤ 1)
    (G : Finset (k × (Fin r → ℤ))) (hG : ∀ s ∈ G, s ∈ Q ∧ s.1 ≠ 0) (hgen : ∀ q ∈ Q, Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.GeneratedByIntegralConstantsAnd vk G q) :
    ∃ N : ℕ, ∀ (K K' : Type u) [Field K] [Algebra k K] [Field K'] [Algebra k K'] (eb : Fin r → K'ˣ) (ξ B A' : Subalgebra vk.integer K)
      (ρ : ξ →ₐ[vk.integer] K'), IsLocalSubalgebra ξ → IsLocalSubalgebra B → B ≤ ξ → A' ≤ B → IsResidueMap ξ ρ → IsUnitIn ξ (algebraMap k K ϖ) →
      (∀ q ∈ Q, monomialTerm eb q ∈ residueImage ρ B) → residueImage ρ B ≤ residueImage ρ A' →
      (∀ z ∈ A', z ∈ nonunitsIn ξ → z / algebraMap k K ϖ ^ N ∈ closureIdeal ξ B) →
      ∃ e : Fin r → Kˣ, (∀ i, ∃ h : (e i : K) ∈ ξ, ρ ⟨e i, h⟩ = eb i) ∧ ∀ q ∈ Q, monomialTerm e q ∈ B := by
  classical
  choose n hn using fun i : Fin r => hunit ((1 : k), Pi.single i 1)
  choose b b'' M c'' Ns hc'' heq hNs using exists_mul_scaledExponent_eq_and_inv_mem (vk := vk) ϖ hϖ0 Q hunit harch n
  refine ⟨G.sup Ns, ?_⟩
  intro K K' _ _ _ _ eb ξ B A' ρ _ hB hBξ hA'B hρ hπξ hQT hTA hz
  have hT : ∀ q ∈ Q, ∃ w : ξ, (w : K) ∈ A' ∧ ρ w = monomialTerm eb q := fun q hq => mem_residueImage_iff.1 (hTA (hQT q hq))
  choose t htA htρ using fun i => hT _ (hn i)
  have hP0 : algebraMap k K ϖ ≠ 0 := hπξ.2.1
  have hP0' : algebraMap k K' ϖ ≠ 0 := by simpa using hϖ0
  have htρ' : ∀ i, ρ (t i) = algebraMap k K' ϖ ^ n i * eb i := fun i => by
    rw [htρ, monomialTerm_single]; simp
  have ht0 : ∀ i, (t i : K) ≠ 0 := fun i h0 => by
    have : t i = 0 := Subtype.ext h0
    have h1 := htρ' i
    rw [this, map_zero] at h1
    exact mul_ne_zero (pow_ne_zero _ hP0') (Units.ne_zero _) h1.symm
  let e : Fin r → Kˣ := fun i => Units.mk0 ((t i : K) / algebraMap k K ϖ ^ n i) (div_ne_zero (ht0 i) (pow_ne_zero _ hP0))
  have het : ∀ i, algebraMap k K ϖ ^ n i * (e i : K) = t i := fun i => by
    simp only [e, Units.val_mk0]; field_simp
  let pI : vk.integer := ⟨ϖ, hϖ1⟩
  have hρp : ρ (algebraMap vk.integer ξ pI) = algebraMap k K' ϖ := ρ.commutes pI
  have heξ : ∀ i, (e i : K) ∈ ξ := fun i => by
    simp only [e, Units.val_mk0, div_eq_mul_inv, ← inv_pow]
    exact ξ.mul_mem (t i).2 (ξ.pow_mem hπξ.2.2 _)
  have heρ : ∀ i, ρ ⟨e i, heξ i⟩ = eb i := fun i => by
    have h1 : algebraMap vk.integer ξ pI ^ n i * ⟨e i, heξ i⟩ = t i := Subtype.ext (by push_cast; exact het i)
    have h2 := congrArg ρ h1
    rw [map_mul, map_pow, hρp, htρ'] at h2
    exact mul_left_cancel₀ (pow_ne_zero _ hP0') h2
  let τ : vk.integer → (Fin r → ℕ) → ξ := fun c b => algebraMap vk.integer ξ c * ∏ i, t i ^ b i
  have hτK : ∀ (c : vk.integer) (b : Fin r → ℕ), (τ c b : K) = monomialTerm e (scaledExponent ϖ n c b) := fun c b => by
    rw [scaledExponent, monomialTerm_scaled_eq_mul_prod_pow]; simp only [τ, het]; push_cast; rfl
  have hτρ : ∀ (c : vk.integer) (b : Fin r → ℕ), ρ (τ c b) = monomialTerm eb (scaledExponent ϖ n c b) := fun c b => by
    rw [scaledExponent, monomialTerm_scaled_eq_mul_prod_pow]; simp only [τ, map_mul, map_prod, map_pow, htρ']; rw [ρ.commutes c]; rfl
  have hτA : ∀ (c : vk.integer) (b : Fin r → ℕ), (τ c b : K) ∈ A' := fun c b => by
    simp only [τ]; push_cast
    exact A'.mul_mem (A'.algebraMap_mem c) (Subalgebra.prod_mem _ fun i _ => A'.pow_mem (htA i) _)
  have key : ∀ s ∈ G, monomialTerm e s ∈ B := by
    intro s hs
    obtain ⟨ts, htsA, htsρ⟩ := hT s (hG s hs).1
    have hM1 : vk (ϖ ^ M s) ≤ 1 := by rw [map_pow]; exact pow_le_one₀ zero_le' hϖ1
    have hq0 : (scaledExponent ϖ n (ϖ ^ M s) (b s)).1 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hϖ0) (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ hϖ0)
    have hq0'' : (scaledExponent ϖ n (c'' s) (b'' s)).1 ≠ 0 := by
      rw [← heq s]; exact mul_ne_zero (hG s hs).2 hq0
    have hρeq : ρ (ts * τ ⟨ϖ ^ M s, hM1⟩ (b s)) = ρ (τ ⟨c'' s, hc'' s⟩ (b'' s)) := by
      rw [map_mul, htsρ, hτρ, hτρ, ← monomialTerm_mul, heq s]
    have hNle : Ns s ≤ G.sup Ns := Finset.le_sup hs
    have hmem : (ϖ ^ (G.sup Ns) * (scaledExponent ϖ n (c'' s) (b'' s)).1⁻¹, -(scaledExponent ϖ n (c'' s) (b'' s)).2) ∈ Q := by
      have h1 := hmul _ (hcst (ϖ ^ (G.sup Ns - Ns s)) (by rw [map_pow]; exact pow_le_one₀ zero_le' hϖ1)) _ (hNs s)
      have e1 : ϖ ^ (G.sup Ns - Ns s) * (ϖ ^ Ns s * (scaledExponent ϖ n (c'' s) (b'' s)).1⁻¹) = ϖ ^ (G.sup Ns) * (scaledExponent ϖ n (c'' s) (b'' s)).1⁻¹ := by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hNle]
      simpa [e1] using h1
    have hdt : ρ (ts * τ ⟨ϖ ^ M s, hM1⟩ (b s)) * monomialTerm eb (ϖ ^ (G.sup Ns) * (scaledExponent ϖ n (c'' s) (b'' s)).1⁻¹, -(scaledExponent ϖ n (c'' s) (b'' s)).2) =
        algebraMap k K' (pI : k) ^ (G.sup Ns) := by
      rw [hρeq, hτρ, ← monomialTerm_mul]
      have e2 : ((scaledExponent ϖ n (c'' s) (b'' s)).1 * (ϖ ^ (G.sup Ns) * (scaledExponent ϖ n (c'' s) (b'' s)).1⁻¹),
          (scaledExponent ϖ n (c'' s) (b'' s)).2 + -(scaledExponent ϖ n (c'' s) (b'' s)).2) = (ϖ ^ (G.sup Ns), (0 : Fin r → ℤ)) := by
        refine Prod.ext ?_ (by simp)
        simp only; field_simp
      rw [e2, monomialTerm_const, map_pow]
    obtain ⟨u, hu, hH⟩ := exists_eq_mul_one_add_of_residue_eq hB hBξ hA'B hρ hTA pI hP0 hz (t := ts * τ ⟨ϖ ^ M s, hM1⟩ (b s)) (t' := τ ⟨c'' s, hc'' s⟩ (b'' s))
      (by push_cast; exact A'.mul_mem htsA (hτA _ _)) (hτA _ _) hρeq (hQT _ hmem) hdt
    have hH' : monomialTerm e s * monomialTerm e (scaledExponent ϖ n (ϖ ^ M s) (b s)) = (ts : K) * monomialTerm e (scaledExponent ϖ n (ϖ ^ M s) (b s)) * (1 + u) := by
      rw [← monomialTerm_mul, heq s, ← hτK ⟨c'' s, hc'' s⟩, hH]; push_cast; rw [hτK]
    have hfin : monomialTerm e s = (ts : K) * (1 + u) := by
      have h0 := monomialTerm_ne_zero e hq0
      apply mul_right_cancel₀ h0
      rw [hH']; ring
    rw [hfin]
    exact B.mul_mem (hA'B htsA) (B.add_mem B.one_mem ((mem_closureIdeal_iff hBξ).1 hu).1)
  refine ⟨e, fun i => ⟨heξ i, heρ i⟩, fun q hq => ?_⟩
  obtain ⟨nn, c, hc, h1, h2⟩ := hgen q hq
  have hqe : q = (c * ∏ s ∈ G, s.1 ^ nn s, ∑ s ∈ G, nn s • s.2) := Prod.ext h1 h2
  rw [hqe, monomialTerm_mul_prod_pow]
  exact B.mul_mem (B.algebraMap_mem ⟨c, hc⟩) (Subalgebra.prod_mem _ fun s hs => B.pow_mem (key s hs) _)

end Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.ScaledExponents
