import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LogChartResidueDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.ResidueOfMonoidTerms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.UnitJacobianParameters
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.ChartMonomialTerms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LocalizationAtUnits
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem add_mem_span {R : Subalgebra vk.integer K} {T : Set K} {x z : K} (hx : x ∈ span R T) (hz : z ∈ span R T) :
    x + z ∈ span R T := by
  simp only [span, SetLike.mem_coe] at *; exact add_mem hx hz

theorem sub_mem_span {R : Subalgebra vk.integer K} {T : Set K} {x z : K} (hx : x ∈ span R T) (hz : z ∈ span R T) :
    x - z ∈ span R T := by
  simp only [span, SetLike.mem_coe] at *; exact sub_mem hx hz

theorem zero_mem_span (R : Subalgebra vk.integer K) (T : Set K) : (0 : K) ∈ span R T := by
  simp only [span, SetLike.mem_coe]; exact zero_mem _

theorem span_mono {R : Subalgebra vk.integer K} {T T' : Set K} (h : T ⊆ T') {x : K} (hx : x ∈ span R T) :
    x ∈ span R T' := by
  simp only [span, SetLike.mem_coe] at *; exact Submodule.span_mono h hx

def localizationAwaySubalgebra (L : Subalgebra vk.integer K) {u : K} (hu : u ∈ L) : Subalgebra vk.integer K where
  carrier := {x | ∃ n : ℕ, u ^ n * x ∈ L}
  mul_mem' := by
    rintro x z ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    have : u ^ (n + m) * (x * z) = (u ^ n * x) * (u ^ m * z) := by ring
    rw [this]; exact L.mul_mem hn hm
  one_mem' := ⟨0, by simpa using L.one_mem⟩
  add_mem' := by
    rintro x z ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    have : u ^ (n + m) * (x + z) = u ^ m * (u ^ n * x) + u ^ n * (u ^ m * z) := by ring
    rw [this]; exact L.add_mem (L.mul_mem (L.pow_mem hu m) hn) (L.mul_mem (L.pow_mem hu n) hm)
  zero_mem' := ⟨0, by simpa using L.zero_mem⟩
  algebraMap_mem' c := ⟨0, by simpa using L.algebraMap_mem c⟩
end

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {r c d s : ℕ}
variable {e : Fin r → Kˣ} {Q : Set (k × (Fin r → ℤ))} {y : Fin c → K} {W : Fin d → K}

theorem mul_mem_span {R : Subalgebra vk.integer K} {T : Set K} {a x : K} (ha : a ∈ R) (hx : x ∈ span R T) :
    a * x ∈ span R T := by
  simp only [span, SetLike.mem_coe] at *; exact Submodule.smul_mem _ (⟨a, ha⟩ : R) hx

def unitsSubmonoid (L R : Subalgebra vk.integer K) : Submonoid K where
  carrier := {w | w ∈ L ∧ IsUnitIn R w}
  one_mem' := ⟨L.one_mem, R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩
  mul_mem' := by
    rintro x z ⟨hx, hx1, hx2, hx3⟩ ⟨hz, hz1, hz2, hz3⟩
    exact ⟨L.mul_mem hx hz, R.mul_mem hx1 hz1, mul_ne_zero hx2 hz2, by rw [mul_inv]; exact R.mul_mem hx3 hz3⟩

def localizationAtUnits (L R : Subalgebra vk.integer K) : Subalgebra vk.integer K where
  carrier := {x | ∃ w ∈ unitsSubmonoid L R, w * x ∈ L}
  mul_mem' := by
    rintro x z ⟨w, hw, hn⟩ ⟨w', hw', hm⟩
    refine ⟨w * w', (unitsSubmonoid L R).mul_mem hw hw', ?_⟩
    have : w * w' * (x * z) = (w * x) * (w' * z) := by ring
    rw [this]; exact L.mul_mem hn hm
  add_mem' := by
    rintro x z ⟨w, hw, hn⟩ ⟨w', hw', hm⟩
    refine ⟨w * w', (unitsSubmonoid L R).mul_mem hw hw', ?_⟩
    have : w * w' * (x + z) = w' * (w * x) + w * (w' * z) := by ring
    rw [this]; exact L.add_mem (L.mul_mem hw'.1 hn) (L.mul_mem hw.1 hm)
  algebraMap_mem' c := ⟨1, (unitsSubmonoid L R).one_mem, by rw [one_mul]; exact L.algebraMap_mem c⟩

theorem le_localizationAtUnits (L R : Subalgebra vk.integer K) : L ≤ localizationAtUnits L R :=
  fun x hx => ⟨1, (unitsSubmonoid L R).one_mem, by rw [one_mul]; exact hx⟩

theorem localizationAtUnits_le {L R : Subalgebra vk.integer K} (h : L ≤ R) : localizationAtUnits L R ≤ R := by
  rintro x ⟨w, ⟨-, -, hw0, hwi⟩, hx⟩
  have : x = w⁻¹ * (w * x) := by rw [← mul_assoc, inv_mul_cancel₀ hw0, one_mul]
  rw [this]; exact R.mul_mem hwi (h hx)

theorem exists_monomialTerm_mul_prod_eq_algebraMap_mul_prod (e : Fin r → Kˣ) (g : Fin s → k × (Fin r → ℤ)) (hc0 : ∀ l, (g l).1 ≠ 0) (q : k × (Fin r → ℤ))
    (m : Fin s → ℤ) (hm : q.2 = ∑ l, m l • (g l).2) :
    ∃ κ : k, monomialTerm e q * ∏ l, monomialTerm e (g l) ^ (-m l).toNat = algebraMap k K κ * ∏ l, monomialTerm e (g l) ^ (m l).toNat := by
  set α : k := ∏ l, (g l).1 ^ (m l).toNat with hα
  have hα0 : α ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ (hc0 l)
  set β : k := q.1 * ∏ l, (g l).1 ^ (-m l).toNat with hβ
  have hI : monomialTerm e q * (∏ l, monomialTerm e (g l) ^ (-m l).toNat) * algebraMap k K α =
      algebraMap k K β * ∏ l, monomialTerm e (g l) ^ (m l).toNat := by
    have hf := ResidueSeparability.laurentMonomial_sum_smul_mul_prod_pow e (fun l => (g l).2) m
    rw [← hm] at hf
    have ht : ∀ q' : k × (Fin r → ℤ), monomialTerm e q' = algebraMap k K q'.1 * laurentMonomial e q'.2 := fun _ => rfl
    simp only [ht, hα, hβ, mul_pow, Finset.prod_mul_distrib, map_mul, map_prod, map_pow]
    linear_combination (algebraMap k K q.1 * (∏ l, algebraMap k K (g l).1 ^ (-m l).toNat) *
      ∏ l, algebraMap k K (g l).1 ^ (m l).toNat) * hf
  have hα' : algebraMap k K α ≠ 0 := (_root_.map_ne_zero _).2 hα0
  refine ⟨β * α⁻¹, ?_⟩
  rw [map_mul, map_inv₀, mul_right_comm, ← hI, mul_assoc, mul_inv_cancel₀ hα', mul_one]

theorem monomialTerm_mem_localizationAtUnits {R : Subalgebra vk.integer K} (g : Fin s → k × (Fin r → ℤ)) (hg : ∀ l, IsUnitIn R (monomialTerm e (g l)))
    {q : k × (Fin r → ℤ)} (hu : IsUnitIn R (monomialTerm e q)) (m : Fin s → ℤ) (hm : q.2 = ∑ l, m l • (g l).2) :
    monomialTerm e q ∈ localizationAtUnits (Algebra.adjoin vk.integer (Set.range (fun l => monomialTerm e (g l)) ∪ Set.range y ∪ Set.range W)) R := by
  set L := Algebra.adjoin vk.integer (Set.range (fun l => monomialTerm e (g l)) ∪ Set.range y ∪ Set.range W) with hLdef
  have hgL : ∀ l, monomialTerm e (g l) ∈ unitsSubmonoid L R := fun l => ⟨Algebra.subset_adjoin (Or.inl (Or.inl ⟨l, rfl⟩)), hg l⟩
  have hc0 : ∀ l, (g l).1 ≠ 0 := fun l h0 => (hg l).2.1 (by simp [monomialTerm, h0])
  obtain ⟨κ, hκ⟩ := exists_monomialTerm_mul_prod_eq_algebraMap_mul_prod e g hc0 q m hm
  have hVm : ∏ l, monomialTerm e (g l) ^ (-m l).toNat ∈ unitsSubmonoid L R :=
    Submonoid.prod_mem _ fun l _ => Submonoid.pow_mem _ (hgL l) _
  have hVp : ∏ l, monomialTerm e (g l) ^ (m l).toNat ∈ unitsSubmonoid L R :=
    Submonoid.prod_mem _ fun l _ => Submonoid.pow_mem _ (hgL l) _
  rcases le_total (vk κ) 1 with h1 | h1
  · refine ⟨_, hVm, ?_⟩
    rw [mul_comm, hκ]
    exact L.mul_mem (L.algebraMap_mem (⟨κ, h1⟩ : vk.integer)) hVp.1
  · have h0 : κ ≠ 0 := fun h0 => by rw [h0, map_zero] at h1; exact absurd h1 (by simp)
    have h2 : vk κ⁻¹ ≤ 1 := by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h1
    have hκR : algebraMap k K κ ∈ R := by
      have h3 : algebraMap k K κ = monomialTerm e q * (∏ l, monomialTerm e (g l) ^ (-m l).toNat) *
          (∏ l, monomialTerm e (g l) ^ (m l).toNat)⁻¹ := by rw [hκ, mul_inv_cancel_right₀ hVp.2.2.1]
      rw [h3]; exact R.mul_mem (R.mul_mem hu.1 hVm.2.1) hVp.2.2.2
    have hκU : algebraMap k K κ⁻¹ ∈ unitsSubmonoid L R :=
      ⟨L.algebraMap_mem (⟨κ⁻¹, h2⟩ : vk.integer), R.algebraMap_mem (⟨κ⁻¹, h2⟩ : vk.integer),
        (_root_.map_ne_zero _).2 (inv_ne_zero h0), by rw [map_inv₀, inv_inv]; exact hκR⟩
    refine ⟨_, (unitsSubmonoid L R).mul_mem hκU hVm, ?_⟩
    rw [mul_assoc, mul_comm _ (monomialTerm e q), hκ, ← mul_assoc, ← map_mul, inv_mul_cancel₀ h0, map_one, one_mul]
    exact hVp.1

theorem exists_eq_add_mem_span_mem_localizationAtUnits {R : Subalgebra vk.integer K} (hPR : monoidTermAlgebra (vk := vk) e Q y W ≤ R) (g : Fin s → k × (Fin r → ℤ))
    (hg : ∀ l, IsUnitIn R (monomialTerm e (g l)))
    (hgen : ∀ q ∈ Q, IsUnitIn R (monomialTerm e q) → ∃ m : Fin s → ℤ, q.2 = ∑ l, m l • (g l).2)
    {z : K} (hz : z ∈ monoidTermAlgebra (vk := vk) e Q y W) :
    ∃ z₁ z₂ : K, z = z₁ + z₂ ∧ z₁ ∈ span R {f | ∃ q ∈ Q, ¬ IsUnitIn R (monomialTerm e q) ∧ f = monomialTerm e q} ∧
      z₂ ∈ localizationAtUnits (Algebra.adjoin vk.integer (Set.range (fun l => monomialTerm e (g l)) ∪ Set.range y ∪ Set.range W)) R := by
  set L := Algebra.adjoin vk.integer (Set.range (fun l => monomialTerm e (g l)) ∪ Set.range y ∪ Set.range W) with hLdef
  have hLR : L ≤ R := by
    refine Algebra.adjoin_le ?_
    rintro x ((⟨l, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · exact (hg l).1
    · exact hPR (Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩)))
    · exact hPR (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩))
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with (⟨q, hq, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · by_cases hu : IsUnitIn R (monomialTerm e q)
      · obtain ⟨m, hm⟩ := hgen q hq hu
        exact ⟨0, _, (zero_add _).symm, zero_mem_span _ _, monomialTerm_mem_localizationAtUnits g hg hu m hm⟩
      · exact ⟨_, 0, (add_zero _).symm, Submodule.subset_span ⟨q, hq, hu, rfl⟩, Subalgebra.zero_mem _⟩
    · exact ⟨0, _, (zero_add _).symm, zero_mem_span _ _,
        le_localizationAtUnits _ _ (Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩)))⟩
    · exact ⟨0, _, (zero_add _).symm, zero_mem_span _ _, le_localizationAtUnits _ _ (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩))⟩
  | algebraMap a => exact ⟨0, _, (zero_add _).symm, zero_mem_span _ _, Subalgebra.algebraMap_mem _ a⟩
  | add x z _ _ ihx ihz =>
    obtain ⟨x₁, x₂, hxe, h1, h2⟩ := ihx
    obtain ⟨z₁, z₂, hze, h1', h2'⟩ := ihz
    exact ⟨x₁ + z₁, x₂ + z₂, by rw [hxe, hze]; ring, add_mem_span h1 h1', Subalgebra.add_mem _ h2 h2'⟩
  | mul x z _ hz ihx ihz =>
    obtain ⟨x₁, x₂, hxe, h1, h2⟩ := ihx
    obtain ⟨z₁, z₂, hze, h1', h2'⟩ := ihz
    refine ⟨z * x₁ + x₂ * z₁, x₂ * z₂, ?_, add_mem_span (mul_mem_span (hPR hz) h1) (mul_mem_span (localizationAtUnits_le hLR h2) h1'),
      Subalgebra.mul_mem _ h2 h2'⟩
    calc x * z = (x₁ + x₂) * z := by rw [← hxe]
      _ = z * x₁ + x₂ * z := by ring
      _ = z * x₁ + x₂ * (z₁ + z₂) := by rw [← hze]
      _ = z * x₁ + x₂ * z₁ + x₂ * z₂ := by ring

theorem mem_span_nonunit_terms_of_mem_nonunitsIn (_hL : LogMonomialsLinearIndependent (k := k) e Q y W) {R : Subalgebra vk.integer K} (hPR : monoidTermAlgebra (vk := vk) e Q y W ≤ R)
    (hloc : span R (nonunitsIn R) = nonunitsIn R) (g : Fin s → k × (Fin r → ℤ)) (hg : ∀ l, IsUnitIn R (monomialTerm e (g l)))
    (hgen : ∀ q ∈ Q, IsUnitIn R (monomialTerm e q) → ∃ m : Fin s → ℤ, q.2 = ∑ l, m l • (g l).2)
    {z : K} (hz : z ∈ monoidTermAlgebra (vk := vk) e Q y W) (hzN : z ∈ nonunitsIn R) :
    z ∈ span R ({f | ∃ q ∈ Q, ¬ IsUnitIn R (monomialTerm e q) ∧ f = monomialTerm e q} ∪
      {x | x ∈ Algebra.adjoin vk.integer (Set.range (fun l => monomialTerm e (g l)) ∪ Set.range y ∪ Set.range W) ∧
        x ∈ nonunitsIn R}) := by
  obtain ⟨z₁, pz, rfl, h1, ⟨w, hw, hn⟩⟩ := exists_eq_add_mem_span_mem_localizationAtUnits hPR g hg hgen hz
  have hT1 : {f | ∃ q ∈ Q, ¬ IsUnitIn R (monomialTerm e q) ∧ f = monomialTerm e q} ⊆ nonunitsIn R := by
    rintro _ ⟨q, hq, hna, rfl⟩
    exact ⟨hPR (Algebra.subset_adjoin (Or.inl (Or.inl ⟨q, hq, rfl⟩))), hna⟩
  have hd : z₁ ∈ nonunitsIn R := by rw [← hloc]; exact span_mono hT1 h1
  have hpz : pz ∈ nonunitsIn R := by
    rw [← hloc]
    have : pz = (z₁ + pz) - z₁ := by ring
    rw [this]; rw [← hloc] at hd hzN
    exact sub_mem_span hzN hd
  have hw' : w * pz ∈ nonunitsIn R := by
    rw [← hloc]
    exact JacobianParameters.mul_mem_span hw.2.1 hpz
  have hsplit : pz = w⁻¹ * (w * pz) := by rw [← mul_assoc, inv_mul_cancel₀ hw.2.2.1, one_mul]
  refine add_mem_span (span_mono Set.subset_union_left h1) ?_
  rw [hsplit]
  exact JacobianParameters.mul_mem_span hw.2.2.2 (Or.inr ⟨hn, hw'⟩)
end
end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LocalizationAtUnits
