import Desingularization.FunctorialResolution.JetTubes.JetSetup.PatchAtlas.Defs
import Desingularization.Statements
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.JetTubes.ChartSubalgebras

open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra

variable {k L : Type u} [Field k] [Field L] [Algebra k L]

theorem isIntegrallyClosed_of_normal {R : Subalgebra k L} (hR : Desingularization.SemistableReduction.BirationalAlgebra.IsNormal R) : IsIntegrallyClosed R := by
  rw [isIntegrallyClosed_iff (FractionRing R)]
  intro x hx
  have hinj : Function.Injective (Algebra.ofId R L) := Subtype.val_injective
  let φ : FractionRing R →ₐ[R] L := IsFractionRing.liftAlgHom (K := FractionRing R) hinj
  have hmem : φ x ∈ R := hR _ (hx.map φ)
  refine ⟨⟨φ x, hmem⟩, ?_⟩
  apply (φ : FractionRing R →+* L).injective
  change φ (algebraMap R (FractionRing R) ⟨φ x, hmem⟩) = φ x
  rw [AlgHom.commutes]
  rfl

def powerQuotients (R : Subalgebra k L) {s : L} (hs : s ∈ R) : Subalgebra k L where
  carrier := {x | ∃ n : ℕ, s ^ n * x ∈ R}
  mul_mem' := by
    rintro x y ⟨n, hn⟩ ⟨n', hn'⟩
    refine ⟨n + n', ?_⟩
    have : s ^ (n + n') * (x * y) = (s ^ n * x) * (s ^ n' * y) := by ring
    rw [this]
    exact R.mul_mem hn hn'
  add_mem' := by
    rintro x y ⟨n, hn⟩ ⟨n', hn'⟩
    refine ⟨n + n', ?_⟩
    have : s ^ (n + n') * (x + y) = s ^ n' * (s ^ n * x) + s ^ n * (s ^ n' * y) := by ring
    rw [this]
    exact R.add_mem (R.mul_mem (R.pow_mem hs _) hn) (R.mul_mem (R.pow_mem hs _) hn')
  algebraMap_mem' c := ⟨0, by rw [pow_zero, one_mul]; exact R.algebraMap_mem c⟩

theorem le_away (R : Subalgebra k L) (s : L) : R ≤ Desingularization.SemistableReduction.BirationalAlgebra.away R s := by
  intro x hx
  show x ∈ Algebra.adjoin k ((R : Set L) ∪ {s⁻¹})
  exact Algebra.subset_adjoin (Or.inl hx)

theorem inv_mem_away (R : Subalgebra k L) (s : L) : s⁻¹ ∈ Desingularization.SemistableReduction.BirationalAlgebra.away R s := by
  show s⁻¹ ∈ Algebra.adjoin k ((R : Set L) ∪ {s⁻¹})
  exact Algebra.subset_adjoin (Or.inr rfl)

theorem away_le_powerQuotients {R : Subalgebra k L} {s : L} (hs : s ∈ R) (h0 : s ≠ 0) : Desingularization.SemistableReduction.BirationalAlgebra.away R s ≤ powerQuotients R hs := by
  show Algebra.adjoin k ((R : Set L) ∪ {s⁻¹}) ≤ powerQuotients R hs
  rw [Algebra.adjoin_le_iff]
  rintro x (hx | hx)
  · show ∃ n : ℕ, s ^ n * x ∈ R
    exact ⟨0, by rw [pow_zero, one_mul]; exact hx⟩
  · rw [Set.mem_singleton_iff] at hx
    subst hx
    show ∃ n : ℕ, s ^ n * s⁻¹ ∈ R
    exact ⟨1, by rw [pow_one, mul_inv_cancel₀ h0]; exact R.one_mem⟩

theorem mem_away_iff {R : Subalgebra k L} {s : L} (hs : s ∈ R) (h0 : s ≠ 0) {x : L} :
    x ∈ Desingularization.SemistableReduction.BirationalAlgebra.away R s ↔ ∃ n : ℕ, s ^ n * x ∈ R := by
  constructor
  · intro hx
    exact away_le_powerQuotients hs h0 hx
  · rintro ⟨n, hn⟩
    have hx : x = s⁻¹ ^ n * (s ^ n * x) := by
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ h0, one_pow, one_mul]
    rw [hx]
    exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (inv_mem_away R s) n) (le_away R s hn)

theorem normal_away {R : Subalgebra k L} (hR : Desingularization.SemistableReduction.BirationalAlgebra.IsNormal R) {s : L} (hs : s ∈ R) : Desingularization.SemistableReduction.BirationalAlgebra.IsNormal (Desingularization.SemistableReduction.BirationalAlgebra.away R s) := by
  intro x hx
  by_cases h0 : s = 0
  · have e : Desingularization.SemistableReduction.BirationalAlgebra.away R s = R := by
      refine le_antisymm ?_ (le_away R s)
      show Algebra.adjoin k ((R : Set L) ∪ {s⁻¹}) ≤ R
      rw [Algebra.adjoin_le_iff]
      rintro y (hy | hy)
      · exact hy
      · rw [Set.mem_singleton_iff] at hy
        rw [hy, h0, inv_zero]
        exact R.zero_mem
    rw [e] at hx ⊢
    exact hR x hx
  obtain ⟨p, hpm, hpx⟩ := hx
  have hc : ∀ i, ∃ n : ℕ, s ^ n * (p.coeff i : L) ∈ R := fun i =>
    (mem_away_iff hs h0).1 (p.coeff i).2
  choose n hn using hc
  set d := p.natDegree with hd
  set m := ∑ i ∈ Finset.range (d + 1), n i with hm
  have hnm : ∀ i, i ≤ d → n i ≤ m := fun i hi =>
    Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
  have hpow : ∀ i, i ≤ d → s ^ m * (p.coeff i : L) ∈ R := by
    intro i hi
    have h : s ^ m * (p.coeff i : L) = s ^ (m - n i) * (s ^ n i * p.coeff i) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (hnm i hi)]
    rw [h]
    exact R.mul_mem (R.pow_mem hs _) (hn i)
  let t : Desingularization.SemistableReduction.BirationalAlgebra.away R s := ⟨s ^ m, Subalgebra.pow_mem _ (le_away R s hs) m⟩
  have hqx : Polynomial.eval₂ (algebraMap (Desingularization.SemistableReduction.BirationalAlgebra.away R s) L) (s ^ m * x) (p.scaleRoots t) = 0 :=
    Polynomial.scaleRoots_eval₂_eq_zero (s := t) _ hpx
  have hqm : (p.scaleRoots t).Monic := (Polynomial.monic_scaleRoots_iff t).2 hpm
  let ι : R →+* Desingularization.SemistableReduction.BirationalAlgebra.away R s := (Subalgebra.inclusion (le_away R s)).toRingHom
  have hql : p.scaleRoots t ∈ Polynomial.lifts ι := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    have hval : (((p.scaleRoots t).coeff i : Desingularization.SemistableReduction.BirationalAlgebra.away R s) : L) ∈ R := by
      rw [Polynomial.coeff_scaleRoots]
      rcases lt_trichotomy i d with hi | hi | hi
      · obtain ⟨j, hj⟩ : ∃ j, d - i = j + 1 := ⟨d - i - 1, by omega⟩
        rw [hj, pow_succ]
        have h : ((p.coeff i * (t ^ j * t) : Desingularization.SemistableReduction.BirationalAlgebra.away R s) : L)
            = (s ^ m) ^ j * (s ^ m * (p.coeff i : L)) := by
          simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, t]
          ring
        rw [h]
        exact R.mul_mem (R.pow_mem (R.pow_mem hs _) _) (hpow i hi.le)
      · rw [hi, Nat.sub_self, pow_zero, mul_one]
        have h1 : p.coeff d = 1 := hpm
        rw [h1]
        exact R.one_mem
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi, zero_mul]
        exact R.zero_mem
    exact ⟨⟨_, hval⟩, Subtype.ext rfl⟩
  obtain ⟨q, hqmap, -, hqmon⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hql hqm
  have hint : IsIntegral R (s ^ m * x) := by
    refine ⟨q, hqmon, ?_⟩
    rw [← hqx, ← hqmap, Polynomial.eval₂_map]
    rfl
  exact (mem_away_iff hs h0).2 ⟨m, hR _ hint⟩

end Desingularization.FunctorialResolution.JetTubes.ChartSubalgebras
