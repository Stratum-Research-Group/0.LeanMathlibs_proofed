import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.BoundaryCharts.NormalizedBlowupDefs
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.IntegrallyClosedLocalization
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions

namespace UnitFractions

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators Polynomial

universe u

variable {k L : Type u} [CommRing k] [Field L] [Algebra k L]

theorem isUnitIn_mul {R : Subalgebra k L} {x y : L} (hx : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R x) (hy : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R y) :
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (x * y) :=
  ⟨R.mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact R.mul_mem hx.2.2 hy.2.2⟩

theorem isUnitIn_one (R : Subalgebra k L) : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (1 : L) :=
  ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

theorem isUnitIn_pow {R : Subalgebra k L} {x : L} (hx : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R x) (n : ℕ) :
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isUnitIn_one R
  | succ n ih => rw [pow_succ]; exact isUnitIn_mul ih hx

def unitFractions (B R : Subalgebra k L) : Subalgebra k L where
  carrier := {h | ∃ b ∈ B, ∃ w ∈ B, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R w ∧ h = b / w}
  mul_mem' := by
    rintro _ _ ⟨a, ha, s, hs, hsu, rfl⟩ ⟨b, hb, t, ht, htu, rfl⟩
    exact ⟨a * b, B.mul_mem ha hb, s * t, B.mul_mem hs ht, isUnitIn_mul hsu htu, by rw [div_mul_div_comm]⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, s, hs, hsu, rfl⟩ ⟨b, hb, t, ht, htu, rfl⟩
    exact ⟨a * t + s * b, B.add_mem (B.mul_mem ha ht) (B.mul_mem hs hb), s * t, B.mul_mem hs ht,
      isUnitIn_mul hsu htu, by rw [div_add_div _ _ hsu.2.1 htu.2.1]⟩
  algebraMap_mem' r := ⟨algebraMap k L r, B.algebraMap_mem r, 1, B.one_mem, isUnitIn_one R, by rw [div_one]⟩

theorem exists_mul_mem_of_mem_adjoin {D : Subalgebra k L} (M : Submonoid L) (hMD : ∀ s ∈ M, s ∈ D) {S : Set L}
    (hS : ∀ x ∈ S, ∃ s ∈ M, s * x ∈ D) {x : L} (hx : x ∈ Algebra.adjoin k S) :
    ∃ s ∈ M, s * x ∈ D := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap r => exact ⟨1, M.one_mem, by rw [one_mul]; exact D.algebraMap_mem r⟩
  | add x y _ _ a b =>
    obtain ⟨s, hs, hsx⟩ := a
    obtain ⟨t, ht, hty⟩ := b
    refine ⟨s * t, M.mul_mem hs ht, ?_⟩
    have e : s * t * (x + y) = (s * x) * t + (t * y) * s := by ring
    rw [e]; exact D.add_mem (D.mul_mem hsx (hMD t ht)) (D.mul_mem hty (hMD s hs))
  | mul x y _ _ a b =>
    obtain ⟨s, hs, hsx⟩ := a
    obtain ⟨t, ht, hty⟩ := b
    refine ⟨s * t, M.mul_mem hs ht, ?_⟩
    have e : s * t * (x * y) = (s * x) * (t * y) := by ring
    rw [e]; exact D.mul_mem hsx hty

theorem exists_isIntegral_mul_of_isIntegral {C D : Subalgebra k L} (M : Submonoid L) (hMD : ∀ s ∈ M, s ∈ D)
    (hC : ∀ c ∈ C, ∃ s ∈ M, s * c ∈ D) {x : L} (hx : IsIntegral C x) :
    ∃ s ∈ M, IsIntegral D (s * x) := by
  obtain ⟨p, hpm, hp⟩ := hx
  have hc : ∀ i, ∃ s ∈ M, s * (p.coeff i : L) ∈ D := fun i => hC _ (p.coeff i).2
  choose m hmM hm using hc
  set n := p.natDegree with hn
  set s := (Finset.range (n + 1)).prod m with hs
  have hsM : s ∈ M := Submonoid.prod_mem M (fun i _ => hmM i)
  have hsc : ∀ i ≤ n, s * (p.coeff i : L) ∈ D := by
    intro i hi
    have hmem : i ∈ Finset.range (n + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hi)
    rw [hs, ← Finset.mul_prod_erase _ _ hmem, mul_comm (m i), mul_assoc]
    exact D.mul_mem (hMD _ (Submonoid.prod_mem M fun j _ => hmM j)) (hm i)
  set P : L[X] := p.map (algebraMap C L) with hPdef
  have hP0 : aeval x P = 0 := by rw [hPdef, aeval_map_algebraMap, aeval_def]; exact hp
  have hPm : P.Monic := hpm.map _
  have hPn : P.natDegree = n := hpm.natDegree_map _
  set q := scaleRoots P s with hqdef
  have hq0 : aeval (s * x) q = 0 := by
    have := scaleRoots_aeval_eq_zero (p := P) (r := s) hP0
    simpa only [Algebra.algebraMap_self, RingHom.id_apply] using this
  have hqm : q.Monic := (monic_scaleRoots_iff s).2 hPm
  have hcoef : ∀ i, q.coeff i ∈ D := by
    intro i
    rw [hqdef, coeff_scaleRoots, hPn, hPdef, coeff_map]
    rcases lt_trichotomy i n with hi | hi | hi
    · obtain ⟨d, hd⟩ : ∃ d, n - i = d + 1 := ⟨n - i - 1, by omega⟩
      rw [hd]
      have e : algebraMap C L (p.coeff i) * s ^ (d + 1) = (s * (p.coeff i : L)) * s ^ d := by
        rw [pow_succ]; change (p.coeff i : L) * (s ^ d * s) = _; ring
      rw [e]
      exact D.mul_mem (hsc i hi.le) (D.pow_mem (hMD s hsM) d)
    · rw [hi, hn, hpm.coeff_natDegree]; simp
    · rw [coeff_eq_zero_of_natDegree_lt hi]; simp
  have hl : q ∈ lifts (algebraMap D L) := by
    rw [lifts_iff_coeff_lifts]
    intro i
    exact ⟨⟨_, hcoef i⟩, rfl⟩
  obtain ⟨q', hq', -, hq'm⟩ := lifts_and_natDegree_eq_and_monic hl hqm
  refine ⟨s, hsM, q', hq'm, ?_⟩
  rw [← eval_map, hq', ← coe_aeval_eq_eval]
  exact hq0

end UnitFractions

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
