import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientDescent
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.SubalgebraLocalization
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightIdealGenerators
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

def homogeneousGeneratorsOfWeightMod {j : ℕ} (G : TorusGrading k K (j + 1)) (A : Subalgebra k K) (r : ℕ) (l : ℤ) : Set K :=
  {g | g ∈ A ∧ ∃ (m : Fin (j + 1) → ℤ) (n : ℤ), g ∈ G.pc m ∧ m (Fin.last j) = l + n * r}

theorem pow_mem_piece_nsmul {j : ℕ} (G : TorusGrading k K j) {x : K} {m : Fin j → ℤ} (hx : x ∈ G.pc m) :
    ∀ n : ℕ, x ^ n ∈ G.pc (n • m) := by
  intro n
  induction n with
  | zero => simpa using G.one
  | succ n ih =>
    rw [pow_succ, succ_nsmul]
    exact G.mul _ _ _ _ ih hx

theorem zpow_mem_piece_zsmul {j : ℕ} (G : TorusGrading k K j) {x : K} {m : Fin j → ℤ} (hx : x ∈ G.pc m) :
    ∀ n : ℤ, x ^ n ∈ G.pc (n • m) := by
  intro n
  cases n with
  | ofNat n => simpa using pow_mem_piece_nsmul G hx n
  | negSucc n =>
    rw [zpow_negSucc, negSucc_zsmul]
    exact G.inv _ _ (pow_mem_piece_nsmul G hx (n + 1))

theorem isUnitIn_mul {R : Subalgebra k K} {x y : K} (hx : IsUnitIn R x) (hy : IsUnitIn R y) : IsUnitIn R (x * y) :=
  ⟨mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact mul_mem hx.2.2 hy.2.2⟩

theorem zpow_mem_of_isUnitIn {R : Subalgebra k K} {u : K} (hu : IsUnitIn R u) : ∀ n : ℤ, u ^ n ∈ R := by
  intro n
  cases n with
  | ofNat n => simpa using pow_mem hu.1 n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow]
    exact pow_mem hu.2.2 _

theorem mem_spanIn_singleton_iff {L : Subalgebra k K} {x g : K} : x ∈ spanIn L {g} ↔ ∃ c ∈ L, x = c * g := by
  change x ∈ Submodule.span L {g} ↔ _
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨⟨c, hc⟩, rfl⟩

theorem mem_setOf_mem_piece_snoc {j : ℕ} (G : TorusGrading k K (j + 1)) {R : Subalgebra k K} {f : K} {m : Fin (j + 1) → ℤ} {l : ℤ}
    (hf : f ∈ R) (hm : f ∈ G.pc m) (hl : m (Fin.last j) = l) :
    f ∈ {f | f ∈ R ∧ ∃ d : Fin j → ℤ, f ∈ G.pc (Fin.snoc d l)} := by
  refine ⟨hf, Fin.init m, ?_⟩
  rw [← hl, Fin.snoc_init_self]
  exact hm

theorem isGeneratedOn_weightIdeal [FaithfulSMul k K] (hG : GradingProperties k) {j : ℕ} (G : TorusGrading k K (j + 1)) {A : Subalgebra k K}
    (hA : G.IsHomogeneous A) {r : ℕ} (hr : 0 < r)
    (hu : ∀ R ∈ spec A, ∃ (u : K) (m : Fin (j + 1) → ℤ), IsUnitIn R u ∧ u ∈ G.pc m ∧ m (Fin.last j) = r) (l : ℤ) :
    IsGeneratedOn A (weightIdeal G l) (homogeneousGeneratorsOfWeightMod G A r l) := by
  refine ⟨fun g hg => hg.1, fun R hR => ?_⟩
  obtain ⟨q, hq, rfl⟩ := hR
  have hAR : A ≤ localizationAt A q := MonomialIdealLocalization.le_localizationAt A q
  apply le_antisymm
  · intro x hx
    refine (Submodule.span_le.mpr ?_ : Submodule.span (localizationAt A q)
      {f | f ∈ localizationAt A q ∧ ∃ d : Fin j → ℤ, f ∈ G.pc (Fin.snoc d l)} ≤ Submodule.span (localizationAt A q) (homogeneousGeneratorsOfWeightMod G A r l)) hx
    rintro f ⟨hfR, d, hd⟩
    obtain ⟨h, hhA, ⟨m, hm⟩, hhU, hhf⟩ := hG.denom (S := {1}) (x := f) hA ⟨q, hq, rfl⟩
      (by rintro _ rfl; exact ⟨0, G.one⟩) ⟨_, hd⟩
      (mem_spanIn_singleton_iff.2 ⟨f, hfR, (mul_one f).symm⟩)
    have hhf' : h * f ∈ A := by
      obtain ⟨c, hc, he⟩ := mem_spanIn_singleton_iff.1 hhf
      rw [he, mul_one]
      exact hc
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    have hg : h ^ (r' + 1) * f ∈ homogeneousGeneratorsOfWeightMod G A (r' + 1) l := by
      refine ⟨?_, (r' + 1) • m + Fin.snoc d l, m (Fin.last j), G.mul _ _ _ _ (pow_mem_piece_nsmul G hm _) hd, ?_⟩
      · rw [pow_succ, mul_assoc]
        exact mul_mem (pow_mem hhA _) hhf'
      · rw [Pi.add_apply, Pi.smul_apply, Fin.snoc_last, nsmul_eq_mul]
        push_cast
        ring
    have hinv : (h⁻¹) ^ (r' + 1) ∈ localizationAt A q := pow_mem hhU.2.2 _
    have e : f = (h⁻¹) ^ (r' + 1) * (h ^ (r' + 1) * f) := by
      rw [inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hhU.2.1), one_mul]
    rw [e]
    exact Submodule.smul_mem _ (⟨_, hinv⟩ : localizationAt A q) (Submodule.subset_span hg)
  · intro x hx
    refine (Submodule.span_le.mpr ?_ : Submodule.span (localizationAt A q) (homogeneousGeneratorsOfWeightMod G A r l) ≤ Submodule.span (localizationAt A q)
      {f | f ∈ localizationAt A q ∧ ∃ d : Fin j → ℤ, f ∈ G.pc (Fin.snoc d l)}) hx
    rintro g ⟨hgA, m, n, hm, hml⟩
    obtain ⟨u, mu, hU, hum, hul⟩ := hu _ ⟨q, hq, rfl⟩
    have hw : u ^ (-n) ∈ localizationAt A q := zpow_mem_of_isUnitIn hU _
    have hgw := mem_setOf_mem_piece_snoc G (l := l) (mul_mem (hAR hgA) hw) (G.mul _ _ _ _ hm (zpow_mem_piece_zsmul G hum (-n)))
      (by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hml, hul]; ring)
    have e : g = u ^ n * (g * u ^ (-n)) := by
      rw [zpow_neg, mul_left_comm, mul_inv_cancel₀ (zpow_ne_zero _ hU.2.1), mul_one]
    rw [e]
    exact Submodule.smul_mem _ (⟨_, zpow_mem_of_isUnitIn hU n⟩ : localizationAt A q) (Submodule.subset_span hgw)
end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightIdealGenerators
