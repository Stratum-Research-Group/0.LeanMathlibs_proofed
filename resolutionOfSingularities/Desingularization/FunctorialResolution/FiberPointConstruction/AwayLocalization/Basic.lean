import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.GoodSetups.BaseChangeBasics
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.BigradedReesAlgebra
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
namespace Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.Basic
universe u

section

open TensorProduct

noncomputable section

variable {B KB B' KB' : Type u} [CommRing B] [CommRing KB] [CommRing B'] [CommRing KB'] [Algebra B KB]
  [Algebra B B'] [Algebra B' KB'] [Algebra KB KB'] [Algebra B KB'] [IsScalarTower B KB KB'] [IsScalarTower B B' KB']
  (s : B) [IsLocalization.Away s B'] [IsLocalization.Away (algebraMap B KB s) KB']

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.algebraMap_algebraMap_away (b : B) : algebraMap KB KB' (algebraMap B KB b) = algebraMap B KB' b :=
  (IsScalarTower.algebraMap_apply B KB KB' b).symm

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.algebraMap_away_algebraMap (b : B) : algebraMap B' KB' (algebraMap B B' b) = algebraMap B KB' b :=
  (IsScalarTower.algebraMap_apply B B' KB' b).symm

include s in
theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.exists_pow_smul_eq_zero_of_algebraMap_eq_zero (z : KB) (hz : algebraMap KB KB' z = 0) : ∃ n : ℕ, s ^ n • z = 0 := by
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (algebraMap B KB s)) KB' z).1 hz
  refine ⟨n, ?_⟩
  rw [Algebra.smul_def, map_pow]; exact hn

include s in
theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.exists_pow_mul_eq_algebraMap (y : KB') : ∃ (n : ℕ) (z : KB), algebraMap B KB' s ^ n * y = algebraMap KB KB' z := by
  obtain ⟨n, z, hz⟩ := IsLocalization.Away.surj (algebraMap B KB s) y
  refine ⟨n, z, ?_⟩
  rw [mul_comm, ← _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.algebraMap_algebraMap_away (KB := KB) (KB' := KB'), ← map_pow, map_pow]; exact hz

include s in
theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.exists_mul_pow_eq_algebraMap (b' : B') : ∃ (n : ℕ) (b : B), b' * algebraMap B B' s ^ n = algebraMap B B' b := by
  obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj s b'
  exact ⟨n, b, hb⟩

def _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.localizedSubmodule (N : Submodule B KB) : Submodule B' KB' where
  carrier := {y | ∃ n : ℕ, ∃ x ∈ N, algebraMap B KB' s ^ n * y = algebraMap KB KB' x}
  zero_mem' := ⟨0, 0, N.zero_mem, by simp⟩
  add_mem' := by
    rintro y1 y2 ⟨n1, x1, hx1, h1⟩ ⟨n2, x2, hx2, h2⟩
    refine ⟨n1 + n2, s ^ n2 • x1 + s ^ n1 • x2, N.add_mem (N.smul_mem _ hx1) (N.smul_mem _ hx2), ?_⟩
    have lalg : ∀ b : B, algebraMap KB KB' (algebraMap B KB b) = algebraMap B KB' b := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.algebraMap_algebraMap_away
    simp only [map_add, Algebra.smul_def, map_mul, map_pow, lalg]
    rw [← h1, ← h2]; ring
  smul_mem' := by
    rintro b' y ⟨n, x, hx, h⟩
    obtain ⟨m, b, hb⟩ := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.exists_mul_pow_eq_algebraMap s b'
    refine ⟨n + m, b • x, N.smul_mem _ hx, ?_⟩
    have lalg : ∀ b : B, algebraMap KB KB' (algebraMap B KB b) = algebraMap B KB' b := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.algebraMap_algebraMap_away
    have aalg : ∀ b : B, algebraMap B' KB' (algebraMap B B' b) = algebraMap B KB' b := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.algebraMap_away_algebraMap
    have hb' := congrArg (algebraMap B' KB') hb
    simp only [map_mul, map_pow, aalg] at hb'
    rw [Algebra.smul_def b' y, Algebra.smul_def b x, map_mul, lalg, ← h, ← hb']
    ring

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.algebraMap_mem_localizedSubmodule {N : Submodule B KB} {x : KB} (hx : x ∈ N) : algebraMap KB KB' x ∈ _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.localizedSubmodule (B' := B') s N :=
  ⟨0, x, hx, by simp⟩

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.localizedSubmodule_mul (N N' : Submodule B KB) :
    _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.localizedSubmodule (B' := B') (KB' := KB') s N * _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.localizedSubmodule s N' ≤ _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.localizedSubmodule s (N * N') := by
  refine Submodule.mul_le.2 ?_
  rintro y ⟨n, x, hx, e⟩ y' ⟨n', x', hx', e'⟩
  refine ⟨n + n', x * x', Submodule.mul_mem_mul hx hx', ?_⟩
  rw [map_mul, ← e, ← e']; ring

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.one_le_localizedSubmodule : (1 : Submodule B' KB') ≤ _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.localizedSubmodule s (1 : Submodule B KB) := by
  rw [Submodule.one_le]
  exact ⟨0, 1, Submodule.one_le.1 le_rfl, by simp⟩

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.localizedSubmodule_pow (N : Submodule B KB) : ∀ i : ℕ, _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.localizedSubmodule (B' := B') (KB' := KB') s N ^ i ≤ _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.localizedSubmodule s (N ^ i)
  | 0 => by rw [pow_zero, pow_zero]; exact _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.one_le_localizedSubmodule s
  | i + 1 => by
    rw [pow_succ, pow_succ]
    exact (mul_le_mul' (localizedSubmodule_pow N i) le_rfl).trans (_root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.localizedSubmodule_mul s _ _)

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.ofIdeal_map_le (I : Ideal B) :
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal (K := KB') (I.map (algebraMap B B')) ≤ _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.localizedSubmodule s (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal (K := KB) I) := by
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨⟨i, ⟨_, n, rfl⟩⟩, hi⟩ := (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers s) B').1 ha
  simp only at hi
  refine ⟨n, algebraMap B KB i, ⟨i, i.2, rfl⟩, ?_⟩
  change _ * algebraMap B' KB' a = _
  have lalg : ∀ b : B, algebraMap KB KB' (algebraMap B KB b) = algebraMap B KB' b := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.algebraMap_algebraMap_away
  have aalg : ∀ b : B, algebraMap B' KB' (algebraMap B B' b) = algebraMap B KB' b := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.algebraMap_away_algebraMap
  have hi' := congrArg (algebraMap B' KB') hi
  simp only [map_mul, map_pow, aalg] at hi'
  rw [lalg, ← hi']; ring

theorem _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.exists_pow_mul_eq_of_isIntegralOverSubmodule {W : Submodule B KB} {W' : Submodule B' KB'} (hW : ∀ i, W' ^ i ≤ _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.localizedSubmodule s (W ^ i)) {y : KB'}
    (hy : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule W' y) : ∃ (n : ℕ) (x : KB), _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralOverSubmodule W x ∧ algebraMap B KB' s ^ n * y = algebraMap KB KB' x := by
  classical
  obtain ⟨d, a, ha, he⟩ := hy
  have hc : ∀ i, ∃ n : ℕ, ∃ x ∈ W ^ i, algebraMap B KB' s ^ n * a i = algebraMap KB KB' x := fun i => hW i (ha i)
  choose na xa hxa hna using hc
  have lalg : ∀ b : B, algebraMap KB KB' (algebraMap B KB b) = algebraMap B KB' b := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.algebraMap_algebraMap_away
  obtain ⟨m, z, hz⟩ := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.exists_pow_mul_eq_algebraMap (KB := KB) s y
  set σ : KB' := algebraMap B KB' s with hσ
  set P : ℕ := m + ∑ i ∈ Finset.range (d + 2), na i with hP
  have hnaP : ∀ i ∈ Finset.range (d + 2), na i ≤ P := fun i hi =>
    (Finset.single_le_sum (fun j _ => Nat.zero_le (na j)) hi).trans (Nat.le_add_left _ _)
  have hmP : m ≤ P := Nat.le_add_right _ _
  set zz : KB := s ^ (P - m) • z with hzz
  have hzz' : σ ^ P * y = algebraMap KB KB' zz := by
    rw [hzz, Algebra.smul_def]; simp only [map_mul, map_pow, lalg]
    rw [← hσ, ← hz, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hmP]
  let c : ℕ → KB := fun i => s ^ (P * i - na i) • xa i
  have hcW : ∀ i, c i ∈ W ^ i := fun i => (W ^ i).smul_mem _ (hxa i)
  have hca : ∀ i ∈ Finset.range (d + 1), σ ^ (P * (i + 1)) * a (i + 1) = algebraMap KB KB' (c (i + 1)) := by
    intro i hi
    have h1 : na (i + 1) ≤ P * (i + 1) :=
      (hnaP (i + 1) (Finset.mem_range.2 (by simp at hi; omega))).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos i))
    simp only [c, Algebra.smul_def, map_mul, map_pow, lalg, ← hσ, ← hna]
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel h1]
  set E : KB := zz ^ (d + 1) + ∑ i ∈ Finset.range (d + 1), c (i + 1) * zz ^ (d - i) with hE
  have hE0 : algebraMap KB KB' E = 0 := by
    have h2 : σ ^ (P * (d + 1)) * (y ^ (d + 1) + ∑ i ∈ Finset.range (d + 1), a (i + 1) * y ^ (d - i)) = 0 := by
      rw [he, mul_zero]
    rw [← h2, hE, map_add, map_sum, mul_add, Finset.mul_sum, map_pow, ← hzz', mul_pow, ← pow_mul]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ d := by simp at hi; omega
    rw [map_mul, map_pow, ← hca i hi, ← hzz', mul_pow, ← pow_mul]
    have : P * (d + 1) = P * (i + 1) + P * (d - i) := by rw [← mul_add]; congr 1; omega
    rw [this, pow_add]; ring
  obtain ⟨q, hq⟩ := _root_.Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.exists_pow_smul_eq_zero_of_algebraMap_eq_zero (KB' := KB') s E hE0
  refine ⟨P + q, s ^ q • zz, ⟨d, fun i => s ^ (q * i) • c i, fun i => (W ^ i).smul_mem _ (hcW i), ?_⟩, ?_⟩
  · have key : ∀ i ∈ Finset.range (d + 1), (fun i => s ^ (q * i) • c i) (i + 1) * (s ^ q • zz) ^ (d - i) =
        s ^ (q * d) • (s ^ q • (c (i + 1) * zz ^ (d - i))) := by
      intro i hi
      have hi' : i ≤ d := by simp at hi; omega
      have he' : q * (i + 1) + q * (d - i) = q * d + q := by rw [← mul_add, ← Nat.mul_succ]; congr 1; omega
      simp only
      rw [smul_pow, smul_mul_smul_comm, smul_smul, ← pow_mul, ← pow_add, ← pow_add, he']
    have h0 : (s ^ q • zz) ^ (d + 1) = s ^ (q * d) • (s ^ q • zz ^ (d + 1)) := by
      rw [smul_pow, smul_smul, ← pow_mul, ← pow_add]; congr 2
    rw [Finset.sum_congr rfl key, ← Finset.smul_sum, ← Finset.smul_sum, h0, ← smul_add, ← smul_add, ← hE, hq,
      smul_zero]
  · rw [Algebra.smul_def]; simp only [map_mul, map_pow, lalg]; rw [← hσ, ← hzz', pow_add]; ring

end

end

end Desingularization.FunctorialResolution.FiberPointConstruction.AwayLocalization.Basic
