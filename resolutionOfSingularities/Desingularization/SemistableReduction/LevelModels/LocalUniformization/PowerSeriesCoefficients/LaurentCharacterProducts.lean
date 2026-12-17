import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.TermSpan
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.HomogeneousLogCoordinates
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsHomogeneousLogCoord Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {i : K →ₐ[k] K'} {μ : K'}

section
variable {r c : ℕ} (e : Fin r → K'ˣ) (y : Fin c → K') (ν : K') (hy0 : ∀ j, y j ≠ 0) (hν0 : ν ≠ 0)
include hy0 hν0
theorem laurentCharacter_nsmul (x : ExponentLattice r c) (n : ℕ) : laurentCharacter e y ν (n • x) = laurentCharacter e y ν x ^ n := by
  induction n with
  | zero => simp [laurentCharacter_zero]
  | succ n ih => rw [succ_nsmul, laurentCharacter_add e y ν hy0 hν0, ih, pow_succ]
theorem laurentCharacter_sum {ι : Type*} (s : Finset ι) (f : ι → ExponentLattice r c) : laurentCharacter e y ν (∑ j ∈ s, f j) = ∏ j ∈ s, laurentCharacter e y ν (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [laurentCharacter_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, laurentCharacter_add e y ν hy0 hν0, ih]
end

theorem pow_nsmul_mem_extendedExponentMonoid {r c m : ℕ} {t : Fin m → Fin r → kˣ} {x : k × ExponentLattice r c} (hx : x ∈ extendedExponentMonoid (GlobalPrincipalization.polytopeMonoid vk t) c) (n : ℕ) :
    ((x.1 ^ n, n • x.2) : k × ExponentLattice r c) ∈ extendedExponentMonoid (GlobalPrincipalization.polytopeMonoid vk t) c := by
  induction n with
  | zero => simpa using one_zero_mem_extendedExponentMonoid (vk := vk) c t
  | succ n ih =>
    have := mul_add_mem_extendedExponentMonoid ih hx
    rwa [← pow_succ, ← succ_nsmul] at this

theorem prod_sum_mem_extendedExponentMonoid {r c m : ℕ} {t : Fin m → Fin r → kˣ} {ι : Type*} (s : Finset ι) (f : ι → k × ExponentLattice r c)
    (hf : ∀ j ∈ s, f j ∈ extendedExponentMonoid (GlobalPrincipalization.polytopeMonoid vk t) c) : ((∏ j ∈ s, (f j).1, ∑ j ∈ s, (f j).2) : k × ExponentLattice r c) ∈ extendedExponentMonoid (GlobalPrincipalization.polytopeMonoid vk t) c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_zero_mem_extendedExponentMonoid (vk := vk) c t
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact mul_add_mem_extendedExponentMonoid (hf a (Finset.mem_insert_self a s)) (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

section
variable {r c : ℕ} (e : Fin r → K'ˣ) (y : Fin c → K') (ν : K') (hy0 : ∀ j, y j ≠ 0) (hν0 : ν ≠ 0)
include hy0 hν0
theorem term_laurentCharacter_pow (x : k × ExponentLattice r c) (n : ℕ) : term (laurentCharacter e y ν) (x.1 ^ n, n • x.2) = term (laurentCharacter e y ν) x ^ n := by
  show algebraMap k K' (x.1 ^ n) * laurentCharacter e y ν (n • x.2) = (algebraMap k K' x.1 * laurentCharacter e y ν x.2) ^ n
  rw [map_pow, laurentCharacter_nsmul e y ν hy0 hν0, mul_pow]
theorem term_laurentCharacter_prod {ι : Type*} (s : Finset ι) (f : ι → k × ExponentLattice r c) :
    term (laurentCharacter e y ν) (∏ j ∈ s, (f j).1, ∑ j ∈ s, (f j).2) = ∏ j ∈ s, term (laurentCharacter e y ν) (f j) := by
  show algebraMap k K' (∏ j ∈ s, (f j).1) * laurentCharacter e y ν (∑ j ∈ s, (f j).2) = ∏ j ∈ s, (algebraMap k K' (f j).1 * laurentCharacter e y ν (f j).2)
  rw [map_prod, laurentCharacter_sum e y ν hy0 hν0, Finset.prod_mul_distrib]
end

variable {E : Subalgebra vk.integer K'} (hb : SpecLocalizationProperties vk) {R' : Subalgebra vk.integer K'} (hloc : IsLocalSubalgebra R') (hle : E ≤ R')
  (ht : Transcendental i.fieldRange μ) {M : ℕ} (hM : 0 < M) {c : K} (hu : IsUnitIn E (μ ^ M * i c))

local notation "A₀" => weightZeroSubalgebra i R'

local instance : CommRing A₀ := (weightZeroSubalgebra i R').toCommRing
local instance : Algebra A₀ K' := (weightZeroSubalgebra i R').toAlgebra
local instance : IsScalarTower A₀ A₀ K' := IsScalarTower.left A₀

noncomputable abbrev nonUnitWeightSubmodule (l : ℤ) :
    Submodule (weightZeroSubalgebra i R') K' :=
  SMul.smul (M := Submodule A₀ A₀) (α := Submodule (weightZeroSubalgebra i R') K')
    (nonUnitIdeal (i := i) hb hloc) (weightSubmodule i μ R' l)

include ht hle hu hM in
theorem pow_mul_mem_nonUnitIdeal_smul_weightSubmodule {z : K'} (hzR : z ∈ R') (hzU : ¬ IsUnitIn R' z) {w : ℤ} (hzw : HasWeight i μ w z) {l : ℤ} {b : K'}
    (hbV : b ∈ weightSubmodule i μ R' l) : z ^ M * b ∈ nonUnitWeightSubmodule (i := i) (μ := μ) hb hloc (l + M * w) := by
  have hμ : μ ≠ 0 := MuPowerGradings.ne_zero_of_transcendental i μ ht
  set u := μ ^ M * i c with hu_def
  have hu' : IsUnitIn R' u := WeightGenerators.isUnitIn_mono hle hu
  have huw : HasWeight i μ M u := ⟨c, by rw [hu_def, zpow_natCast]; ring⟩
  set t := z ^ M * u ^ (-w) with ht_def
  have htR : t ∈ R' := R'.mul_mem (R'.pow_mem hzR M) (WeightGenerators.zpow_mem_of_isUnitIn hu' _)
  have htw : HasWeight i μ 0 t := by
    have := hasWeight_mul i hμ (hasWeight_pow i hμ hzw M) (hasWeight_zpow i hμ huw (-w)); convert this using 1; ring
  have htA : t ∈ weightZeroSubalgebra i R' := (mem_weightZeroSubalgebra (μ := μ)).2 ⟨htR, htw⟩
  have htI : ¬ IsUnitIn R' t := by
    intro h
    apply hzU
    have h2 : IsUnitIn R' (z ^ M) := by
      have := isUnitIn_mul h (isUnitIn_zpow hu' w)
      rwa [ht_def, mul_assoc, ← zpow_add₀ hu'.2.1, neg_add_cancel, zpow_zero, mul_one] at this
    have hz0 : z ≠ 0 := fun h0 => h2.2.1 (by rw [h0, zero_pow hM.ne'])
    refine ⟨hzR, hz0, ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
    have e : z⁻¹ = z ^ m * (z ^ (m + 1))⁻¹ := by field_simp; ring
    rw [e]; exact R'.mul_mem (R'.pow_mem hzR m) h2.2.2
  have hn : u ^ w * b ∈ weightSubmodule i μ R' (l + M * w) :=
    ⟨R'.mul_mem (WeightGenerators.zpow_mem_of_isUnitIn hu' w) hbV.1, by
      have := hasWeight_mul i hμ (hasWeight_zpow i hμ huw w) hbV.2; convert this using 1; ring⟩
  have hI : (⟨t, htA⟩ : weightZeroSubalgebra i R') ∈ nonUnitIdeal (i := i) hb hloc := ⟨htR, htI⟩
  have := Submodule.smul_mem_smul (I := nonUnitIdeal (i := i) hb hloc) (N := weightSubmodule i μ R' (l + M * w)) hI hn
  rw [Subalgebra.smul_def] at this
  convert this using 1
  show z ^ M * b = t * (u ^ w * b)
  rw [ht_def, mul_assoc, ← mul_assoc (u ^ (-w)), ← zpow_add₀ hu'.2.1, neg_add_cancel, zpow_zero, one_mul]

set_option maxHeartbeats 600000 in
include ht in
theorem mul_mem_nonUnitIdeal_smul_weightSubmodule {z : K'} (hzR : z ∈ R') {w : ℤ} (hzw : HasWeight i μ w z) {l : ℤ} {b : K'}
    (hb' : b ∈ nonUnitWeightSubmodule (i := i) (μ := μ) hb hloc l) : z * b ∈ nonUnitWeightSubmodule (i := i) (μ := μ) hb hloc (l + w) := by
  have hμ : μ ≠ 0 := MuPowerGradings.ne_zero_of_transcendental i μ ht
  refine Submodule.smul_induction_on (I := nonUnitIdeal (i := i) hb hloc)
    (N := weightSubmodule i μ R' l)
    (p := fun y : K' => z * y ∈ nonUnitWeightSubmodule (i := i) (μ := μ) hb hloc (l + w))
    hb' (fun a ha n hn => ?_) (fun x y hx hy => ?_)
  · have e : z * (a • n) = a • (z * n) := by
      simp only [Subalgebra.smul_def, smul_eq_mul]; ring
    rw [e]
    refine Submodule.smul_mem_smul (I := nonUnitIdeal (i := i) hb hloc) (N := weightSubmodule i μ R' (l + w)) ha ⟨R'.mul_mem hzR hn.1, ?_⟩
    have := hasWeight_mul i hμ hzw hn.2
    rwa [add_comm] at this
  · rw [mul_add]; exact Submodule.add_mem _ hx hy

theorem smallConstant_mul_mem_nonUnitIdeal_smul {a : K'} (ha : a ∈ smallConstants vk K') (haU : ¬ IsUnitIn R' a) {l : ℤ} {b : K'} (hbV : b ∈ weightSubmodule i μ R' l) :
    a * b ∈ nonUnitWeightSubmodule (i := i) (μ := μ) hb hloc l := by
  obtain ⟨c₀, hc₀, rfl⟩ := ha
  have hR : algebraMap k K' c₀ ∈ R' := Subalgebra.algebraMap_mem _ (⟨c₀, hc₀.le⟩ : vk.integer)
  have hA : algebraMap k K' c₀ ∈ weightZeroSubalgebra i R' := (mem_weightZeroSubalgebra (μ := μ)).2 ⟨hR, hasWeight_zero_algebraMap c₀⟩
  have hI : (⟨_, hA⟩ : weightZeroSubalgebra i R') ∈ nonUnitIdeal (i := i) hb hloc := ⟨hR, haU⟩
  have := Submodule.smul_mem_smul (I := nonUnitIdeal (i := i) hb hloc) (N := weightSubmodule i μ R' l) hI hbV
  rwa [Subalgebra.smul_def] at this

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.HomogeneousLogCoordinates
