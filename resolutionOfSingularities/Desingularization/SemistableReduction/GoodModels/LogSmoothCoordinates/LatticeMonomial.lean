import Desingularization.ToricNormalizationOfLogResolution
import Desingularization.LogSmoothReduction.LogSmoothCharts.UniformizerValuation
import Desingularization.SemistableReduction.GoodModels.LogSmoothCoordinates.LocalizationAlgebra

open scoped NNReal

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.ToricMonomials

universe u

section
variable {k : Type u} [Field k] {vk : Valuation k ℝ≥0} {O' : Type u} [CommRing O'] [IsDomain O']
  [IsDiscreteValuationRing O'] (κ' : O' ≃+* vk.integer) {Ks : Type u} [Field Ks] [Algebra k Ks]
  {A : Subalgebra vk.integer Ks} {n k' s : ℕ} {nr : Fin k' → (Fin n → ℤ) →+ ℤ} {q₀ : Fin n → ℤ}
  (hq : ∀ i, nr i q₀ = 1) {ϖ : O'}

noncomputable def chi (ϖ : O') (s : ℕ) (a : Desingularization.SemistableModelConstruction.ToricModels.monomialCone nr) : Desingularization.SemistableModelConstruction.ToricModels.ToricModel O' (Desingularization.SemistableModelConstruction.ToricModels.monomialCone nr) ⟨q₀, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one hq⟩ s ϖ :=
  MvPolynomial.C (Ideal.Quotient.mk _ (AddMonoidAlgebra.single a (1 : O')))

theorem toricMonomial_add (a b : Desingularization.SemistableModelConstruction.ToricModels.monomialCone nr) : chi hq ϖ s (a + b) = chi hq ϖ s a * chi hq ϖ s b := by
  simp only [chi, ← map_mul, AddMonoidAlgebra.single_mul_single, mul_one]

theorem toricMonomial_zero : chi hq ϖ s (0 : Desingularization.SemistableModelConstruction.ToricModels.monomialCone nr) = 1 := by
  simp only [chi]
  rw [← AddMonoidAlgebra.one_def, map_one, map_one]

theorem toricMonomial_basePoint : chi hq ϖ s ⟨q₀, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one hq⟩ =
    algebraMap O' (Desingularization.SemistableModelConstruction.ToricModels.ToricModel O' (Desingularization.SemistableModelConstruction.ToricModels.monomialCone nr) ⟨q₀, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one hq⟩ s ϖ) ϖ := by
  rw [MvPolynomial.algebraMap_apply, chi, ← Ideal.Quotient.mk_algebraMap]
  congr 1
  exact Ideal.Quotient.eq.2 (Ideal.subset_span rfl)

variable (φ : Desingularization.SemistableModelConstruction.ToricModels.ToricModel O' (Desingularization.SemistableModelConstruction.ToricModels.monomialCone nr) ⟨q₀, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one hq⟩ s ϖ →+* A)

noncomputable def mon (a : Desingularization.SemistableModelConstruction.ToricModels.monomialCone nr) : Ks := ((φ (chi hq ϖ s a) : A) : Ks)

theorem coneMonomial_add (a b : Desingularization.SemistableModelConstruction.ToricModels.monomialCone nr) : mon hq φ (a + b) = mon hq φ a * mon hq φ b := by
  simp only [mon, toricMonomial_add, map_mul, Subalgebra.coe_mul]

theorem coneMonomial_zero : mon hq φ (0 : Desingularization.SemistableModelConstruction.ToricModels.monomialCone nr) = 1 := by
  simp only [mon, toricMonomial_zero, map_one, Subalgebra.coe_one]

variable {κ' φ}
variable (hc : ∀ y : O', ((φ (algebraMap O' _ y) : A) : Ks) = algebraMap k Ks (κ' y : k))
include hc

theorem coneMonomial_basePoint : mon hq φ ⟨q₀, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one hq⟩ = algebraMap k Ks (κ' ϖ : k) := by
  rw [mon, toricMonomial_basePoint, hc]

theorem coneMonomial_nsmul_basePoint (N : ℕ) :
    mon hq φ (N • ⟨q₀, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one hq⟩) = algebraMap k Ks (κ' ϖ : k) ^ N := by
  induction N with
  | zero => rw [zero_smul, coneMonomial_zero, pow_zero]
  | succ N ih => rw [succ_nsmul, coneMonomial_add, ih, coneMonomial_basePoint hq hc, pow_succ]

end

section
variable {k : Type u} [Field k] {vk : Valuation k ℝ≥0} {O' : Type u} [CommRing O'] [IsDomain O']
  [IsDiscreteValuationRing O'] {Ks : Type u} [Field Ks] [Algebra k Ks]
  {A : Subalgebra vk.integer Ks} {n k' s : ℕ} {nr : Fin k' → (Fin n → ℤ) →+ ℤ} {q₀ : Fin n → ℤ}
  (hq : ∀ i, nr i q₀ = 1) {ϖ : O'}

def shiftToCone (nr : Fin k' → (Fin n → ℤ) →+ ℤ) (a : Fin n → ℤ) : ℕ := ∑ i, (-(nr i a)).toNat

include hq in
theorem add_nsmul_mem_coneMonoid (a : Fin n → ℤ) (N : ℕ) (hN : shiftToCone nr a ≤ N) : a + N • q₀ ∈ Desingularization.SemistableModelConstruction.ToricModels.monomialCone nr := by
  show ∀ i, 0 ≤ nr i (a + N • q₀)
  intro i
  rw [map_add, map_nsmul, hq i, nsmul_eq_mul, mul_one]
  have h1 : (-(nr i a)).toNat ≤ shiftToCone nr a :=
    Finset.single_le_sum (f := fun j => (-(nr j a)).toNat) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  have h2 : -(nr i a) ≤ ((-(nr i a)).toNat : ℤ) := Int.self_le_toNat _
  have h3 : ((-(nr i a)).toNat : ℤ) ≤ (N : ℤ) := by exact_mod_cast h1.trans hN
  linarith

noncomputable def eps (κ' : O' ≃+* vk.integer) (φ : Desingularization.SemistableModelConstruction.ToricModels.ToricModel O' (Desingularization.SemistableModelConstruction.ToricModels.monomialCone nr) ⟨q₀, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one hq⟩ s ϖ →+* A)
    (a : Fin n → ℤ) : Ks :=
  mon hq φ ⟨a + shiftToCone nr a • q₀, add_nsmul_mem_coneMonoid hq a _ le_rfl⟩ * (algebraMap k Ks (κ' ϖ : k))⁻¹ ^ shiftToCone nr a

variable {κ' : O' ≃+* vk.integer} {φ : Desingularization.SemistableModelConstruction.ToricModels.ToricModel O' (Desingularization.SemistableModelConstruction.ToricModels.monomialCone nr) ⟨q₀, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one hq⟩ s ϖ →+* A}
variable (hc : ∀ y : O', ((φ (algebraMap O' _ y) : A) : Ks) = algebraMap k Ks (κ' y : k))
include hc
variable (hϖ : Irreducible ϖ)
include hϖ

theorem algebraMap_uniformizer_ne_zero : algebraMap k Ks (κ' ϖ : k) ≠ 0 := by
  rw [ne_eq, map_eq_zero]; exact Desingularization.SemistableModelConstruction.ToricModels.ConeAlgebras.map_uniformizer_ne_zero κ' hϖ

theorem latticeMonomial_eq_of_add_nsmul_mem (a : Fin n → ℤ) (N : ℕ) (h : a + N • q₀ ∈ Desingularization.SemistableModelConstruction.ToricModels.monomialCone nr) :
    eps hq κ' φ a = mon hq φ ⟨a + N • q₀, h⟩ * (algebraMap k Ks (κ' ϖ : k))⁻¹ ^ N := by
  have hK := algebraMap_uniformizer_ne_zero hq hc hϖ
  set M := shiftToCone nr a
  have e1 : mon hq φ ⟨a + M • q₀, add_nsmul_mem_coneMonoid hq a _ le_rfl⟩ * algebraMap k Ks (κ' ϖ : k) ^ N =
      mon hq φ ⟨a + N • q₀, h⟩ * algebraMap k Ks (κ' ϖ : k) ^ M := by
    rw [← coneMonomial_nsmul_basePoint hq hc, ← coneMonomial_nsmul_basePoint hq hc, ← coneMonomial_add, ← coneMonomial_add]
    congr 1
    apply Subtype.ext
    simp only [AddSubmonoid.coe_add, AddSubmonoidClass.coe_nsmul]
    abel
  rw [eps, inv_pow, inv_pow, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ hK), mul_assoc, mul_comm _ (_ ^ M), ← mul_assoc,
    eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ hK), e1]

theorem latticeMonomial_of_mem (a : Fin n → ℤ) (h : a ∈ Desingularization.SemistableModelConstruction.ToricModels.monomialCone nr) : eps hq κ' φ a = mon hq φ ⟨a, h⟩ := by
  rw [latticeMonomial_eq_of_add_nsmul_mem hq hc hϖ a 0 (by simpa using h), pow_zero, mul_one]
  congr 1; apply Subtype.ext; simp

theorem latticeMonomial_add (a b : Fin n → ℤ) : eps hq κ' φ (a + b) = eps hq κ' φ a * eps hq κ' φ b := by
  have ha := add_nsmul_mem_coneMonoid hq a _ le_rfl
  have hb := add_nsmul_mem_coneMonoid hq b _ le_rfl
  have hab : a + b + (shiftToCone nr a + shiftToCone nr b) • q₀ ∈ Desingularization.SemistableModelConstruction.ToricModels.monomialCone nr := by
    have := (Desingularization.SemistableModelConstruction.ToricModels.monomialCone nr).add_mem ha hb
    convert this using 1; rw [add_nsmul]; abel
  rw [latticeMonomial_eq_of_add_nsmul_mem hq hc hϖ (a + b) _ hab, eps, eps, pow_add]
  have : (⟨a + b + (shiftToCone nr a + shiftToCone nr b) • q₀, hab⟩ : Desingularization.SemistableModelConstruction.ToricModels.monomialCone nr) =
      ⟨a + shiftToCone nr a • q₀, ha⟩ + ⟨b + shiftToCone nr b • q₀, hb⟩ := by
    apply Subtype.ext; simp only [AddSubmonoid.coe_add]; rw [add_nsmul]; abel
  rw [this, coneMonomial_add]; ring

theorem latticeMonomial_zero : eps hq κ' φ (0 : Fin n → ℤ) = 1 := by
  rw [latticeMonomial_of_mem hq hc hϖ 0 (Desingularization.SemistableModelConstruction.ToricModels.monomialCone nr).zero_mem]
  exact coneMonomial_zero hq φ

theorem latticeMonomial_basePoint : eps hq κ' φ q₀ = algebraMap k Ks (κ' ϖ : k) := by
  rw [latticeMonomial_of_mem hq hc hϖ q₀ (Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one hq), coneMonomial_basePoint hq hc]

theorem latticeMonomial_mul_latticeMonomial_neg (a : Fin n → ℤ) : eps hq κ' φ a * eps hq κ' φ (-a) = 1 := by
  rw [← latticeMonomial_add hq hc hϖ, add_neg_cancel, latticeMonomial_zero hq hc hϖ]

theorem latticeMonomial_ne_zero (a : Fin n → ℤ) : eps hq κ' φ a ≠ 0 :=
  left_ne_zero_of_mul_eq_one (latticeMonomial_mul_latticeMonomial_neg hq hc hϖ a)

theorem latticeMonomial_neg (a : Fin n → ℤ) : eps hq κ' φ (-a) = (eps hq κ' φ a)⁻¹ :=
  eq_inv_of_mul_eq_one_right (latticeMonomial_mul_latticeMonomial_neg hq hc hϖ a)

theorem latticeMonomial_zsmul (a : Fin n → ℤ) (z : ℤ) : eps hq κ' φ (z • a) = eps hq κ' φ a ^ z := by
  induction z using Int.induction_on with
  | zero => rw [zero_smul, zpow_zero, latticeMonomial_zero hq hc hϖ]
  | succ i ih =>
    rw [add_smul, one_smul, latticeMonomial_add hq hc hϖ, ih, zpow_add_one₀ (latticeMonomial_ne_zero hq hc hϖ a)]
  | pred i ih =>
    rw [sub_smul, one_smul, sub_eq_add_neg, latticeMonomial_add hq hc hϖ, ih, latticeMonomial_neg hq hc hϖ,
      zpow_sub_one₀ (latticeMonomial_ne_zero hq hc hϖ a)]

theorem latticeMonomial_sum {ι : Type*} (t : Finset ι) (f : ι → (Fin n → ℤ)) :
    eps hq κ' φ (∑ j ∈ t, f j) = ∏ j ∈ t, eps hq κ' φ (f j) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty, latticeMonomial_zero hq hc hϖ]
  | insert j t hj ih => rw [Finset.sum_insert hj, Finset.prod_insert hj, latticeMonomial_add hq hc hϖ, ih]

theorem latticeMonomial_nsmul (a : Fin n → ℤ) (N : ℕ) : eps hq κ' φ (N • a) = eps hq κ' φ a ^ N := by
  rw [← natCast_zsmul, latticeMonomial_zsmul hq hc hϖ, zpow_natCast]

end

section
variable {k : Type u} [Field k] {vk : Valuation k ℝ≥0} {O' : Type u} [CommRing O'] [IsDomain O']
  [IsDiscreteValuationRing O'] {Ks : Type u} [Field Ks] [Algebra k Ks]
  {A : Subalgebra vk.integer Ks} {n k' s : ℕ} {nr : Fin k' → (Fin n → ℤ) →+ ℤ} {q₀ : Fin n → ℤ}
  (hq : ∀ i, nr i q₀ = 1) {ϖ : O'}
  (φ : Desingularization.SemistableModelConstruction.ToricModels.ToricModel O' (Desingularization.SemistableModelConstruction.ToricModels.monomialCone nr) ⟨q₀, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one hq⟩ s ϖ →+* A) (p : Ideal A)

open Classical in

noncomputable def faceIndices : Finset (Fin k') :=
  Finset.univ.filter fun i => ∀ a : Desingularization.SemistableModelConstruction.ToricModels.monomialCone nr, φ (chi hq ϖ s a) ∉ p → nr i a = 0

theorem mem_faceIndices_iff {i : Fin k'} : i ∈ faceIndices hq φ p ↔ ∀ a : Desingularization.SemistableModelConstruction.ToricModels.monomialCone nr, φ (chi hq ϖ s a) ∉ p → nr i a = 0 := by
  classical
  simp [faceIndices]

variable {hq φ p} (hp : p.IsPrime)
include hp

theorem toricMonomial_add_notMem {a b : Desingularization.SemistableModelConstruction.ToricModels.monomialCone nr} (ha : φ (chi hq ϖ s a) ∉ p) (hb : φ (chi hq ϖ s b) ∉ p) :
    φ (chi hq ϖ s (a + b)) ∉ p := by
  rw [toricMonomial_add, map_mul]; exact fun h => (hp.mem_or_mem h).elim ha hb

theorem toricMonomial_nsmul_notMem {a : Desingularization.SemistableModelConstruction.ToricModels.monomialCone nr} (ha : φ (chi hq ϖ s a) ∉ p) (N : ℕ) : φ (chi hq ϖ s (N • a)) ∉ p := by
  induction N with
  | zero => rw [zero_smul, toricMonomial_zero, map_one]; exact (Ideal.ne_top_iff_one p).1 hp.ne_top
  | succ N ih => rw [succ_nsmul]; exact toricMonomial_add_notMem hp ih ha

theorem toricMonomial_sum_notMem {ι : Type*} (t : Finset ι) (f : ι → Desingularization.SemistableModelConstruction.ToricModels.monomialCone nr) (hf : ∀ j ∈ t, φ (chi hq ϖ s (f j)) ∉ p) :
    φ (chi hq ϖ s (∑ j ∈ t, f j)) ∉ p := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty, toricMonomial_zero, map_one]; exact (Ideal.ne_top_iff_one p).1 hp.ne_top
  | insert j t hj ih =>
    rw [Finset.sum_insert hj]
    exact toricMonomial_add_notMem hp (hf j (Finset.mem_insert_self _ _)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

omit hp in
theorem linearForm_coe_sum {ι : Type*} (t : Finset ι) (f : ι → Desingularization.SemistableModelConstruction.ToricModels.monomialCone nr) (i : Fin k') :
    nr i ((∑ j ∈ t, f j : Desingularization.SemistableModelConstruction.ToricModels.monomialCone nr) : Fin n → ℤ) = ∑ j ∈ t, nr i (f j) := by
  rw [AddSubmonoid.coe_finsetSum, map_sum]

theorem exists_toricMonomial_notMem_pos_off_faceIndices : ∃ f₀ : Desingularization.SemistableModelConstruction.ToricModels.monomialCone nr, φ (chi hq ϖ s f₀) ∉ p ∧ ∀ i ∉ faceIndices hq φ p, 0 < nr i f₀ := by
  classical
  have hw : ∀ i ∉ faceIndices hq φ p, ∃ a : Desingularization.SemistableModelConstruction.ToricModels.monomialCone nr, φ (chi hq ϖ s a) ∉ p ∧ 0 < nr i a := by
    intro i hi
    rw [mem_faceIndices_iff] at hi
    push_neg at hi
    obtain ⟨a, ha, hne⟩ := hi
    exact ⟨a, ha, lt_of_le_of_ne (a.2 i) hne.symm⟩
  choose! w hw1 hw2 using hw
  let t := Finset.univ.filter fun i => i ∉ faceIndices hq φ p
  refine ⟨∑ i ∈ t, w i, toricMonomial_sum_notMem hp t w fun i hi => hw1 i (Finset.mem_filter.1 hi).2, fun i hi => ?_⟩
  rw [linearForm_coe_sum]
  have hit : i ∈ t := Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩
  exact lt_of_lt_of_le (hw2 i hi) (Finset.single_le_sum (f := fun j => nr i (w j)) (fun j _ => (w j).2 i) hit)

theorem toricMonomial_mem_of_ne_zero {a : Desingularization.SemistableModelConstruction.ToricModels.monomialCone nr} {i : Fin k'} (hi : i ∈ faceIndices hq φ p) (ha : nr i a ≠ 0) :
    φ (chi hq ϖ s a) ∈ p := by
  by_contra h
  exact ha ((mem_faceIndices_iff hq φ p).1 hi a h)

theorem faceIndices_nonempty (hv : φ (chi hq ϖ s ⟨q₀, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one hq⟩) ∈ p) : (faceIndices hq φ p).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hI
  obtain ⟨f₀, hf₀, hpos⟩ := exists_toricMonomial_notMem_pos_off_faceIndices hp (hq := hq) (φ := φ) (s := s)
  have hpos' : ∀ i, 0 < nr i f₀ := fun i => hpos i (by rw [hI]; exact Finset.notMem_empty i)
  have hmem : (f₀ : Fin n → ℤ) - q₀ ∈ Desingularization.SemistableModelConstruction.ToricModels.monomialCone nr := by
    show ∀ i, 0 ≤ nr i ((f₀ : Fin n → ℤ) - q₀)
    intro i; rw [map_sub, hq i]; linarith [hpos' i]
  have : f₀ = ⟨q₀, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one hq⟩ + ⟨_, hmem⟩ := by apply Subtype.ext; simp
  apply hf₀
  rw [this, toricMonomial_add, map_mul]
  exact p.mul_mem_right _ hv

end

section
variable {k : Type u} [Field k] {vk : Valuation k ℝ≥0} {O' : Type u} [CommRing O'] [IsDomain O']
  [IsDiscreteValuationRing O'] {Ks : Type u} [Field Ks] [Algebra k Ks]
  {A : Subalgebra vk.integer Ks} {n k' s : ℕ} {nr : Fin k' → (Fin n → ℤ) →+ ℤ} {q₀ : Fin n → ℤ}
  (hq : ∀ i, nr i q₀ = 1) {ϖ : O'} {κ' : O' ≃+* vk.integer}
  {φ : Desingularization.SemistableModelConstruction.ToricModels.ToricModel O' (Desingularization.SemistableModelConstruction.ToricModels.monomialCone nr) ⟨q₀, Desingularization.SemistableModelConstruction.ToricModels.mem_monomialCone_of_forall_eq_one hq⟩ s ϖ →+* A} {p : Ideal A}

theorem mem_of_mem_nonUnits (hp : p.IsPrime) {a : A} (ha : (a : Ks) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p)) : a ∈ p := by
  by_contra h
  have h0 : (a : Ks) ≠ 0 := fun h0 => h (by rw [show a = 0 from Subtype.ext h0]; exact p.zero_mem)
  exact ha.2 ⟨ha.1, h0, Desingularization.SemistableReduction.LevelIdeals.RestrictedLocalization.inv_mem_localizationAt h⟩

variable (hc : ∀ y : O', ((φ (algebraMap O' _ y) : A) : Ks) = algebraMap k Ks (κ' y : k)) (hϖ : Irreducible ϖ)
  (hp : p.IsPrime)
include hc hϖ hp

theorem exists_mul_latticeMonomial_eq (w : Fin n → ℤ) (hw : ∀ i ∈ faceIndices hq φ p, 0 ≤ nr i w) :
    ∃ (a b : A), b ∉ p ∧ eps hq κ' φ w * (b : Ks) = (a : Ks) ∧ ((∃ i ∈ faceIndices hq φ p, nr i w ≠ 0) → a ∈ p) := by
  obtain ⟨f₀, hf₀, hpos⟩ := exists_toricMonomial_notMem_pos_off_faceIndices hp (hq := hq) (φ := φ) (s := s)
  have hf₀I : ∀ i ∈ faceIndices hq φ p, nr i f₀ = 0 := fun i hi => (mem_faceIndices_iff hq φ p).1 hi f₀ hf₀
  set N := ∑ i, (-(nr i w)).toNat with hN
  have hmem : w + N • (f₀ : Fin n → ℤ) ∈ Desingularization.SemistableModelConstruction.ToricModels.monomialCone nr := by
    show ∀ i, 0 ≤ nr i (w + N • (f₀ : Fin n → ℤ))
    intro i
    rw [map_add, map_nsmul, nsmul_eq_mul]
    by_cases hi : i ∈ faceIndices hq φ p
    · rw [hf₀I i hi, mul_zero, add_zero]; exact hw i hi
    · have h1 : (-(nr i w)).toNat ≤ N :=
        Finset.single_le_sum (f := fun j => (-(nr j w)).toNat) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
      have h2 : -(nr i w) ≤ ((-(nr i w)).toNat : ℤ) := Int.self_le_toNat _
      have h3 : ((-(nr i w)).toNat : ℤ) ≤ (N : ℤ) := by exact_mod_cast h1
      have h4 : (1 : ℤ) ≤ nr i f₀ := hpos i hi
      have h5 : (N : ℤ) ≤ (N : ℤ) * nr i f₀ := le_mul_of_one_le_right (by positivity) h4
      linarith
  refine ⟨φ (chi hq ϖ s ⟨_, hmem⟩), φ (chi hq ϖ s (N • f₀)), toricMonomial_nsmul_notMem hp hf₀ N, ?_, ?_⟩
  · have e1 : ((φ (chi hq ϖ s (N • f₀)) : A) : Ks) = eps hq κ' φ (N • (f₀ : Fin n → ℤ)) := by
      rw [latticeMonomial_of_mem hq hc hϖ _ (by rw [← AddSubmonoidClass.coe_nsmul]; exact (N • f₀).2)]
      rfl
    rw [e1, ← latticeMonomial_add hq hc hϖ, latticeMonomial_of_mem hq hc hϖ _ hmem]
    rfl
  · rintro ⟨i, hi, hne⟩
    refine toricMonomial_mem_of_ne_zero hp hi ?_
    show nr i (w + N • (f₀ : Fin n → ℤ)) ≠ 0
    rw [map_add, map_nsmul, hf₀I i hi, smul_zero, add_zero]; exact hne

theorem latticeMonomial_mem_localizationAt (w : Fin n → ℤ) (hw : ∀ i ∈ faceIndices hq φ p, 0 ≤ nr i w) :
    eps hq κ' φ w ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p := by
  obtain ⟨a, b, hb, h, -⟩ := exists_mul_latticeMonomial_eq hq hc hϖ hp w hw
  have hb0 : (b : Ks) ≠ 0 := fun h0 => hb (by rw [show b = 0 from Subtype.ext h0]; exact p.zero_mem)
  have : eps hq κ' φ w = (a : Ks) * (b : Ks)⁻¹ := by rw [← h, mul_inv_cancel_right₀ hb0]
  rw [this]
  exact Subalgebra.mul_mem _ (Desingularization.SemistableReduction.LevelIdeals.RestrictedLocalization.mem_localizationAt_of_mem p a.2) (Desingularization.SemistableReduction.LevelIdeals.RestrictedLocalization.inv_mem_localizationAt hb)

theorem latticeMonomial_mem_nonUnits (w : Fin n → ℤ) (hw : ∀ i ∈ faceIndices hq φ p, 0 ≤ nr i w) (hne : ∃ i ∈ faceIndices hq φ p, nr i w ≠ 0) :
    eps hq κ' φ w ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) := by
  obtain ⟨a, b, hb, h, ha⟩ := exists_mul_latticeMonomial_eq hq hc hϖ hp w hw
  exact Desingularization.SemistableReduction.LevelIdeals.RestrictedLocalization.mem_nonunitsIn_localizationAt_of_mul_eq hp (latticeMonomial_mem_localizationAt hq hc hϖ hp w hw) hb (ha hne) h

theorem isUnitIn_latticeMonomial (l : Fin n → ℤ) (hl : ∀ i ∈ faceIndices hq φ p, nr i l = 0) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) (eps hq κ' φ l) := by
  refine ⟨latticeMonomial_mem_localizationAt hq hc hϖ hp l fun i hi => (hl i hi).ge, latticeMonomial_ne_zero hq hc hϖ l, ?_⟩
  rw [← latticeMonomial_neg hq hc hϖ]
  exact latticeMonomial_mem_localizationAt hq hc hϖ hp (-l) fun i hi => by rw [map_neg, hl i hi, neg_zero]

end

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharZero.ToricMonomials
