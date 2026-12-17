import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.UnitFaceAndNormalityDefs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.Basic
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.UnitJacobianParameters
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolytopeMonoidSaturation.StandardSimplex
open scoped BigOperators
namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
universe u

def simplexOMonoid {k : Type u} [Field k] (vk : Valuation k NNReal) (ϖ : k) (r : ℕ) : Set (k × (Fin r → ℤ)) :=
  {q | vk q.1 ≤ 1 ∧ ∀ i, vk (q.1 * ϖ ^ q.2 i) ≤ 1}

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Field K] [Algebra k K]

def algebraMapUnits : kˣ →* Kˣ := Units.map (algebraMap k K : k →* K)

def simplexCoords {r : ℕ} (ϖ : kˣ) (x : Fin r → Kˣ) : Fin (r + 1) → Kˣ := Fin.cons (algebraMapUnits ϖ * (∏ i, x i)⁻¹) x

theorem prod_simplexCoords {r : ℕ} (ϖ : kˣ) (x : Fin r → Kˣ) : ∏ i, simplexCoords ϖ x i = algebraMapUnits ϖ := by
  rw [Fin.prod_univ_succ]; simp [simplexCoords]

def simplexTermPair {r : ℕ} (ϖ : kˣ) (c : k) (b : Fin (r + 1) → ℕ) : k × (Fin r → ℤ) :=
  (c * (ϖ : k) ^ b 0, fun i => (b i.succ : ℤ) - b 0)

theorem simplexTermPair_mem_simplexOMonoid {r : ℕ} (ϖ : kˣ) (hϖ : vk (ϖ : k) ≤ 1) {c : k} (hc : vk c ≤ 1) (b : Fin (r + 1) → ℕ) :
    simplexTermPair ϖ c b ∈ simplexOMonoid vk (ϖ : k) r := by
  refine ⟨?_, fun i => ?_⟩
  · show vk (c * (ϖ : k) ^ b 0) ≤ 1
    rw [map_mul, map_pow]; exact mul_le_one' hc (pow_le_one' hϖ _)
  · show vk (c * (ϖ : k) ^ b 0 * (ϖ : k) ^ ((b i.succ : ℤ) - b 0)) ≤ 1
    have : c * (ϖ : k) ^ b 0 * (ϖ : k) ^ ((b i.succ : ℤ) - b 0) = c * (ϖ : k) ^ b i.succ := by
      rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ ϖ.ne_zero, add_sub_cancel, zpow_natCast]
    rw [this, map_mul, map_pow]; exact mul_le_one' hc (pow_le_one' hϖ _)

theorem monomialTerm_simplexTermPair {r : ℕ} (ϖ : kˣ) (x : Fin r → Kˣ) (c : k) (b : Fin (r + 1) → ℕ) :
    monomialTerm x (simplexTermPair ϖ c b) = algebraMap k K c * ((∏ i, simplexCoords ϖ x i ^ b i : Kˣ) : K) := by
  have h1 : ∀ i, x i ^ ((b i.succ : ℤ) - b 0) = x i ^ b i.succ * (x i ^ b 0)⁻¹ := fun i => by
    rw [zpow_sub, zpow_natCast, zpow_natCast]
  have h2 : (algebraMapUnits ϖ : Kˣ) ^ b 0 * ∏ i, x i ^ ((b i.succ : ℤ) - b 0) = ∏ i, simplexCoords ϖ x i ^ b i := by
    rw [Fin.prod_univ_succ]
    simp only [h1, simplexCoords, Fin.cons_zero, Fin.cons_succ]
    rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, Finset.prod_pow, mul_pow, inv_pow]
    ac_rfl
  rw [← h2]
  show algebraMap k K (c * (ϖ : k) ^ b 0) * _ = _
  rw [map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val, mul_assoc]; rfl

theorem exists_eq_simplexTermPair_of_mem_simplexOMonoid {r : ℕ} (ϖ : kˣ) (q : k × (Fin r → ℤ)) (hq : q ∈ simplexOMonoid vk (ϖ : k) r) (hq0 : q.1 ≠ 0) :
    ∃ (c : k) (b : Fin (r + 1) → ℕ), vk c ≤ 1 ∧ c ≠ 0 ∧ q = simplexTermPair ϖ c b := by
  classical
  have hex : ∃ n : ℕ, ∀ i, 0 ≤ q.2 i + n := by
    refine ⟨Finset.univ.sup fun i => (q.2 i).natAbs, fun i => ?_⟩
    have : (q.2 i).natAbs ≤ Finset.univ.sup fun i => (q.2 i).natAbs :=
      Finset.le_sup (f := fun i => (q.2 i).natAbs) (Finset.mem_univ i)
    omega
  have hn : ∃ n : ℕ, (∀ i, 0 ≤ q.2 i + n) ∧ vk (q.1 * (ϖ : k) ^ (-(n : ℤ))) ≤ 1 := by
    refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
    rcases Nat.eq_zero_or_eq_succ_pred (Nat.find hex) with h | h
    · rw [h]; simpa using hq.1
    · have h2 : ¬ ∀ i, 0 ≤ q.2 i + ((Nat.find hex).pred : ℕ) := Nat.find_min hex (by omega)
      obtain ⟨i, hi⟩ := not_forall.1 h2
      have h3 := Nat.find_spec hex i
      have h4 : q.2 i = -((Nat.find hex : ℕ) : ℤ) := by omega
      rw [← h4]; exact hq.2 i
  obtain ⟨n, hn1, hn2⟩ := hn
  refine ⟨q.1 * (ϖ : k) ^ (-(n : ℤ)), Fin.cons n fun i => (q.2 i + n).toNat, hn2,
    mul_ne_zero hq0 (zpow_ne_zero _ ϖ.ne_zero), ?_⟩
  refine Prod.ext ?_ (funext fun i => ?_)
  · show q.1 = q.1 * (ϖ : k) ^ (-(n : ℤ)) * (ϖ : k) ^ n
    rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ ϖ.ne_zero, neg_add_cancel, zpow_zero, mul_one]
  · show q.2 i = (((q.2 i + n).toNat : ℕ) : ℤ) - (n : ℤ)
    rw [Int.toNat_of_nonneg (hn1 i)]; ring

variable [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

def unitSubgroup (S : Subalgebra vk.integer K) : Subgroup Kˣ where
  carrier := {u | IsUnitIn S (u : K)}
  mul_mem' := fun {a b} ha hb => by
    show IsUnitIn S ((a * b : Kˣ) : K); rw [Units.val_mul]; exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.JacobianParameters.isUnitIn_mul ha hb
  one_mem' := by show IsUnitIn S ((1 : Kˣ) : K); rw [Units.val_one]; exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.JacobianParameters.isUnitIn_one S
  inv_mem' := fun {a} ha => by
    show IsUnitIn S ((a⁻¹ : Kˣ) : K); rw [Units.val_inv_eq_inv_val]; exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.JacobianParameters.isUnitIn_inv ha

theorem coe_prod_pow_mem_subalgebra {n : ℕ} (S : Subalgebra vk.integer K) (X : Fin n → Kˣ) (hX : ∀ i, (X i : K) ∈ S) (b : Fin n → ℕ)
    (s : Finset (Fin n)) : ((∏ i ∈ s, X i ^ b i : Kˣ) : K) ∈ S := by
  rw [Units.coe_prod]
  exact Subalgebra.prod_mem _ fun i _ => by rw [Units.val_pow_eq_pow_val]; exact pow_mem (hX i) _

theorem isUnitIn_of_isUnitIn_mul_prod_pow {n : ℕ} (S : Subalgebra vk.integer K) (X : Fin n → Kˣ) (hX : ∀ i, (X i : K) ∈ S) {c : K} (hc : c ∈ S)
    (b : Fin n → ℕ) (h : IsUnitIn S (c * ((∏ i, X i ^ b i : Kˣ) : K))) : IsUnitIn S c ∧ ∀ i, b i ≠ 0 → IsUnitIn S (X i : K) := by
  classical
  refine ⟨Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.JacobianParameters.isUnitIn_of_isUnitIn_mul hc (coe_prod_pow_mem_subalgebra S X hX b _) h, fun i hb => ?_⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hb
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), hm, pow_succ'] at h
  have he : c * ((X i * X i ^ m * ∏ l ∈ Finset.univ.erase i, X l ^ b l : Kˣ) : K) =
      (X i : K) * (c * (X i : K) ^ m * ((∏ l ∈ Finset.univ.erase i, X l ^ b l : Kˣ) : K)) := by
    rw [Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val]; ring
  rw [he] at h
  exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.JacobianParameters.isUnitIn_of_isUnitIn_mul (hX i) (mul_mem (mul_mem hc (pow_mem (hX i) _)) (coe_prod_pow_mem_subalgebra S X hX b _)) h
end

theorem addMonoidHom_apply_eq_sum_smul_single {r r' : ℕ} (ψ : (Fin r → ℤ) →+ (Fin r' → ℤ)) (b : Fin r → ℤ) :
    ψ b = ∑ j, b j • ψ (Pi.single j 1) := by
  conv_lhs => rw [← Finset.univ_sum_single b]
  rw [map_sum]; refine Finset.sum_congr rfl fun j _ => ?_
  have : Pi.single j (b j) = b j • (Pi.single j 1 : Fin r → ℤ) := by
    ext l; by_cases h : l = j <;> simp [h]
  rw [this, map_zsmul]

theorem sum_eq_sum_subtype_of_ne_zero {n : ℕ} {M : Type*} [AddCommMonoid M] (p : Fin n → Prop) [DecidablePred p] (f : Fin n → M)
    (h : ∀ j, f j ≠ 0 → p j) : ∑ j, f j = ∑ i : {j // p j}, f i.1 := by
  rw [← Finset.sum_filter_of_ne (p := p) (fun j _ hj => h j hj)]
  exact Finset.sum_subtype _ (by simp) f

theorem nonempty_fin_equiv_of_ker_const {n r' : ℕ} (ψ : (Fin n → ℤ) →+ (Fin r' → ℤ)) (hs : Function.Surjective ψ) (I : Set (Fin n)) (i₀ : Fin n)
    (h1 : ψ (fun _ => 1) = 0) (hJ : ∀ j, j ∉ I → ψ (Pi.single j 1) = 0) (hk : ∀ b, ψ b = 0 → ∀ i ∈ I, b i = b i₀) :
    Nonempty (Fin r' ≃ {i // i ∈ I ∧ i ≠ i₀}) := by
  classical
  let w : {i // i ∈ I ∧ i ≠ i₀} → (Fin r' → ℤ) := fun i => ψ (Pi.single i.1 1)
  have hli : LinearIndependent ℤ w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    let b : Fin n → ℤ := fun j => if h : j ∈ I ∧ j ≠ i₀ then c ⟨j, h⟩ else 0
    have hb : ψ b = 0 := by
      rw [addMonoidHom_apply_eq_sum_smul_single, sum_eq_sum_subtype_of_ne_zero (fun j => j ∈ I ∧ j ≠ i₀), ← hc]
      · refine Finset.sum_congr rfl fun l _ => ?_
        simp [b, l.2, w]
      · intro j hj; by_contra hp; exact hj (by simp [b, hp])
    have := hk b hb i.1 i.2.1
    simpa [b, i.2] using this
  have hsp : ⊤ ≤ Submodule.span ℤ (Set.range w) := by
    intro x _
    obtain ⟨b, rfl⟩ := hs x
    have hb : ψ b = ψ (b - b i₀ • fun _ => 1) := by rw [map_sub, map_zsmul, h1, smul_zero, sub_zero]
    rw [hb, addMonoidHom_apply_eq_sum_smul_single, sum_eq_sum_subtype_of_ne_zero (fun j => j ∈ I ∧ j ≠ i₀)]
    · exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · intro j hj
      refine ⟨by_contra fun hp => hj (by rw [hJ j hp, smul_zero]), fun hp => hj ?_⟩
      subst hp; simp
  exact ⟨((Module.Basis.mk hli hsp).indexEquiv (Pi.basisFun ℤ (Fin r'))).symm⟩

theorem prod_eq_mul_prod_mul_prod_compl {n r' : ℕ} {M : Type*} [CommMonoid M] (I : Set (Fin n)) [DecidablePred fun i => i ∈ I]
    [∀ i, Decidable (i ∉ I)] (i₀ : Fin n) (hi₀ : i₀ ∈ I)
    (j : Fin r' ≃ {i // i ∈ I ∧ i ≠ i₀}) (F : Fin n → M) :
    ∏ i, F i = F i₀ * (∏ l, F (j l).1) * ∏ i ∈ Finset.univ.filter (fun i => i ∉ I), F i := by
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i => i ∈ I)]
  congr 1
  rw [← Finset.mul_prod_erase (Finset.univ.filter fun i => i ∈ I) F (a := i₀) (by simp [hi₀])]
  congr 1
  rw [Equiv.prod_comp j (fun i => F i.1)]
  exact Finset.prod_subtype _ (by intro x; simp [and_comm]) F

end Desingularization.SemistableReduction.LevelIdeals
