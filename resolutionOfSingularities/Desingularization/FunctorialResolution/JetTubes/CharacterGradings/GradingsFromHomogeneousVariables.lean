import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.FunctorialResolution.VectorExtensionGroup.VectorExtensionGroup
open MvPolynomial Desingularization.FunctorialResolution.VectorExtensionGroup

universe u

namespace Desingularization.FunctorialResolution.JetTubes.CharacterGradings

noncomputable section

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {r L : ℕ}

def laurentMonomial (n : ℕ) (K : Type u) [Field K] (l : Fin n → ℤ) : FractionRing (MvPolynomial (Fin n) K) :=
  ∏ i, (algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) (X i)) ^ (l i)

theorem algebraMap_X_ne_zero {n : ℕ} (i : Fin n) :
    algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) (X i) ≠ 0 := by
  rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _)]; exact X_ne_zero _

theorem laurentMonomial_zero {n : ℕ} : laurentMonomial n K 0 = 1 := by simp [laurentMonomial]

theorem laurentMonomial_add {n : ℕ} (l l' : Fin n → ℤ) : laurentMonomial n K (l + l') = laurentMonomial n K l * laurentMonomial n K l' := by
  simp only [laurentMonomial, Pi.add_apply, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => zpow_add₀ (algebraMap_X_ne_zero i) _ _

theorem laurentMonomial_neg {n : ℕ} (l : Fin n → ℤ) : laurentMonomial n K (-l) = (laurentMonomial n K l)⁻¹ := by
  simp only [laurentMonomial, Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib]

theorem laurentMonomial_ne_zero {n : ℕ} (l : Fin n → ℤ) : laurentMonomial n K l ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (algebraMap_X_ne_zero i)

theorem laurentMonomial_linearIndependent {n : ℕ} (S : Finset (Fin n → ℤ)) (c : (Fin n → ℤ) → K)
    (h : ∑ l ∈ S, algebraMap K (FractionRing (MvPolynomial (Fin n) K)) (c l) * laurentMonomial n K l = 0) :
    ∀ l ∈ S, c l = 0 := by
  classical
  set N : ℕ := ∑ l ∈ S, ∑ i, (l i).natAbs with hNdef
  have hN : ∀ l ∈ S, ∀ i, 0 ≤ l i + N := fun l hl i => by
    have h1 : (l i).natAbs ≤ ∑ i, (l i).natAbs :=
      Finset.single_le_sum (f := fun i => (l i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have h2 : ∑ i, (l i).natAbs ≤ N :=
      Finset.single_le_sum (f := fun l : Fin n → ℤ => ∑ i, (l i).natAbs) (fun _ _ => Nat.zero_le _) hl
    have h3 : ((l i).natAbs : ℤ) ≤ (N : ℤ) := by exact_mod_cast h1.trans h2
    rw [Int.natCast_natAbs] at h3
    linarith [neg_abs_le (l i)]
  let e : (Fin n → ℤ) → (Fin n →₀ ℕ) := fun l => Finsupp.equivFunOnFinite.symm fun i => (l i + N).toNat
  have he : ∀ l ∈ S, ∀ l' ∈ S, e l = e l' → l = l' := fun l hl l' hl' hee => funext fun i => by
    have h1 := DFunLike.congr_fun hee i
    simp only [e, Finsupp.coe_equivFunOnFinite_symm] at h1
    have a := Int.toNat_of_nonneg (hN l hl i)
    have b := Int.toNat_of_nonneg (hN l' hl' i)
    rw [h1] at a
    linarith
  have key : ∀ l ∈ S, algebraMap K (FractionRing (MvPolynomial (Fin n) K)) (c l) * laurentMonomial n K l *
      laurentMonomial n K (fun _ => (N : ℤ)) =
        algebraMap (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K)) (monomial (e l) (c l)) :=
      fun l hl => by
    have hm : monomial (e l) (c l) = C (c l) * monomial (e l) (1 : K) := by rw [C_mul_monomial, mul_one]
    rw [hm, map_mul, mul_assoc, ← laurentMonomial_add, IsScalarTower.algebraMap_apply K (MvPolynomial (Fin n) K),
      MvPolynomial.algebraMap_eq]
    congr 1
    rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod, laurentMonomial]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [e, Finsupp.coe_equivFunOnFinite_symm, Pi.add_apply]
    rw [map_pow, ← zpow_natCast, Int.toNat_of_nonneg (hN l hl i)]
  have hsum : ∑ l ∈ S, monomial (e l) (c l) = 0 := by
    apply IsFractionRing.injective (MvPolynomial (Fin n) K) (FractionRing (MvPolynomial (Fin n) K))
    rw [map_sum, map_zero, ← Finset.sum_congr rfl key, ← Finset.sum_mul, h, zero_mul]
  intro l0 hl0
  have := congrArg (coeff (e l0)) hsum
  rw [coeff_sum, MvPolynomial.coeff_zero_apply, Finset.sum_eq_single l0 (fun l hl hne => by
    rw [coeff_monomial, if_neg (fun h' => hne (he l hl l0 hl0 h'))]) (fun h' => absurd hl0 h'),
    coeff_monomial, if_pos rfl] at this
  exact this

def HasTorusValue (α : K →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (f : K) (v : FractionRing (MvPolynomial (Fin (r + 2)) K)) : Prop :=
  ∃ P Q : MvPolynomial (Coordinate r L) K, restrictToTorus r L K Q ≠ 0 ∧
    α f * algebraMap (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) Q = algebraMap (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) P ∧
    restrictToTorus r L K P = v * restrictToTorus r L K Q

theorem hasWeight_iff (α : K →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K) (l : Fin (r + 2) → ℤ) (f : K) :
    IsWeightVector α l f ↔ HasTorusValue α f (algebraMap K _ f * laurentMonomial (r + 2) K l) := Iff.rfl

variable (α : K →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K)

theorem hasTorusValue_zero : HasTorusValue α 0 0 := ⟨0, 1, by simp, by simp, by simp⟩

theorem hasTorusValue_add {f g : K} {v w} (hf : HasTorusValue α f v) (hg : HasTorusValue α g w) : HasTorusValue α (f + g) (v + w) := by
  obtain ⟨P1, Q1, h1, e1, t1⟩ := hf
  obtain ⟨P2, Q2, h2, e2, t2⟩ := hg
  refine ⟨P1 * Q2 + P2 * Q1, Q1 * Q2, by rw [map_mul]; exact mul_ne_zero h1 h2, ?_, ?_⟩
  · simp only [map_add, map_mul]; rw [← e1, ← e2]; ring
  · simp only [map_add, map_mul]; rw [t1, t2]; ring

theorem hasTorusValue_mul {f g : K} {v w} (hf : HasTorusValue α f v) (hg : HasTorusValue α g w) : HasTorusValue α (f * g) (v * w) := by
  obtain ⟨P1, Q1, h1, e1, t1⟩ := hf
  obtain ⟨P2, Q2, h2, e2, t2⟩ := hg
  refine ⟨P1 * P2, Q1 * Q2, by rw [map_mul]; exact mul_ne_zero h1 h2, ?_, ?_⟩
  · simp only [map_mul]; rw [← e1, ← e2]; ring
  · simp only [map_mul]; rw [t1, t2]; ring

theorem hasTorusValue_unique {f : K} {v w} (hv : HasTorusValue α f v) (hw : HasTorusValue α f w) : v = w := by
  obtain ⟨P1, Q1, h1, e1, t1⟩ := hv
  obtain ⟨P2, Q2, h2, e2, t2⟩ := hw
  have hPQ : P1 * Q2 = P2 * Q1 := by
    apply IsFractionRing.injective (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K)
    rw [map_mul, map_mul, ← e1, ← e2]; ring
  have h3 := congrArg (restrictToTorus r L K) hPQ
  rw [map_mul, map_mul, t1, t2] at h3
  apply mul_right_cancel₀ (mul_ne_zero h1 h2)
  linear_combination h3

theorem hasTorusValue_sum {ι : Type*} (s : Finset ι) (f : ι → K) (v : ι → FractionRing (MvPolynomial (Fin (r + 2)) K))
    (h : ∀ i ∈ s, HasTorusValue α (f i) (v i)) : HasTorusValue α (∑ i ∈ s, f i) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasTorusValue_zero α
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact hasTorusValue_add α (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem hasTorusValue_algebraMap (c : k) : HasTorusValue α (algebraMap k K c) (algebraMap K _ (algebraMap k K c)) := by
  refine ⟨C (algebraMap k K c), 1, by simp, ?_, ?_⟩
  · rw [AlgHom.commutes, map_one, mul_one, IsScalarTower.algebraMap_apply k (MvPolynomial (Coordinate r L) K) (_root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L K),
      MvPolynomial.algebraMap_apply]
  · rw [map_one, mul_one]; simp [restrictToTorus]

theorem hasWeight_zero (l : Fin (r + 2) → ℤ) : IsWeightVector α l 0 := by
  rw [hasWeight_iff, map_zero, zero_mul]; exact hasTorusValue_zero α

theorem hasWeight_algebraMap (c : k) : IsWeightVector α 0 (algebraMap k K c) := by
  rw [hasWeight_iff, laurentMonomial_zero, mul_one]; exact hasTorusValue_algebraMap α c

theorem hasWeight_one : IsWeightVector α 0 (1 : K) := by
  simpa using hasWeight_algebraMap α (1 : k)

theorem hasWeight_add {l : Fin (r + 2) → ℤ} {f g : K} (hf : IsWeightVector α l f) (hg : IsWeightVector α l g) :
    IsWeightVector α l (f + g) := by
  have h := hasTorusValue_add α hf hg
  rwa [← add_mul, ← map_add] at h

theorem hasWeight_mul {l l' : Fin (r + 2) → ℤ} {f g : K} (hf : IsWeightVector α l f) (hg : IsWeightVector α l' g) :
    IsWeightVector α (l + l') (f * g) := by
  rw [hasWeight_iff, map_mul, laurentMonomial_add]
  convert hasTorusValue_mul α hf hg using 1; simp only [laurentMonomial]; ring

theorem hasWeight_smul {l : Fin (r + 2) → ℤ} (c : k) {f : K} (hf : IsWeightVector α l f) : IsWeightVector α l (c • f) := by
  rw [Algebra.smul_def]
  simpa using hasWeight_mul α (hasWeight_algebraMap α c) hf

theorem hasWeight_inv {l : Fin (r + 2) → ℤ} {f : K} (hf : IsWeightVector α l f) : IsWeightVector α (-l) f⁻¹ := by
  rcases eq_or_ne f 0 with rfl | hf0
  · rw [inv_zero]; exact hasWeight_zero α _
  obtain ⟨P, Q, hQ, e, t⟩ := hf
  have hmon := laurentMonomial_ne_zero (n := r + 2) (K := K) l
  have hfa : algebraMap K (FractionRing (MvPolynomial (Fin (r + 2)) K)) f ≠ 0 := (map_ne_zero _).2 hf0
  have t' : restrictToTorus r L K P = algebraMap K _ f * laurentMonomial (r + 2) K l * restrictToTorus r L K Q := t
  have hP : restrictToTorus r L K P ≠ 0 := by
    rw [t']; exact mul_ne_zero (mul_ne_zero hfa hmon) hQ
  have hαf : α f ≠ 0 := (map_ne_zero α).2 hf0
  refine ⟨Q, P, hP, ?_, ?_⟩
  · rw [map_inv₀, ← e]; field_simp
  · show restrictToTorus r L K Q = algebraMap K _ f⁻¹ * laurentMonomial (r + 2) K (-l) * restrictToTorus r L K P
    rw [map_inv₀, laurentMonomial_neg, t']; field_simp

def weightSpace (l : Fin (r + 2) → ℤ) : Submodule k K where
  carrier := {f | IsWeightVector α l f}
  add_mem' := hasWeight_add α
  zero_mem' := hasWeight_zero α l
  smul_mem' c _ hf := hasWeight_smul α c hf

theorem weightSpace_iSupIndep : iSupIndep (weightSpace α) := by
  classical
  apply iSupIndep_of_dfinsupp_lsum_injective
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  simp only [DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply, LinearMap.toAddMonoidHom_coe,
    Submodule.coe_subtype, DFinsupp.sum] at hv
  have h1 := hasTorusValue_sum α v.support (fun l => (v l : K))
    (fun l => algebraMap K _ (v l : K) * laurentMonomial (r + 2) K l) (fun l _ => (v l).2)
  rw [hv] at h1
  have h2 := hasTorusValue_unique α h1 (hasTorusValue_zero α)
  have h3 := laurentMonomial_linearIndependent v.support (fun l => (v l : K)) h2
  ext l
  by_cases hl : l ∈ v.support
  · simpa using h3 l hl
  · rw [DFinsupp.notMem_support_iff.1 hl]; rfl

theorem mul_mem_iSup_weightSpace {y z : K} {m : Fin (r + 2) → ℤ} (hy : y ∈ ⨆ l, weightSpace α l) (hz : z ∈ weightSpace α m) :
    y * z ∈ ⨆ l, weightSpace α l := by
  refine Submodule.iSup_induction (weightSpace α) (motive := fun y => y * z ∈ ⨆ l, weightSpace α l) hy ?_ ?_ ?_
  · exact fun l y hy => Submodule.mem_iSup_of_mem (l + m) (hasWeight_mul α hy hz)
  · simp
  · intro a b ha hb; rw [add_mul]; exact add_mem ha hb

section

variable {σ : Type} (β : FractionRing (MvPolynomial σ k) →ₐ[k] _root_.Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField r L (FractionRing (MvPolynomial σ k)))

theorem algebraMap_mem_iSup_weightSpace (hX : ∀ v, ∃ l, IsWeightVector β l (algebraMap (MvPolynomial σ k) _ (X v))) (p : MvPolynomial σ k) :
    algebraMap (MvPolynomial σ k) (FractionRing (MvPolynomial σ k)) p ∈ ⨆ l, weightSpace β l := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    exact Submodule.mem_iSup_of_mem 0 (hasWeight_algebraMap β a)
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p v hp =>
    obtain ⟨l, hl⟩ := hX v
    rw [map_mul]; exact mul_mem_iSup_weightSpace β hp hl

theorem exists_grading_of_homogeneous_variables (hX : ∀ v, ∃ l, IsWeightVector β l (algebraMap (MvPolynomial σ k) _ (X v))) :
    ∃ G : Desingularization.LogRegularModels.TorusGrading k (FractionRing (MvPolynomial σ k)) (r + 2), ∀ l f, f ∈ G.pc l ↔ IsWeightVector β l f :=
  ⟨{ pc := weightSpace β
     one := hasWeight_one β
     mul := fun _ _ _ _ hx hy => hasWeight_mul β hx hy
     inv := fun _ _ hx => hasWeight_inv β hx
     indep := weightSpace_iSupIndep β
     frac := fun x => by
       obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial σ k) x
       exact ⟨_, algebraMap_mem_iSup_weightSpace β hX a, _, algebraMap_mem_iSup_weightSpace β hX b,
         (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (nonZeroDivisors.ne_zero hb), rfl⟩ },
    fun _ _ => Iff.rfl⟩

end

end

end Desingularization.FunctorialResolution.JetTubes.CharacterGradings
