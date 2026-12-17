import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.MonomialSaturation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolytopeMonoidSaturation.PolytopeMonoid
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
universe u

section
variable {r m : ℕ}

def inlExponents (r m : ℕ) : (Fin r → ℤ) →+ (Fin (r + m) → ℤ) where
  toFun x := Fin.append x 0
  map_zero' := by funext j; refine Fin.addCases (fun i => ?_) (fun b => ?_) j <;> simp
  map_add' x y := by funext j; refine Fin.addCases (fun i => ?_) (fun b => ?_) j <;> simp

def inrExponents (r m : ℕ) : (Fin m → ℤ) →+ (Fin (r + m) → ℤ) where
  toFun z := Fin.append 0 z
  map_zero' := by funext j; refine Fin.addCases (fun i => ?_) (fun b => ?_) j <;> simp
  map_add' x y := by funext j; refine Fin.addCases (fun i => ?_) (fun b => ?_) j <;> simp

@[simp] theorem inlExponents_castAdd (x : Fin r → ℤ) (j : Fin r) : inlExponents r m x (Fin.castAdd m j) = x j := by
  simp [inlExponents]
@[simp] theorem inlExponents_natAdd (x : Fin r → ℤ) (b : Fin m) : inlExponents r m x (Fin.natAdd r b) = 0 := by
  simp [inlExponents]
@[simp] theorem inrExponents_castAdd (z : Fin m → ℤ) (j : Fin r) : inrExponents r m z (Fin.castAdd m j) = 0 := by
  simp [inrExponents]
@[simp] theorem inrExponents_natAdd (z : Fin m → ℤ) (b : Fin m) : inrExponents r m z (Fin.natAdd r b) = z b := by
  simp [inrExponents]

theorem eq_inlExponents_add_inrExponents (q : Fin (r + m) → ℤ) :
    q = inlExponents r m (fun j => q (Fin.castAdd m j)) + inrExponents r m (fun b => q (Fin.natAdd r b)) := by
  funext j; refine Fin.addCases (fun i => ?_) (fun b => ?_) j <;> simp

theorem zpow_finset_sum {G : Type*} [CommGroup G] (A : G) {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    A ^ (∑ i ∈ s, f i) = ∏ i ∈ s, A ^ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, zpow_add, ih]

theorem zpow_finset_sum_of_ne_zero {G : Type*} [CommGroupWithZero G] {A : G} (hA : A ≠ 0) {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    A ^ (∑ i ∈ s, f i) = ∏ i ∈ s, A ^ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, zpow_add₀ hA, ih]

def weightedVarSum (N : Fin m → ℕ) (B : Finset (Fin m)) (q : Fin (r + m) → ℤ) : ℤ := ∑ b ∈ B, (N b : ℤ) * q (Fin.natAdd r b)

variable {k : Type u} [Field k]

def prodNonnegExponents (m : ℕ) (Q : Set (k × (Fin r → ℤ))) : Set (k × (Fin (r + m) → ℤ)) :=
  {q | (q.1, fun j => q.2 (Fin.castAdd m j)) ∈ Q ∧ ∀ b, 0 ≤ q.2 (Fin.natAdd r b)}

def cubeMonoid (Q : Set (k × (Fin r → ℤ))) (a : k × (Fin r → ℤ)) (N : Fin m → ℕ) : Set (k × (Fin (r + m) → ℤ)) :=
  {q | ∀ B : Finset (Fin m), (q.1 * a.1 ^ weightedVarSum N B q.2, (fun j => q.2 (Fin.castAdd m j)) + weightedVarSum N B q.2 • a.2) ∈ Q}

def cubeVertices {n : ℕ} (t : Fin n → Fin r → kˣ) (a : k × (Fin r → ℤ)) (ha : a.1 ≠ 0) (N : Fin m → ℕ) : Fin (n * 2 ^ m) → Fin (r + m) → kˣ :=
  fun s => Fin.append (t (finProdFinEquiv.symm s).1) (fun b =>
    if finFunctionFinEquiv.symm (finProdFinEquiv.symm s).2 b = 1 then
      (Units.mk0 a.1 ha * ∏ i, t (finProdFinEquiv.symm s).1 i ^ a.2 i) ^ N b else 1)

theorem prod_append_pow_zpow_eq {G : Type*} [CommGroup G] (τ : Fin r → G) (α : G) (a₂ : Fin r → ℤ) (N : Fin m → ℕ) (β : Fin m → Fin 2)
    (q : Fin (r + m) → ℤ) :
    ∏ j, (Fin.append τ (fun b => if β b = 1 then (α * ∏ i, τ i ^ a₂ i) ^ N b else 1) j) ^ q j =
      α ^ weightedVarSum N (Finset.univ.filter fun b => β b = 1) q *
        ∏ i, τ i ^ ((fun j => q (Fin.castAdd m j)) + weightedVarSum N (Finset.univ.filter fun b => β b = 1) q • a₂) i := by
  set S := weightedVarSum N (Finset.univ.filter fun b => β b = 1) q with hS
  have h1 : ∏ b, (if β b = 1 then (α * ∏ i, τ i ^ a₂ i) ^ N b else 1) ^ q (Fin.natAdd r b) = (α * ∏ i, τ i ^ a₂ i) ^ S := by
    rw [hS]
    unfold weightedVarSum
    rw [Finset.sum_filter, zpow_finset_sum]
    refine Finset.prod_congr rfl fun b _ => ?_
    split_ifs
    · rw [← zpow_natCast, ← zpow_mul]
    · rw [one_zpow, zpow_zero]
  have h2 : ∏ i, τ i ^ ((fun j => q (Fin.castAdd m j)) + S • a₂) i = (∏ i, τ i ^ q (Fin.castAdd m i)) * (∏ i, τ i ^ a₂ i) ^ S := by
    rw [← Finset.prod_zpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, zpow_add, mul_comm S, zpow_mul]
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  rw [h1, h2, mul_zpow, mul_left_comm]

variable {vk : Valuation k NNReal}

theorem cubeMonoid_eq_polytopeMonoid_cubeVertices {n : ℕ} (t : Fin n → Fin r → kˣ) (a : k × (Fin r → ℤ)) (ha : a.1 ≠ 0) (N : Fin m → ℕ) :
    cubeMonoid (polytopeMonoid vk t) a N = polytopeMonoid vk (cubeVertices t a ha N) := by
  classical
  have key : ∀ (s₁ : Fin n) (β : Fin m → Fin 2) (q : k × (Fin (r + m) → ℤ)),
      q.1 * ((∏ j, (Fin.append (t s₁) (fun b => if β b = 1 then
          (Units.mk0 a.1 ha * ∏ i, t s₁ i ^ a.2 i) ^ N b else 1) j) ^ q.2 j : kˣ) : k) =
        q.1 * a.1 ^ weightedVarSum N (Finset.univ.filter fun b => β b = 1) q.2 *
          ((∏ i, t s₁ i ^ ((fun j => q.2 (Fin.castAdd m j)) +
            weightedVarSum N (Finset.univ.filter fun b => β b = 1) q.2 • a.2) i : kˣ) : k) := by
    intro s₁ β q
    rw [prod_append_pow_zpow_eq, Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_mk0, mul_assoc]
  ext q
  constructor
  · intro h s
    show vk (q.1 * ((∏ j, cubeVertices t a ha N s j ^ q.2 j : kˣ) : k)) ≤ 1
    unfold cubeVertices
    rw [key]
    exact h _ _
  · intro h B s₁
    have h' := h (finProdFinEquiv (s₁, finFunctionFinEquiv (fun b => if b ∈ B then 1 else 0)))
    have h'' : vk (q.1 * ((∏ j, cubeVertices t a ha N (finProdFinEquiv (s₁, finFunctionFinEquiv (fun b => if b ∈ B then 1 else 0))) j ^ q.2 j : kˣ) : k)) ≤ 1 := h'
    unfold cubeVertices at h''
    simp only [Equiv.symm_apply_apply] at h''
    rw [key] at h''
    have hB : (Finset.univ.filter fun b => (if b ∈ B then (1 : Fin 2) else 0) = 1) = B := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs with hb
      · simp [hb]
      · simp [hb]
    rw [hB] at h''
    exact h''

theorem isPolytopeMonoid_cubeMonoid {n : ℕ} (hn : 0 < n) (t : Fin n → Fin r → kˣ) (a : k × (Fin r → ℤ)) (ha : a.1 ≠ 0) (N : Fin m → ℕ) :
    IsPolytopeMonoid vk (cubeMonoid (polytopeMonoid vk t) a N) :=
  ⟨n * 2 ^ m, cubeVertices t a ha N, fun h => absurd h (Nat.mul_pos hn (by positivity)).ne', cubeMonoid_eq_polytopeMonoid_cubeVertices t a ha N⟩

theorem pow_nsmul_mem_polytopeMonoid {n : ℕ} {t : Fin n → Fin r → kˣ} {a : k × (Fin r → ℤ)} (ha : a ∈ polytopeMonoid vk t) (j : ℕ) :
    (a.1 ^ j, j • a.2) ∈ polytopeMonoid vk t := by
  induction j with
  | zero => simpa using (Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.one_mem_polytopeMonoid (vk := vk) (t := t))
  | succ j ih =>
    have h : (a.1 ^ j * a.1, j • a.2 + a.2) ∈ polytopeMonoid vk t := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.mul_mem_polytopeMonoid ih ha
    rwa [← pow_succ, ← succ_nsmul] at h

theorem inlExponents_mem_cubeMonoid {Q : Set (k × (Fin r → ℤ))} (a : k × (Fin r → ℤ)) (N : Fin m → ℕ) {p : k × (Fin r → ℤ)} (hp : p ∈ Q) :
    (p.1, inlExponents r m p.2) ∈ cubeMonoid Q a N := by
  intro B
  have hS : weightedVarSum N B (inlExponents r m p.2) = 0 := by simp [weightedVarSum]
  show (p.1 * a.1 ^ weightedVarSum N B (inlExponents r m p.2), (fun j => inlExponents r m p.2 (Fin.castAdd m j)) + weightedVarSum N B (inlExponents r m p.2) • a.2) ∈ Q
  rw [hS, zpow_zero, mul_one, zero_smul, add_zero]
  simpa using hp

theorem prodNonnegExponents_subset_cubeMonoid {n : ℕ} (t : Fin n → Fin r → kˣ) {a : k × (Fin r → ℤ)} (ha : a ∈ polytopeMonoid vk t) (N : Fin m → ℕ) :
    prodNonnegExponents m (polytopeMonoid vk t) ⊆ cubeMonoid (polytopeMonoid vk t) a N := by
  rintro q ⟨h1, h2⟩ B
  have hS : 0 ≤ weightedVarSum N B q.2 := Finset.sum_nonneg fun b _ => mul_nonneg (Int.natCast_nonneg _) (h2 b)
  obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le hS
  rw [hj]
  have := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.mul_mem_polytopeMonoid h1 (pow_nsmul_mem_polytopeMonoid ha j)
  simpa [zpow_natCast, natCast_zsmul] using this

theorem pow_sub_single_mem_cubeMonoid {n : ℕ} (t : Fin n → Fin r → kˣ) {a : k × (Fin r → ℤ)} (ha : a ∈ polytopeMonoid vk t) (ha0 : a.1 ≠ 0) (N : Fin m → ℕ)
    (b : Fin m) : (a.1 ^ N b, inlExponents r m (N b • a.2) - inrExponents r m (Pi.single b 1)) ∈ cubeMonoid (polytopeMonoid vk t) a N := by
  classical
  intro B
  have hx : (fun j => (inlExponents r m (N b • a.2) - inrExponents r m (Pi.single b 1)) (Fin.castAdd m j)) = N b • a.2 := by
    funext j; simp
  have hS : weightedVarSum N B (inlExponents r m (N b • a.2) - inrExponents r m (Pi.single b 1)) = if b ∈ B then -(N b : ℤ) else 0 := by
    have h : ∀ b', (N b' : ℤ) * (inlExponents r m (N b • a.2) - inrExponents r m (Pi.single b 1)) (Fin.natAdd r b') =
        if b' = b then -(N b : ℤ) else 0 := by
      intro b'
      simp only [Pi.sub_apply, inlExponents_natAdd, inrExponents_natAdd, Pi.single_apply]
      split_ifs with h
      · subst h; ring
      · ring
    unfold weightedVarSum
    simp only [h]
    rw [Finset.sum_ite_eq']
  show (a.1 ^ N b * a.1 ^ weightedVarSum N B (inlExponents r m (N b • a.2) - inrExponents r m (Pi.single b 1)),
    (fun j => (inlExponents r m (N b • a.2) - inrExponents r m (Pi.single b 1)) (Fin.castAdd m j)) +
      weightedVarSum N B (inlExponents r m (N b • a.2) - inrExponents r m (Pi.single b 1)) • a.2) ∈ polytopeMonoid vk t
  rw [hx, hS]
  split_ifs
  · have e1 : a.1 ^ N b * a.1 ^ (-(N b : ℤ)) = 1 := by
      rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ ha0)]
    have e2 : N b • a.2 + (-(N b : ℤ)) • a.2 = 0 := by rw [neg_smul, natCast_zsmul, add_neg_cancel]
    rw [e1, e2]
    exact Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.one_mem_polytopeMonoid
  · rw [zpow_zero, mul_one, zero_smul, add_zero]
    exact pow_nsmul_mem_polytopeMonoid ha _

theorem exists_pow_div_inlExponents_mem_cubeMonoid [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {n : ℕ} (t : Fin n → Fin r → kˣ) (a : k × (Fin r → ℤ)) (ha0 : a.1 ≠ 0) (N : Fin m → ℕ)
    {a₀ : k × (Fin r → ℤ)} (hord : ∀ q ∈ polytopeMonoid vk t, q.1 ≠ 0 → ∃ j : ℕ, (a₀.1 ^ j / q.1, j • a₀.2 - q.2) ∈ polytopeMonoid vk t) :
    ∀ q ∈ cubeMonoid (polytopeMonoid vk t) a N, q.1 ≠ 0 → ∃ j : ℕ, (a₀.1 ^ j / q.1, j • inlExponents r m a₀.2 - q.2) ∈ cubeMonoid (polytopeMonoid vk t) a N := by
  intro q _ hq0
  obtain ⟨c, hc0, hc1, hcq⟩ := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.exists_integral_mul_mem_polytopeMonoid (vk := vk) (cubeVertices t a ha0 N) (q.1⁻¹, -q.2)
  obtain ⟨j, hj⟩ := hord (c, 0) (Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.const_mem_polytopeMonoid hc1) hc0
  refine ⟨j, ?_⟩
  have h1 := inlExponents_mem_cubeMonoid a N hj
  rw [cubeMonoid_eq_polytopeMonoid_cubeVertices t a ha0 N] at h1 ⊢
  have h2 := Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.mul_mem_polytopeMonoid h1 hcq
  have e1 : a₀.1 ^ j / c * (c * q.1⁻¹) = a₀.1 ^ j / q.1 := by field_simp
  have e2 : inlExponents r m (j • a₀.2 - 0) + -q.2 = j • inlExponents r m a₀.2 - q.2 := by rw [sub_zero, map_nsmul, sub_eq_add_neg]
  have h3 : (a₀.1 ^ j / c * (c * q.1⁻¹), inlExponents r m (j • a₀.2 - 0) + -q.2) ∈ polytopeMonoid vk (cubeVertices t a ha0 N) := h2
  rwa [e1, e2] at h3
end

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Field K] [Algebra k K] [Field K'] [Algebra k K']

noncomputable def appendVarUnits (i : K →ₐ[k] K') {r m : ℕ} (e : Fin r → Kˣ) (v : Fin m → K') (hv : ∀ b, v b ≠ 0) :
    Fin (r + m) → K'ˣ :=
  Fin.append (fun j => Units.map (i : K →* K') (e j)) (fun b => Units.mk0 (v b) (hv b))

theorem laurentMonomial_appendVarUnits (i : K →ₐ[k] K') {r m : ℕ} (e : Fin r → Kˣ) (v : Fin m → K') (hv : ∀ b, v b ≠ 0)
    (q : Fin (r + m) → ℤ) :
    laurentMonomial (appendVarUnits i e v hv) q = i (laurentMonomial e (fun j => q (Fin.castAdd m j))) * ∏ b, v b ^ q (Fin.natAdd r b) := by
  unfold laurentMonomial appendVarUnits
  simp only [Units.coe_prod, Units.val_zpow_eq_zpow_val, Fin.prod_univ_add, Fin.append_left, Fin.append_right,
    Units.coe_map, MonoidHom.coe_coe, Units.val_mk0, map_prod, map_zpow₀, Units.val_mul]

theorem laurentMonomial_zsmul {r : ℕ} (e : Fin r → Kˣ) (S : ℤ) (a : Fin r → ℤ) : laurentMonomial e (S • a) = laurentMonomial e a ^ S := by
  show ((∏ i, e i ^ (S • a) i : Kˣ) : K) = ((∏ i, e i ^ a i : Kˣ) : K) ^ S
  rw [← Units.val_zpow_eq_zpow_val, ← Finset.prod_zpow]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_comm, zpow_mul]

theorem monomialTerm_eq {r : ℕ} (e : Fin r → Kˣ) (q : k × (Fin r → ℤ)) : monomialTerm e q = algebraMap k K q.1 * laurentMonomial e q.2 := rfl

theorem monomialTerm_ne_zero {r : ℕ} (e : Fin r → Kˣ) {q : k × (Fin r → ℤ)} (hq : q.1 ≠ 0) : monomialTerm e q ≠ 0 := by
  rw [monomialTerm_eq]; exact mul_ne_zero ((map_ne_zero _).2 hq) (laurentMonomial_ne_zero e _)

theorem monomialTerm_mul_zpow {r : ℕ} (e : Fin r → Kˣ) (c : k) (x : Fin r → ℤ) (a : k × (Fin r → ℤ)) (S : ℤ) :
    monomialTerm e (c * a.1 ^ S, x + S • a.2) = monomialTerm e (c, x) * monomialTerm e a ^ S := by
  simp only [monomialTerm_eq]
  rw [laurentMonomial_add, laurentMonomial_zsmul, map_mul, map_zpow₀, mul_zpow]
  ring

theorem monomialTerm_appendVarUnits (i : K →ₐ[k] K') {r m : ℕ} (e : Fin r → Kˣ) (v : Fin m → K') (hv : ∀ b, v b ≠ 0)
    (q : k × (Fin (r + m) → ℤ)) :
    monomialTerm (appendVarUnits i e v hv) q = i (monomialTerm e (q.1, fun j => q.2 (Fin.castAdd m j))) * ∏ b, v b ^ q.2 (Fin.natAdd r b) := by
  simp only [monomialTerm_eq]
  rw [laurentMonomial_appendVarUnits, map_mul, AlgHom.commutes, mul_assoc]

theorem monomialTerm_mem_of_mem_cubeMonoid (i : K →ₐ[k] K') {r m : ℕ} (e : Fin r → Kˣ) (v : Fin m → K') (hv0 : ∀ b, v b ≠ 0)
    {Q : Set (k × (Fin r → ℤ))} {a : k × (Fin r → ℤ)} (ha0 : a.1 ≠ 0) (N : Fin m → ℕ) (D : Subalgebra vk.integer K')
    (h1 : ∀ p ∈ Q, i (monomialTerm e p) ∈ D) (h2 : ∀ b, v b ∈ D) (h3 : ∀ b, i (monomialTerm e a) ^ N b / v b ∈ D)
    {q : k × (Fin (r + m) → ℤ)} (hq : q ∈ cubeMonoid Q a N) : monomialTerm (appendVarUnits i e v hv0) q ∈ D := by
  classical
  have hT0 : i (monomialTerm e a) ≠ 0 := (map_ne_zero i).2 (monomialTerm_ne_zero e ha0)
  let F : Fin m → K' := fun b => if q.2 (Fin.natAdd r b) < 0 then (i (monomialTerm e a) ^ N b / v b) ^ (-q.2 (Fin.natAdd r b)).toNat
    else v b ^ (q.2 (Fin.natAdd r b)).toNat
  have hF : ∀ b, F b ∈ D := fun b => by
    dsimp only [F]
    split_ifs
    exacts [D.pow_mem (h3 b) _, D.pow_mem (h2 b) _]
  have hFe : ∀ b, F b = (if q.2 (Fin.natAdd r b) < 0 then i (monomialTerm e a) ^ (-((N b : ℤ) * q.2 (Fin.natAdd r b))) else 1) *
      v b ^ q.2 (Fin.natAdd r b) := by
    intro b
    dsimp only [F]
    split_ifs with h
    · rw [← zpow_natCast (i (monomialTerm e a) ^ N b / v b), Int.toNat_of_nonneg (by omega), div_zpow, zpow_neg (v b), div_inv_eq_mul,
        ← zpow_natCast (i (monomialTerm e a)), ← zpow_mul, mul_neg]
    · rw [one_mul, ← zpow_natCast, Int.toNat_of_nonneg (by omega)]
  have hprod : ∏ b, F b = i (monomialTerm e a) ^ (-weightedVarSum N (Finset.univ.filter fun b => q.2 (Fin.natAdd r b) < 0) q.2) *
      ∏ b, v b ^ q.2 (Fin.natAdd r b) := by
    simp only [hFe]
    rw [Finset.prod_mul_distrib]
    congr 1
    unfold weightedVarSum
    rw [Finset.sum_filter, ← Finset.sum_neg_distrib, zpow_finset_sum_of_ne_zero hT0]
    refine Finset.prod_congr rfl fun b _ => ?_
    split_ifs
    · rfl
    · rw [neg_zero, zpow_zero]
  have key : monomialTerm (appendVarUnits i e v hv0) q = i (monomialTerm e (q.1 * a.1 ^ weightedVarSum N (Finset.univ.filter fun b => q.2 (Fin.natAdd r b) < 0) q.2,
      (fun j => q.2 (Fin.castAdd m j)) + weightedVarSum N (Finset.univ.filter fun b => q.2 (Fin.natAdd r b) < 0) q.2 • a.2)) * ∏ b, F b := by
    rw [monomialTerm_appendVarUnits, hprod, monomialTerm_mul_zpow, map_mul, map_zpow₀, mul_assoc, ← mul_assoc (i (monomialTerm e a) ^ _), ← zpow_add₀ hT0,
      add_neg_cancel, zpow_zero, one_mul]
  rw [key]
  exact D.mul_mem (h1 _ (hq _)) (D.prod_mem fun b _ => hF b)

end
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood
