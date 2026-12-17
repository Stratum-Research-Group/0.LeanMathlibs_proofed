import Mathlib

namespace Foliation.AllRanks.Local.TerminalCase

open Matrix

variable {k L : Type*} [CommRing k] [Field L] [Algebra k L]

def connectionApply (δ : Derivation k L L) {q : ℕ} (B : Matrix (Fin q) (Fin q) L) (v : Fin q → L) : Fin q → L :=
  (fun l => δ (v l)) + v ᵥ* B

def entrywiseDerivMatrix (δ : Derivation k L L) {m n : Type*} (A : Matrix m n L) : Matrix m n L := fun i j => δ (A i j)

structure AlmostFlatConnectionData {q ρ : ℕ} (a N : ℕ) (R : Subring L) (ω : L) (δ : Fin ρ → Derivation k L L)
    (B S U : Fin ρ → Matrix (Fin q) (Fin q) L) (c : Fin ρ → Fin ρ → Fin ρ → L)
    (V : Fin ρ → Fin ρ → Derivation k L L) (Em : Fin ρ → Fin ρ → Matrix (Fin q) (Fin q) L) : Prop where
  ω0 : ω ≠ 0
  ωR : ω ∈ R
  δR : ∀ j, ∀ r ∈ R, δ j r ∈ R
  δω : ∀ j, ∃ g ∈ R, δ j ω = ω * g
  basisChangeInv_mul_basisChange_eq_one : ∀ j, U j * S j = 1
  pow_mul_basisChange_mem : ∀ j i l, ω ^ a * S j i l ∈ R
  pow_mul_basisChangeInv_mem : ∀ j i l, ω ^ a * U j i l ∈ R
  transformedConnection_mem : ∀ j i l, ((entrywiseDerivMatrix (δ j) (S j) + S j * B j) * U j) i l ∈ R
  structureConst_mem : ∀ i j l, c i j l ∈ R
  defectDerivation_mem : ∀ i j, ∀ r ∈ R, V i j r ∈ R
  Vω : ∀ i j, ∃ g ∈ R, V i j ω = ω * g
  defectMatrix_mem : ∀ i j s t, Em i j s t ∈ R
  bracket_eq : ∀ i j (x : L), δ i (δ j x) - δ j (δ i x) = ∑ l, c i j l * δ l x + ω ^ N * V i j x
  curvature_eq : ∀ i j, entrywiseDerivMatrix (δ i) (B j) - entrywiseDerivMatrix (δ j) (B i) + B j * B i - B i * B j =
    ∑ l, c i j l • B l + ω ^ N • Em i j
  two_mul_rank_mul_le_exponent : 2 * ρ * a ≤ N

section scal
variable (R : Subring L) (ω : L)

theorem derivation_pow_eq_of_apply_eq_mul (D : Derivation k L L) {g : L} (hg : D ω = ω * g) (n : ℕ) :
    D (ω ^ n) = (n : L) * ω ^ n * g := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Derivation.leibniz, ih, hg]
    simp only [smul_eq_mul]; push_cast; ring

theorem pow_mul_derivation_mem_of_pow_mul_mem (D : Derivation k L L) (DR : ∀ r ∈ R, D r ∈ R) {g : L} (gR : g ∈ R) (hg : D ω = ω * g)
    (n : ℕ) (x : L) (hx : ω ^ n * x ∈ R) : ω ^ n * D x ∈ R := by
  have h1 : D (ω ^ n * x) = ω ^ n * D x + x * ((n : L) * ω ^ n * g) := by
    rw [Derivation.leibniz, derivation_pow_eq_of_apply_eq_mul ω D hg, smul_eq_mul, smul_eq_mul]
  have h2 : ω ^ n * D x = D (ω ^ n * x) - (n : L) * g * (ω ^ n * x) := by rw [h1]; ring
  rw [h2]
  exact R.sub_mem (DR _ hx) (R.mul_mem (R.mul_mem (natCast_mem R n) gR) hx)

end scal

def ScaledIntegral (R : Subring L) (ω : L) {q : ℕ} (n : ℕ) (v : Fin q → L) : Prop := ∀ l, ω ^ n * v l ∈ R

def ScaledRowSpan (R : Subring L) (ω : L) {q : ℕ} (S : Matrix (Fin q) (Fin q) L) (n : ℕ) (v : Fin q → L) : Prop :=
  ∃ r : Fin q → L, ScaledIntegral R ω n r ∧ v = r ᵥ* S

section lat
variable {R : Subring L} {ω : L} {q : ℕ}

theorem finsetSum_mem_subring {ι : Type*} (s : Finset ι) (f : ι → L) (h : ∀ i ∈ s, f i ∈ R) : ∑ i ∈ s, f i ∈ R :=
  R.sum_mem h

theorem ScaledIntegral.toScaledRowSpan {a n : ℕ} {S U : Matrix (Fin q) (Fin q) L} (hUS : U * S = 1)
    (hU : ∀ i l, ω ^ a * U i l ∈ R) {v : Fin q → L} (hv : ScaledIntegral R ω n v) : ScaledRowSpan R ω S (n + a) v := by
  refine ⟨v ᵥ* U, fun i => ?_, ?_⟩
  · simp only [vecMul, dotProduct, Finset.mul_sum]
    refine R.sum_mem fun l _ => ?_
    have : ω ^ (n + a) * (v l * U l i) = (ω ^ n * v l) * (ω ^ a * U l i) := by ring
    rw [this]; exact R.mul_mem (hv l) (hU l i)
  · rw [vecMul_vecMul, hUS, vecMul_one]

theorem ScaledRowSpan.toScaledIntegral {a n : ℕ} {S : Matrix (Fin q) (Fin q) L} (hS : ∀ i l, ω ^ a * S i l ∈ R)
    {v : Fin q → L} (hv : ScaledRowSpan R ω S n v) : ScaledIntegral R ω (n + a) v := by
  obtain ⟨r, hr, rfl⟩ := hv
  intro l
  simp only [vecMul, dotProduct, Finset.mul_sum]
  refine R.sum_mem fun i _ => ?_
  have : ω ^ (n + a) * (r i * S i l) = (ω ^ n * r i) * (ω ^ a * S i l) := by ring
  rw [this]; exact R.mul_mem (hr i) (hS i l)

theorem connectionApply_vecMul (δ : Derivation k L L) (B S : Matrix (Fin q) (Fin q) L) (r : Fin q → L) :
    connectionApply δ B (r ᵥ* S) = (fun i => δ (r i)) ᵥ* S + r ᵥ* (entrywiseDerivMatrix δ S + S * B) := by
  funext l
  simp only [connectionApply, vecMul, dotProduct, Pi.add_apply, map_sum, Derivation.leibniz, smul_eq_mul,
    entrywiseDerivMatrix, Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib, _root_.mul_add, Finset.mul_sum]
  have e1 : ∑ x, S x l * δ (r x) = ∑ x, δ (r x) * S x l := by simp [mul_comm]
  have e2 : ∑ x, (∑ y, r y * S y x) * B x l = ∑ x, ∑ i, r x * (S x i * B i l) := by
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]; simp [_root_.mul_assoc]
  rw [e1, e2]; ring

end lat

def entrywiseDerivVec (δ : Derivation k L L) {q : ℕ} (v : Fin q → L) : Fin q → L := fun t => δ (v t)

section vec
variable {q : ℕ}

theorem connectionApply_eq (δ : Derivation k L L) (B : Matrix (Fin q) (Fin q) L) (v : Fin q → L) :
    connectionApply δ B v = entrywiseDerivVec δ v + v ᵥ* B := rfl

theorem entrywiseDerivVec_add (δ : Derivation k L L) (v w : Fin q → L) : entrywiseDerivVec δ (v + w) = entrywiseDerivVec δ v + entrywiseDerivVec δ w := by
  funext t; simp [entrywiseDerivVec]

theorem entrywiseDerivVec_sub (δ : Derivation k L L) (v w : Fin q → L) : entrywiseDerivVec δ (v - w) = entrywiseDerivVec δ v - entrywiseDerivVec δ w := by
  funext t; simp [entrywiseDerivVec]

theorem entrywiseDerivVec_vecMul (δ : Derivation k L L) (v : Fin q → L) (A : Matrix (Fin q) (Fin q) L) :
    entrywiseDerivVec δ (v ᵥ* A) = entrywiseDerivVec δ v ᵥ* A + v ᵥ* entrywiseDerivMatrix δ A := by
  funext t
  simp only [entrywiseDerivVec, vecMul, dotProduct, map_sum, Derivation.leibniz, smul_eq_mul, Pi.add_apply, entrywiseDerivMatrix,
    Finset.sum_add_distrib]
  rw [add_comm]
  congr 1 <;> (refine Finset.sum_congr rfl fun s _ => ?_; ring)

end vec

section main
variable {q ρ a N : ℕ} {R : Subring L} {ω : L} {δ : Fin ρ → Derivation k L L}
  {B S U : Fin ρ → Matrix (Fin q) (Fin q) L} {c : Fin ρ → Fin ρ → Fin ρ → L}
  {V : Fin ρ → Fin ρ → Derivation k L L} {Em : Fin ρ → Fin ρ → Matrix (Fin q) (Fin q) L}

theorem ScaledIntegral.mono {n m : ℕ} (hω : ω ∈ R) {v : Fin q → L} (hv : ScaledIntegral R ω n v) (h : n ≤ m) :
    ScaledIntegral R ω m v := by
  intro l
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, mul_comm (ω ^ n), _root_.mul_assoc]
  exact R.mul_mem (R.pow_mem hω d) (hv l)

theorem AlmostFlatConnectionData.connectionApply_scaledRowSpan (H : AlmostFlatConnectionData a N R ω δ B S U c V Em) (j : Fin ρ) {n : ℕ} {v : Fin q → L}
    (hv : ScaledRowSpan R ω (S j) n v) : ScaledRowSpan R ω (S j) n (connectionApply (δ j) (B j) v) := by
  obtain ⟨r, hr, rfl⟩ := hv
  obtain ⟨g, gR, hg⟩ := H.δω j
  refine ⟨(fun i => δ j (r i)) + r ᵥ* ((entrywiseDerivMatrix (δ j) (S j) + S j * B j) * U j), fun i => ?_, ?_⟩
  · simp only [Pi.add_apply, _root_.mul_add]
    refine R.add_mem (pow_mul_derivation_mem_of_pow_mul_mem R ω (δ j) (H.δR j) gR hg n (r i) (hr i)) ?_
    simp only [vecMul, dotProduct, Finset.mul_sum]
    refine R.sum_mem fun l _ => ?_
    rw [← _root_.mul_assoc]; exact R.mul_mem (hr l) (H.transformedConnection_mem j l i)
  · rw [connectionApply_vecMul, Matrix.add_vecMul, vecMul_vecMul, Matrix.mul_assoc, H.basisChangeInv_mul_basisChange_eq_one j, Matrix.mul_one]

theorem AlmostFlatConnectionData.iterate_connectionApply_scaledRowSpan (H : AlmostFlatConnectionData a N R ω δ B S U c V Em) (j : Fin ρ) {n : ℕ} (m : ℕ) {v : Fin q → L}
    (hv : ScaledRowSpan R ω (S j) n v) : ScaledRowSpan R ω (S j) n ((connectionApply (δ j) (B j))^[m] v) := by
  induction m with
  | zero => simpa using hv
  | succ m ih => rw [Function.iterate_succ_apply']; exact H.connectionApply_scaledRowSpan j ih

theorem AlmostFlatConnectionData.iterate_connectionApply_scaledIntegral (H : AlmostFlatConnectionData a N R ω δ B S U c V Em) (j : Fin ρ) {n : ℕ} (m : ℕ) {v : Fin q → L}
    (hv : ScaledIntegral R ω n v) : ScaledIntegral R ω (n + 2 * a) ((connectionApply (δ j) (B j))^[m] v) := by
  have h1 := ScaledIntegral.toScaledRowSpan (H.basisChangeInv_mul_basisChange_eq_one j) (H.pow_mul_basisChangeInv_mem j) hv
  have h2 := ScaledRowSpan.toScaledIntegral (H.pow_mul_basisChange_mem j) (H.iterate_connectionApply_scaledRowSpan j m h1)
  have : n + a + a = n + 2 * a := by ring
  rwa [this] at h2

variable (δ B) in

def connectionNat (j : ℕ) (v : Fin q → L) : Fin q → L :=
  if h : j < ρ then connectionApply (δ ⟨j, h⟩) (B ⟨j, h⟩) v else v

variable (δ B) in

def orderedConnectionWord (e : ℕ → ℕ) : ℕ → ℕ → (Fin q → L) → (Fin q → L)
  | 0, _, v => v
  | n + 1, i, v => (connectionNat δ B i)^[e i] (orderedConnectionWord e n (i + 1) v)

theorem AlmostFlatConnectionData.iterate_connectionNat_scaledIntegral (H : AlmostFlatConnectionData a N R ω δ B S U c V Em) (j : ℕ) {n : ℕ} (m : ℕ) {v : Fin q → L}
    (hv : ScaledIntegral R ω n v) : ScaledIntegral R ω (n + 2 * a) ((connectionNat δ B j)^[m] v) := by
  by_cases hj : j < ρ
  · have : connectionNat δ B j = connectionApply (δ ⟨j, hj⟩) (B ⟨j, hj⟩) := by funext v; simp [connectionNat, hj]
    rw [this]; exact H.iterate_connectionApply_scaledIntegral _ m hv
  · have : connectionNat (q := q) δ B j = id := by funext v; simp [connectionNat, hj]
    rw [this, Function.iterate_id]; exact hv.mono H.ωR (by omega)

theorem AlmostFlatConnectionData.orderedConnectionWord_scaledIntegral (H : AlmostFlatConnectionData a N R ω δ B S U c V Em) (e : ℕ → ℕ) (n : ℕ) :
    ∀ (i m : ℕ) (v : Fin q → L), ScaledIntegral R ω m v → ScaledIntegral R ω (m + 2 * a * n) (orderedConnectionWord δ B e n i v) := by
  induction n with
  | zero => intro i m v hv; simpa [orderedConnectionWord] using hv
  | succ n ih =>
    intro i m v hv
    have h1 := H.iterate_connectionNat_scaledIntegral i (e i) (ih (i + 1) m v hv)
    simp only [orderedConnectionWord]
    have : m + 2 * a * n + 2 * a = m + 2 * a * (n + 1) := by ring
    rwa [this] at h1

theorem orderedConnectionWord_congr (e e' : ℕ → ℕ) (n : ℕ) :
    ∀ (i : ℕ) (v : Fin q → L), (∀ t, i ≤ t → t < i + n → e t = e' t) →
      orderedConnectionWord δ B e n i v = orderedConnectionWord δ B e' n i v := by
  induction n with
  | zero => intro i v _; rfl
  | succ n ih =>
    intro i v h
    simp only [orderedConnectionWord]
    rw [h i le_rfl (by omega), ih (i + 1) v (fun t h1 h2 => h t (by omega) (by omega))]

theorem orderedConnectionWord_skip_zero_exponents (e : ℕ → ℕ) (s : ℕ) :
    ∀ (i n : ℕ) (v : Fin q → L), (∀ t, i ≤ t → t < i + s → e t = 0) → s ≤ n →
      orderedConnectionWord δ B e n i v = orderedConnectionWord δ B e (n - s) (i + s) v := by
  induction s with
  | zero => intro i n v _ _; rfl
  | succ s ih =>
    intro i n v h hs
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    simp only [orderedConnectionWord]
    rw [h i le_rfl (by omega), Function.iterate_zero, id,
      ih (i + 1) n' v (fun t h1 h2 => h t (by omega) (by omega)) (by omega)]
    congr 1 <;> omega

theorem orderedConnectionWord_zero_exponents (n : ℕ) : ∀ (i : ℕ) (v : Fin q → L), orderedConnectionWord δ B (fun _ => 0) n i v = v := by
  induction n with
  | zero => intro i v; rfl
  | succ n ih => intro i v; simp only [orderedConnectionWord, Function.iterate_zero, id]; exact ih _ _

theorem orderedConnectionWord_update_succ (e : ℕ → ℕ) (n i : ℕ) (v : Fin q → L) :
    orderedConnectionWord δ B (Function.update e i (e i + 1)) (n + 1) i v = connectionNat δ B i (orderedConnectionWord δ B e (n + 1) i v) := by
  simp only [orderedConnectionWord, Function.update_self]
  rw [orderedConnectionWord_congr (Function.update e i (e i + 1)) e n (i + 1) v
    (fun t h1 _ => by rw [Function.update_of_ne (by omega)])]
  rw [Function.iterate_succ_apply']

theorem orderedConnectionWord_eq_connectionNat_of_succ (e : ℕ → ℕ) (n i m : ℕ) (he : e i = m + 1) (v : Fin q → L) :
    orderedConnectionWord δ B e (n + 1) i v = connectionNat δ B i (orderedConnectionWord δ B (Function.update e i m) (n + 1) i v) := by
  have := orderedConnectionWord_update_succ (δ := δ) (B := B) (Function.update e i m) n i v
  rw [Function.update_self, Function.update_idem, ← he, Function.update_eq_self] at this
  exact this

end main

section pbw
variable {q ρ a N : ℕ} {R : Subring L} {ω : L} {δ : Fin ρ → Derivation k L L}
  {B S U : Fin ρ → Matrix (Fin q) (Fin q) L} {c : Fin ρ → Fin ρ → Fin ρ → L}
  {V : Fin ρ → Fin ρ → Derivation k L L} {Em : Fin ρ → Fin ρ → Matrix (Fin q) (Fin q) L}

theorem vecMul_sum_smul_matrix {ι : Type*} [Fintype ι] (v : Fin q → L) (cf : ι → L)
    (A : ι → Matrix (Fin q) (Fin q) L) : v ᵥ* (∑ l, cf l • A l) = ∑ l, cf l • (v ᵥ* A l) := by
  funext t
  simp only [vecMul, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_apply,
    Pi.smul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun s _ => ?_
  ring

theorem AlmostFlatConnectionData.connectionApply_commutator (H : AlmostFlatConnectionData a N R ω δ B S U c V Em) (i j : Fin ρ) (v : Fin q → L) :
    connectionApply (δ i) (B i) (connectionApply (δ j) (B j) v) - connectionApply (δ j) (B j) (connectionApply (δ i) (B i) v) =
      ∑ l, c i j l • connectionApply (δ l) (B l) v + ω ^ N • (entrywiseDerivVec (V i j) v + v ᵥ* Em i j) := by
  have hc : entrywiseDerivVec (δ i) (entrywiseDerivVec (δ j) v) - entrywiseDerivVec (δ j) (entrywiseDerivVec (δ i) v) =
      ∑ l, c i j l • entrywiseDerivVec (δ l) v + ω ^ N • entrywiseDerivVec (V i j) v := by
    funext t
    simp only [entrywiseDerivVec, Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact H.bracket_eq i j (v t)
  have hf : v ᵥ* (entrywiseDerivMatrix (δ i) (B j) - entrywiseDerivMatrix (δ j) (B i) + B j * B i - B i * B j) =
      ∑ l, c i j l • (v ᵥ* B l) + ω ^ N • (v ᵥ* Em i j) := by
    rw [H.curvature_eq, Matrix.vecMul_add, vecMul_sum_smul_matrix, Matrix.vecMul_smul]
  calc connectionApply (δ i) (B i) (connectionApply (δ j) (B j) v) - connectionApply (δ j) (B j) (connectionApply (δ i) (B i) v)
      = (entrywiseDerivVec (δ i) (entrywiseDerivVec (δ j) v) - entrywiseDerivVec (δ j) (entrywiseDerivVec (δ i) v)) +
          v ᵥ* (entrywiseDerivMatrix (δ i) (B j) - entrywiseDerivMatrix (δ j) (B i) + B j * B i - B i * B j) := by
        simp only [connectionApply_eq, entrywiseDerivVec_add, entrywiseDerivVec_vecMul, Matrix.add_vecMul, vecMul_vecMul, Matrix.vecMul_add,
          Matrix.vecMul_sub]
        abel
    _ = ∑ l, c i j l • connectionApply (δ l) (B l) v + ω ^ N • (entrywiseDerivVec (V i j) v + v ᵥ* Em i j) := by
        rw [hc, hf]
        simp only [connectionApply_eq, smul_add, Finset.sum_add_distrib]
        abel

theorem connectionApply_add (δ : Derivation k L L) (B : Matrix (Fin q) (Fin q) L) (x y : Fin q → L) :
    connectionApply δ B (x + y) = connectionApply δ B x + connectionApply δ B y := by
  simp only [connectionApply_eq, entrywiseDerivVec_add, Matrix.add_vecMul]; abel

theorem connectionApply_zero (δ : Derivation k L L) (B : Matrix (Fin q) (Fin q) L) :
    connectionApply δ B (0 : Fin q → L) = 0 := by
  funext t; simp [connectionApply]

theorem connectionApply_smul (δ : Derivation k L L) (B : Matrix (Fin q) (Fin q) L) (r : L) (x : Fin q → L) :
    connectionApply δ B (r • x) = δ r • x + r • connectionApply δ B x := by
  funext t
  simp only [connectionApply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Derivation.leibniz, vecMul, dotProduct,
    _root_.mul_add, Finset.mul_sum, _root_.mul_assoc]
  ring

theorem connectionApply_mem_of_span_le (δ : Derivation k L L) (B : Matrix (Fin q) (Fin q) L) (hδ : ∀ r ∈ R, δ r ∈ R)
    (G : Set (Fin q → L)) (M' : Submodule R (Fin q → L)) (hG : ∀ w ∈ G, connectionApply δ B w ∈ M')
    (hle : Submodule.span R G ≤ M') : ∀ x ∈ Submodule.span R G, connectionApply δ B x ∈ M' := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem w hw => exact hG w hw
  | zero => rw [connectionApply_zero]; exact M'.zero_mem
  | add x y _ _ hx hy => rw [connectionApply_add]; exact M'.add_mem hx hy
  | smul r x hx0 hx =>
    have e : (r • x : Fin q → L) = (r : L) • x := rfl
    rw [e, connectionApply_smul]
    refine M'.add_mem ?_ ?_
    · have : (δ (r : L) • x : Fin q → L) = (⟨δ r, hδ r r.2⟩ : R) • x := rfl
      rw [this]; exact M'.smul_mem _ (hle hx0)
    · have : ((r : L) • connectionApply δ B x : Fin q → L) = r • connectionApply δ B x := rfl
      rw [this]; exact M'.smul_mem _ hx

end pbw

section pbw2
variable {q ρ a N : ℕ} {R : Subring L} {ω : L} {δ : Fin ρ → Derivation k L L}
  {B S U : Fin ρ → Matrix (Fin q) (Fin q) L} {c : Fin ρ → Fin ρ → Fin ρ → L}
  {V : Fin ρ → Fin ρ → Derivation k L L} {Em : Fin ρ → Fin ρ → Matrix (Fin q) (Fin q) L}

variable (R ω δ B) in

def orderedWordImage (d : ℕ) : Set (Fin q → L) :=
  {w | ∃ (e : ℕ → ℕ) (v : Fin q → L), (∑ t ∈ Finset.range ρ, e t) ≤ d ∧ ScaledIntegral R ω 0 v ∧
    w = orderedConnectionWord δ B e ρ 0 v}

theorem orderedWordImage_mono {d d' : ℕ} (h : d ≤ d') : orderedWordImage R ω δ B (q := q) d ⊆ orderedWordImage R ω δ B d' := by
  rintro w ⟨e, v, he, hv, rfl⟩; exact ⟨e, v, he.trans h, hv, rfl⟩

theorem mem_span_orderedWordImage_of_scaledIntegral_zero {d : ℕ} {v : Fin q → L} (hv : ScaledIntegral R ω 0 v) :
    v ∈ Submodule.span R (orderedWordImage R ω δ B d) :=
  Submodule.subset_span ⟨fun _ => 0, v, by simp, hv, (orderedConnectionWord_zero_exponents _ _ _).symm⟩

theorem sum_range_update_add_apply (e : ℕ → ℕ) {j : ℕ} (hj : j < ρ) (b : ℕ) :
    (∑ t ∈ Finset.range ρ, Function.update e j b t) + e j = (∑ t ∈ Finset.range ρ, e t) + b := by
  have hm : j ∈ Finset.range ρ := Finset.mem_range.mpr hj
  rw [Finset.sum_update_of_mem hm, Finset.sdiff_singleton_eq_erase, ← Finset.add_sum_erase _ e hm]
  ring

theorem connectionNat_val (j : Fin ρ) : connectionNat δ B j.val = connectionApply (q := q) (δ j) (B j) := by
  funext v; simp [connectionNat, j.2]

theorem AlmostFlatConnectionData.scaledIntegral_zero_pow_smul_defect (H : AlmostFlatConnectionData a N R ω δ B S U c V Em) (i j : Fin ρ) {X : Fin q → L}
    (hX : ScaledIntegral R ω (2 * a * ρ) X) : ScaledIntegral R ω 0 (ω ^ N • (entrywiseDerivVec (V i j) X + X ᵥ* Em i j)) := by
  intro t
  obtain ⟨g, gR, hg⟩ := H.Vω i j
  generalize hmdef : 2 * a * ρ = m at hX
  have hm : m ≤ N := by have := H.two_mul_rank_mul_le_exponent; rw [← hmdef]; linarith [this]
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hm
  have key : ∀ y : L, ω ^ m * y ∈ R → ω ^ N * y ∈ R := fun y hy => by
    have : ω ^ N * y = ω ^ d * (ω ^ m * y) := by rw [hd, pow_add]; ring
    rw [this]; exact R.mul_mem (R.pow_mem H.ωR d) hy
  simp only [pow_zero, _root_.one_mul, Pi.smul_apply, Pi.add_apply, smul_eq_mul, entrywiseDerivVec, _root_.mul_add]
  refine R.add_mem (key _ (pow_mul_derivation_mem_of_pow_mul_mem R ω (V i j) (H.defectDerivation_mem i j) gR hg _ _ (hX t))) (key _ ?_)
  simp only [vecMul, dotProduct, Finset.mul_sum]
  refine R.sum_mem fun s _ => ?_
  rw [← _root_.mul_assoc]; exact R.mul_mem (hX s) (H.defectMatrix_mem i j s t)

theorem AlmostFlatConnectionData.connectionNat_orderedConnectionWord_mem_span (H : AlmostFlatConnectionData a N R ω δ B S U c V Em) (d : ℕ) :
    ∀ j, j < ρ → ∀ (e : ℕ → ℕ) (v : Fin q → L), (∑ t ∈ Finset.range ρ, e t) ≤ d → ScaledIntegral R ω 0 v →
      connectionNat δ B j (orderedConnectionWord δ B e ρ 0 v) ∈ Submodule.span R (orderedWordImage R ω δ B (d + 1)) := by
  induction d using Nat.strong_induction_on with
  | _ d IHd =>
  intro j
  induction j using Nat.strong_induction_on with
  | _ j IHj =>
  intro hj e v he hv
  by_cases hA : ∀ t, t < j → e t = 0
  ·
    obtain ⟨m, hm⟩ : ∃ m, ρ - j = m + 1 := ⟨ρ - j - 1, by omega⟩
    have h1 : orderedConnectionWord δ B e ρ 0 v = orderedConnectionWord δ B e (m + 1) j v := by
      rw [orderedConnectionWord_skip_zero_exponents e j 0 ρ v (fun t _ h => hA t (by omega)) hj.le]; simp [hm]
    set e' := Function.update e j (e j + 1) with he'
    have h2 : orderedConnectionWord δ B e' (m + 1) j v = orderedConnectionWord δ B e' ρ 0 v := by
      rw [orderedConnectionWord_skip_zero_exponents e' j 0 ρ v (fun t _ h => by
        rw [he', Function.update_of_ne (by omega)]; exact hA t (by omega)) hj.le]; simp [hm]
    rw [h1, ← orderedConnectionWord_update_succ, h2]
    refine Submodule.subset_span ⟨e', v, ?_, hv, rfl⟩
    have := sum_range_update_add_apply e hj (e j + 1)
    rw [← he'] at this
    omega
  · push Not at hA
    have hex : ∃ t, t < j ∧ e t ≠ 0 := hA
    classical
    set i0 := Nat.find hex with hi0
    have hi0j : i0 < j := (Nat.find_spec hex).1
    have hei0 : e i0 ≠ 0 := (Nat.find_spec hex).2
    have hlow : ∀ t, t < i0 → e t = 0 := fun t ht => by
      have := Nat.find_min hex ht
      push Not at this
      exact this (by omega)
    obtain ⟨m, hm⟩ : ∃ m, e i0 = m + 1 := ⟨e i0 - 1, by omega⟩
    set em := Function.update e i0 m with hem
    obtain ⟨p, hp⟩ : ∃ p, ρ - i0 = p + 1 := ⟨ρ - i0 - 1, by omega⟩
    have hX : orderedConnectionWord δ B e ρ 0 v = connectionNat δ B i0 (orderedConnectionWord δ B em ρ 0 v) := by
      rw [orderedConnectionWord_skip_zero_exponents e i0 0 ρ v (fun t _ h => hlow t (by omega)) (by omega), zero_add, hp,
        orderedConnectionWord_eq_connectionNat_of_succ e p i0 m hm v,
        orderedConnectionWord_skip_zero_exponents em i0 0 ρ v (fun t _ h => by
          rw [hem, Function.update_of_ne (by omega)]; exact hlow t (by omega)) (by omega), zero_add, hp]
    set X := orderedConnectionWord δ B em ρ 0 v with hXdef
    have hdeg : (∑ t ∈ Finset.range ρ, em t) + 1 = ∑ t ∈ Finset.range ρ, e t := by
      have := sum_range_update_add_apply e (show i0 < ρ by omega) m
      rw [← hem, hm] at this
      omega
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    have hemd : (∑ t ∈ Finset.range ρ, em t) ≤ d' := by omega
    have hXb : ScaledIntegral R ω (2 * a * ρ) X := by
      have := H.orderedConnectionWord_scaledIntegral em ρ 0 0 v hv; simpa using this

    set J : Fin ρ := ⟨j, hj⟩
    set I : Fin ρ := ⟨i0, by omega⟩
    have hJ : connectionNat δ B j = connectionApply (δ J) (B J) := connectionNat_val J
    have hI : connectionNat δ B i0 = connectionApply (δ I) (B I) := connectionNat_val I
    have hsub : Submodule.span R (orderedWordImage R ω δ B (d' + 1)) ≤ Submodule.span R (orderedWordImage R ω δ B (d' + 1 + 1)) :=
      Submodule.span_mono (orderedWordImage_mono (by omega))

    have hlX : ∀ l : Fin ρ, connectionApply (δ l) (B l) X ∈ Submodule.span R (orderedWordImage R ω δ B (d' + 1)) := by
      intro l
      rw [← connectionNat_val l]
      exact IHd d' (by omega) l.val l.2 em v hemd hv
    rw [hX, hJ, hI]
    have hc := H.connectionApply_commutator J I X
    have hrw : connectionApply (δ J) (B J) (connectionApply (δ I) (B I) X) = connectionApply (δ I) (B I) (connectionApply (δ J) (B J) X) +
        (∑ l, c J I l • connectionApply (δ l) (B l) X + ω ^ N • (entrywiseDerivVec (V J I) X + X ᵥ* Em J I)) := by
      rw [← hc]; abel
    rw [hrw]
    refine Submodule.add_mem _ ?_ (Submodule.add_mem _ ?_ ?_)
    ·
      refine connectionApply_mem_of_span_le (δ I) (B I) (H.δR I) (orderedWordImage R ω δ B (d' + 1)) _ ?_ hsub _ (hlX J)
      rintro w ⟨e'', v'', he'', hv'', rfl⟩
      rw [← hI]
      exact IHj i0 hi0j (by omega) e'' v'' he'' hv''
    · refine Submodule.sum_mem _ fun l _ => ?_
      have : (c J I l • connectionApply (δ l) (B l) X : Fin q → L) = (⟨c J I l, H.structureConst_mem J I l⟩ : R) • connectionApply (δ l) (B l) X := rfl
      rw [this]; exact Submodule.smul_mem _ _ (hsub (hlX l))
    · exact mem_span_orderedWordImage_of_scaledIntegral_zero (H.scaledIntegral_zero_pow_smul_defect J I hXb)

end pbw2

section final
variable {q ρ a N : ℕ} {R : Subring L} {ω : L} {δ : Fin ρ → Derivation k L L}
  {B S U : Fin ρ → Matrix (Fin q) (Fin q) L} {c : Fin ρ → Fin ρ → Fin ρ → L}
  {V : Fin ρ → Fin ρ → Derivation k L L} {Em : Fin ρ → Fin ρ → Matrix (Fin q) (Fin q) L}

theorem AlmostFlatConnectionData.exists_fg_connection_stable_submodule [IsNoetherianRing R] (H : AlmostFlatConnectionData a N R ω δ B S U c V Em) :
    ∃ MM : Submodule R (Fin q → L), MM.FG ∧ (∀ v, ScaledIntegral R ω 0 v → v ∈ MM) ∧
      (∀ v ∈ MM, ScaledIntegral R ω (2 * a * ρ) v) ∧ ∀ j : Fin ρ, ∀ v ∈ MM, connectionApply (δ j) (B j) v ∈ MM := by
  classical
  let G : Set (Fin q → L) := {w | ∃ (e : ℕ → ℕ) (v : Fin q → L), ScaledIntegral R ω 0 v ∧ w = orderedConnectionWord δ B e ρ 0 v}
  have hGd : ∀ d, orderedWordImage R ω δ B d ⊆ G := by rintro d w ⟨e, v, -, hv, rfl⟩; exact ⟨e, v, hv, rfl⟩

  let m := 2 * a * ρ
  let f : (Fin q → R) →ₗ[R] (Fin q → L) :=
    { toFun := fun r l => (ω ^ m)⁻¹ * (r l : L)
      map_add' := by intro x y; funext l; simp [_root_.mul_add]
      map_smul' := by intro r x; funext l; simp [Subring.smul_def]; ring }
  have hbound : ∀ w ∈ G, ScaledIntegral R ω m w := by
    rintro w ⟨e, v, hv, rfl⟩
    have := H.orderedConnectionWord_scaledIntegral e ρ 0 0 v hv; simpa using this
  have hrange : Submodule.span R G ≤ LinearMap.range f := by
    rw [Submodule.span_le]
    intro w hw
    refine ⟨fun l => ⟨ω ^ m * w l, hbound w hw l⟩, ?_⟩
    funext l
    simp only [f, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← _root_.mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ H.ω0), _root_.one_mul]
  have hnoeth : IsNoetherian R (LinearMap.range f) :=
    isNoetherian_of_surjective f.rangeRestrict f.range_rangeRestrict
  refine ⟨Submodule.span R G, isNoetherian_submodule.mp hnoeth _ hrange, fun v hv => ?_, ?_, ?_⟩
  · exact Submodule.span_mono (hGd 0) (mem_span_orderedWordImage_of_scaledIntegral_zero hv)
  · intro v hv
    obtain ⟨r, rfl⟩ := hrange hv
    intro l
    simp only [f, LinearMap.coe_mk, AddHom.coe_mk]
    rw [← _root_.mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ H.ω0), _root_.one_mul]
    exact (r l).2
  · intro j
    refine connectionApply_mem_of_span_le (δ j) (B j) (H.δR j) G _ ?_ le_rfl
    rintro w ⟨e, v, hv, rfl⟩
    rw [← connectionNat_val j]
    exact Submodule.span_mono (hGd _) (H.connectionNat_orderedConnectionWord_mem_span _ j.val j.2 e v le_rfl hv)

end final

end Foliation.AllRanks.Local.TerminalCase
