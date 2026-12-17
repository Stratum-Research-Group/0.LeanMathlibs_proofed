import Desingularization.MathlibCompat.RingHom
import Desingularization.MathlibCompat.PolynomialCoefficients
import LargeCharacteristic.Stage.Invariant
import LargeCharacteristic.Foundations.WeightedReesRing
import LargeCharacteristic.Foundations.FiniteAlgebraDVR
import LargeCharacteristic.Foundations.FiniteAlgebraRank
import LargeCharacteristic.Descent.GenericRankFamily
import LargeCharacteristic.Descent.GenericRankVertex
import LargeCharacteristic.Descent.LiftProjection
import LargeCharacteristic.Mixed.LogGerm.Basic
import LargeCharacteristic.Mixed.LogGerm.Graded

noncomputable section

namespace LargeCharacteristic

namespace Mixed

open IsLocalRing

universe u v w

structure ConeRankData (B : Type u) [CommRing B] where

  m : ℕ

  μ : Fin m → ℕ

  e : ℕ

  x : Fin m → B

  Y : Fin e → B

  N : ℕ

  n : Fin e → ℕ
  N_pos : 0 < N
  n_pos : ∀ j, 0 < n j

  c : Fin m → ℕ → B
  c_mem : ∀ i l, 1 ≤ l → l ≤ μ i → c i l ∈ weightedMonomialIdeal Y (fun j => (n j : ℝ) / N) l
  relation : ∀ i, x i ^ μ i + ∑ l ∈ Finset.Icc 1 (μ i), c i l * x i ^ (μ i - l) = 0

namespace ConeRankData

variable {B : Type u} [CommRing B] (D : ConeRankData B)

def P : Ideal B := Ideal.span (Set.range D.x ∪ Set.range D.Y)

abbrev A : Type u := B ⧸ D.P

abbrev rees : Subalgebra B (Laurent B 1) := vertexAlgebra D.x D.Y D.N D.n

abbrev gr : Type u := D.rees ⧸ Ideal.span {vertexT D.x D.Y D.N D.n}

abbrev polyRing : Type u := MvPolynomial (Fin D.e) D.A

private theorem coneRankData_tau_pow_mul_monomial (a : B) (N : ℕ) :
    (Laurent.tau (0 : Fin 1) : Laurent B 1) ^ N * Laurent.monomial (fun _ => -(N : ℤ)) a =
      algebraMap B (Laurent B 1) a := by
  rw [Laurent.tau, Laurent.monomial, Laurent.monomial, AddMonoidAlgebra.single_pow,
    AddMonoidAlgebra.single_mul_single, one_pow, one_mul]
  have h0 : (N • Pi.single (0 : Fin 1) (1 : ℤ) + fun _ => -(N : ℤ)) = 0 := by
    ext i
    fin_cases i
    simp
  rw [h0]
  rfl

theorem P_le_comap : D.P ≤ (Ideal.span {vertexT D.x D.Y D.N D.n}).comap (algebraMap B D.rees) := by
  rw [ConeRankData.P, Ideal.span_le]
  rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
  · have h : algebraMap B D.rees (D.x i) =
        vertexT D.x D.Y D.N D.n ^ D.N * vertexX D.x D.Y D.N D.n i := by
      apply Subtype.ext
      rw [Subalgebra.coe_algebraMap, Subalgebra.coe_mul, SubmonoidClass.coe_pow]
      exact (coneRankData_tau_pow_mul_monomial (D.x i) D.N).symm
    rw [SetLike.mem_coe, Ideal.mem_comap]
    rw [h]
    exact Ideal.mul_mem_right _ _
      (Ideal.pow_mem_of_mem _ (Ideal.mem_span_singleton_self _) _ D.N_pos)
  · have h : algebraMap B D.rees (D.Y j) =
        vertexT D.x D.Y D.N D.n ^ D.n j * vertexY D.x D.Y D.N D.n j := by
      apply Subtype.ext
      rw [Subalgebra.coe_algebraMap, Subalgebra.coe_mul, SubmonoidClass.coe_pow]
      exact (coneRankData_tau_pow_mul_monomial (D.Y j) (D.n j)).symm
    rw [SetLike.mem_coe, Ideal.mem_comap]
    rw [h]
    exact Ideal.mul_mem_right _ _
      (Ideal.pow_mem_of_mem _ (Ideal.mem_span_singleton_self _) _ (D.n_pos j))

def grMapA : D.A →+* D.gr :=
  Ideal.Quotient.lift D.P ((Ideal.Quotient.mk _).comp (algebraMap B D.rees)) fun _ ha =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (D.P_le_comap ha)

def grMap : D.polyRing →+* D.gr :=
  MvPolynomial.eval₂Hom D.grMapA fun j => Ideal.Quotient.mk _ (vertexY D.x D.Y D.N D.n j)

@[instance_reducible]
def grAlgebra : Algebra D.polyRing D.gr := D.grMap.toAlgebra

def grX (i : Fin D.m) : D.gr := Ideal.Quotient.mk _ (vertexX D.x D.Y D.N D.n i)

def rank [D.P.IsPrime] : ℕ :=
  letI : Module D.polyRing D.gr := D.grAlgebra.toModule
  genericRank D.polyRing D.gr

end ConeRankData

namespace ConeRankData

open IsLocalRing LaurentPolynomial
open scoped TensorProduct

def coneRank_degEquiv : ℤ ≃+ (Fin 1 → ℤ) where
  toFun k := fun _ => k
  invFun l := l 0
  left_inv _ := rfl
  right_inv l := funext fun i => by fin_cases i; rfl
  map_add' _ _ := rfl

variable {B : Type u} [CommRing B] (D : ConeRankData B)
  {O : Type v} [CommRing O] [Algebra B O]
  {κ : Type w} [Field κ] {f : ℕ} (ψ : MvPowerSeries (Fin D.e ⊕ Fin f) κ →+* O)

def coneRank_laurentMap : LaurentPolynomial (MvPowerSeries (Fin D.e ⊕ Fin f) κ) →+* Laurent O 1 :=
  (AddMonoidAlgebra.mapDomainRingEquiv O coneRank_degEquiv).toRingHom.comp
    (AddMonoidAlgebra.mapRingHom ℤ ψ)

theorem coneRank_laurentMap_coeff (p : LaurentPolynomial (MvPowerSeries (Fin D.e ⊕ Fin f) κ))
    (l : Fin 1 → ℤ) : (coneRank_laurentMap D ψ p).coeff l = ψ (p.coeff (l 0)) := by
  simp [coneRank_laurentMap, Finsupp.equivMapDomain_apply, coneRank_degEquiv]

theorem coneRank_laurentMap_single (k : ℤ) (a : MvPowerSeries (Fin D.e ⊕ Fin f) κ) :
    coneRank_laurentMap D ψ (AddMonoidAlgebra.single k a) =
      Laurent.monomial (fun _ => k) (ψ a) := by
  simp only [coneRank_laurentMap, RingHom.comp_apply, AddMonoidAlgebra.mapRingHom_single,
    RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, AddMonoidAlgebra.mapDomainRingEquiv_single]
  rfl

theorem coneRank_laurentMap_C (a : MvPowerSeries (Fin D.e ⊕ Fin f) κ) :
    coneRank_laurentMap D ψ (C a) = algebraMap O (Laurent O 1) (ψ a) := by
  rw [← single_eq_C, coneRank_laurentMap_single, genericRankVertex_algebraMap]
  rfl

theorem coneRank_laurentMap_T (k : ℤ) :
    coneRank_laurentMap D ψ (T k) = Laurent.monomial (fun _ => k) 1 := by
  rw [T, coneRank_laurentMap_single, map_one]

abbrev coneRank_E (O : Type v) [CommRing O] [Algebra B O] : Subalgebra O (Laurent O 1) :=
  vertexAlgebra (fun i => algebraMap B O (D.x i)) (fun j => algebraMap B O (D.Y j)) D.N D.n

structure ConeRankProjection (D : ConeRankData B) (O : Type v) [CommRing O] [Algebra B O] (κ : Type w)
    [Field κ] (f : ℕ) where

  ψ : MvPowerSeries (Fin D.e ⊕ Fin f) κ →+* O
  injective : Function.Injective ψ
  finite : ψ.Finite
  map_X : ∀ j, ψ (MvPowerSeries.X (Sum.inl j)) = algebraMap B O (D.Y j)
  surjective : Function.Surjective (MvPolynomial.eval₂Hom ψ fun i => algebraMap B O (D.x i))

variable {D}

theorem coneRank_E_tau : (Laurent.tau 0 : Laurent O 1) ∈ coneRank_E D O :=
  Algebra.subset_adjoin (Set.mem_union_left _ (Set.mem_union_left _ rfl))

theorem coneRank_E_X (i : Fin D.m) :
    Laurent.monomial (fun _ => -(D.N : ℤ)) (algebraMap B O (D.x i)) ∈ coneRank_E D O :=
  Algebra.subset_adjoin (Set.mem_union_left _ (Set.mem_union_right _ ⟨i, rfl⟩))

theorem coneRank_E_Y (j : Fin D.e) :
    Laurent.monomial (fun _ => -(D.n j : ℤ)) (algebraMap B O (D.Y j)) ∈ coneRank_E D O :=
  Algebra.subset_adjoin (Set.mem_union_right _ ⟨j, rfl⟩)

namespace ConeRankProjection

variable (Z : ConeRankProjection D O κ f)

theorem laurentMap_mem' {r : LaurentPolynomial (MvPowerSeries (Fin D.e ⊕ Fin f) κ)}
    (hr : r ∈ weightedReesRing κ (Fin f) D.n) :
    coneRank_laurentMap D Z.ψ r ∈ coneRank_E D O := by
  induction hr using Algebra.adjoin_induction with
  | mem g hg =>
    rcases hg with hg | ⟨s, rfl⟩
    · rw [Set.mem_singleton_iff] at hg
      subst hg
      rw [coneRank_laurentMap_T]
      have : (Laurent.monomial (fun _ => ((1 : ℤ))) (1 : O)) = Laurent.tau 0 :=
        (genericRankVertex_tau_eq).symm
      rw [show ((1 : ℤ)) = 1 from rfl, this]
      exact coneRank_E_tau
    · rw [map_mul, coneRank_laurentMap_C, coneRank_laurentMap_T, Z.map_X,
        genericRankVertex_algebraMap, genericRankVertex_monomial_mul, zero_add, mul_one]
      exact coneRank_E_Y s
  | algebraMap w =>
    rw [← C_eq_algebraMap, coneRank_laurentMap_C]
    exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

theorem laurentMap_mem (r : weightedReesRing κ (Fin f) D.n) :
    coneRank_laurentMap D Z.ψ r ∈ coneRank_E D O :=
  Z.laurentMap_mem' r.2

def toE : weightedReesRing κ (Fin f) D.n →+* coneRank_E D O :=
  ((coneRank_laurentMap D Z.ψ).comp (weightedReesRing κ (Fin f) D.n).val.toRingHom).codRestrict
    _ Z.laurentMap_mem

theorem toE_coe (r : weightedReesRing κ (Fin f) D.n) :
    ((Z.toE r : coneRank_E D O) : Laurent O 1) = coneRank_laurentMap D Z.ψ r :=
  rfl

@[instance_reducible]
def algebraE : Algebra (weightedReesRing κ (Fin f) D.n) (coneRank_E D O) := Z.toE.toAlgebra

end ConeRankProjection

def coneRank_mapB : Laurent B 1 →+* Laurent O 1 :=
  AddMonoidAlgebra.mapRingHom _ (algebraMap B O)

theorem coneRank_mapB_monomial (l : Fin 1 → ℤ) (b : B) :
    coneRank_mapB (O := O) (Laurent.monomial l b) = Laurent.monomial l (algebraMap B O b) :=
  AddMonoidAlgebra.mapRingHom_single _ _ _

theorem coneRank_mapB_mem' {r : Laurent B 1} (hr : r ∈ D.rees) :
    coneRank_mapB (O := O) r ∈ coneRank_E D O := by
  induction hr using Algebra.adjoin_induction with
  | mem g hg =>
    rcases hg with (hg | ⟨i, rfl⟩) | ⟨j, rfl⟩
    · rw [Set.mem_singleton_iff] at hg
      subst hg
      unfold Laurent.tau
      rw [coneRank_mapB_monomial, map_one]
      exact coneRank_E_tau
    · rw [coneRank_mapB_monomial]
      exact coneRank_E_X i
    · rw [coneRank_mapB_monomial]
      exact coneRank_E_Y j
  | algebraMap b =>
    rw [genericRankVertex_algebraMap, coneRank_mapB_monomial, ← genericRankVertex_algebraMap]
    exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

theorem coneRank_mapB_mem (r : D.rees) :
    coneRank_mapB (O := O) (r : Laurent B 1) ∈ coneRank_E D O :=
  coneRank_mapB_mem' r.2

variable (D O) in

def coneRank_reesMap : D.rees →+* coneRank_E D O :=
  (coneRank_mapB.comp D.rees.val.toRingHom).codRestrict _ coneRank_mapB_mem

namespace ConeRankProjection

open scoped Pointwise

variable (Z : ConeRankProjection D O κ f)

variable (D O) in

def tauE : coneRank_E D O := ⟨_, coneRank_E_tau⟩

variable (D O) in

def xE (i : Fin D.m) : coneRank_E D O := ⟨_, coneRank_E_X i⟩

variable (D O) in

def yE (j : Fin D.e) : coneRank_E D O := ⟨_, coneRank_E_Y j⟩

variable (D O) in

def xpow (β : Fin D.m → ℕ) : coneRank_E D O := ∏ i, xE D O i ^ β i

theorem toE_T : Z.toE (weightedReesT κ (Fin f) D.n) = tauE D O := by
  apply Subtype.ext
  rw [toE_coe]
  change coneRank_laurentMap D Z.ψ (T 1) = _
  rw [coneRank_laurentMap_T]
  exact (genericRankVertex_tau_eq).symm

theorem toE_Y (j : Fin D.e) : Z.toE (weightedReesY κ (Fin f) D.n j) = yE D O j := by
  apply Subtype.ext
  rw [toE_coe]
  change coneRank_laurentMap D Z.ψ (C (MvPowerSeries.X (Sum.inl j)) * T (-(D.n j : ℤ))) = _
  rw [map_mul, coneRank_laurentMap_C, coneRank_laurentMap_T, Z.map_X,
    genericRankVertex_algebraMap, genericRankVertex_monomial_mul, zero_add, mul_one]
  rfl

theorem toE_algebraMap (w : MvPowerSeries (Fin D.e ⊕ Fin f) κ) :
    Z.toE (algebraMap _ (weightedReesRing κ (Fin f) D.n) w) =
      algebraMap O (coneRank_E D O) (Z.ψ w) := by
  apply Subtype.ext
  rw [toE_coe]
  change coneRank_laurentMap D Z.ψ (algebraMap _ (LaurentPolynomial _) w) = _
  rw [← C_eq_algebraMap, coneRank_laurentMap_C]
  rfl

theorem algebraMap_x (i : Fin D.m) :
    algebraMap O (coneRank_E D O) (algebraMap B O (D.x i)) = tauE D O ^ D.N * xE D O i := by
  apply Subtype.ext
  change algebraMap O (Laurent O 1) _ = Laurent.tau 0 ^ D.N * Laurent.monomial _ _
  rw [genericRankVertex_tau_eq, genericRankVertex_monomial_pow, genericRankVertex_monomial_mul,
    genericRankVertex_algebraMap, one_pow, one_mul]
  congr 1
  funext _
  simp

theorem algebraMap_Y (j : Fin D.e) :
    algebraMap O (coneRank_E D O) (algebraMap B O (D.Y j)) =
      tauE D O ^ D.n j * yE D O j := by
  apply Subtype.ext
  change algebraMap O (Laurent O 1) _ = Laurent.tau 0 ^ D.n j * Laurent.monomial _ _
  rw [genericRankVertex_tau_eq, genericRankVertex_monomial_pow, genericRankVertex_monomial_mul,
    genericRankVertex_algebraMap, one_pow, one_mul]
  congr 1
  funext _
  simp

theorem xpow_zero : xpow D O 0 = 1 := by simp [xpow]

theorem xpow_add (β γ : Fin D.m → ℕ) : xpow D O (β + γ) = xpow D O β * xpow D O γ := by
  simp [xpow, pow_add, Finset.prod_mul_distrib]

theorem xpow_single (i : Fin D.m) : xpow D O (Pi.single i 1) = xE D O i := by
  classical
  rw [xpow, Finset.prod_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, pow_zero])
    (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same, pow_one]

theorem smul_eq (r : weightedReesRing κ (Fin f) D.n) (y : coneRank_E D O) :
    letI := Z.algebraE
    r • y = Z.toE r * y :=
  letI := Z.algebraE
  Algebra.smul_def r y

variable (D O) in

def spanSet : Set (coneRank_E D O) :=
  Set.range fun p : O × (Fin D.m → ℕ) => algebraMap O (coneRank_E D O) p.1 * xpow D O p.2

theorem spanSet_mul_le :
    spanSet D O * spanSet D O ⊆ spanSet D O := by
  rintro _ ⟨_, ⟨⟨a, β⟩, rfl⟩, _, ⟨⟨b, γ⟩, rfl⟩, rfl⟩
  refine ⟨⟨a * b, β + γ⟩, ?_⟩
  simp only [map_mul, xpow_add]
  ring

theorem mem_span_spanSet (y : coneRank_E D O) :
    letI := Z.algebraE
    y ∈ Submodule.span (weightedReesRing κ (Fin f) D.n) (spanSet D O) := by
  let _ := Z.algebraE
  obtain ⟨y, hy⟩ := y
  induction hy using Algebra.adjoin_induction with
  | mem g hg =>
    rcases hg with (hg | ⟨i, rfl⟩) | ⟨j, rfl⟩
    · rw [Set.mem_singleton_iff] at hg
      subst hg
      have : tauE D O = weightedReesT κ (Fin f) D.n • (algebraMap O _ 1 * xpow D O 0) := by
        rw [Z.smul_eq, toE_T, map_one, xpow_zero, mul_one, mul_one]
      change tauE D O ∈ _
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨1, 0⟩, rfl⟩)
    · have : xE D O i = algebraMap O _ 1 * xpow D O (Pi.single i 1) := by
        rw [map_one, one_mul, xpow_single]
      change xE D O i ∈ _
      rw [this]
      exact Submodule.subset_span ⟨⟨1, _⟩, rfl⟩
    · have : yE D O j = weightedReesY κ (Fin f) D.n j • (algebraMap O _ 1 * xpow D O 0) := by
        rw [Z.smul_eq, toE_Y, map_one, xpow_zero, mul_one, mul_one]
      change yE D O j ∈ _
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨1, 0⟩, rfl⟩)
  | algebraMap d =>
    have : algebraMap O (coneRank_E D O) d = algebraMap O _ d * xpow D O 0 := by
      rw [xpow_zero, mul_one]
    change algebraMap O (coneRank_E D O) d ∈ _
    rw [this]
    exact Submodule.subset_span ⟨⟨d, 0⟩, rfl⟩
  | add x y hx hy ihx ihy => exact add_mem ihx ihy
  | mul x y hx hy ihx ihy =>
    have h := Submodule.mul_mem_mul ihx ihy
    rw [Submodule.span_mul_span] at h
    exact Submodule.span_mono spanSet_mul_le h

theorem algebraMap_mul_xpow_mem (d : O) (β : Fin D.m → ℕ) :
    letI := Z.algebraE
    algebraMap O (coneRank_E D O) d * xpow D O β ∈
      Submodule.span (weightedReesRing κ (Fin f) D.n) (Set.range (xpow D O)) := by
  let _ := Z.algebraE
  obtain ⟨p, rfl⟩ := Z.surjective d
  induction p using MvPolynomial.induction_on generalizing β with
  | C w =>
    rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, ← toE_algebraMap, ← Z.smul_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨β, rfl⟩)
  | add p q hp hq =>
    rw [map_add, map_add, add_mul]
    exact add_mem (hp β) (hq β)
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.eval₂Hom_X', map_mul, algebraMap_x]
    have : algebraMap O (coneRank_E D O) ((MvPolynomial.eval₂Hom Z.ψ fun i =>
        algebraMap B O (D.x i)) p) * (tauE D O ^ D.N * xE D O i) * xpow D O β =
        (weightedReesT κ (Fin f) D.n ^ D.N) • (algebraMap O (coneRank_E D O)
          ((MvPolynomial.eval₂Hom Z.ψ fun i => algebraMap B O (D.x i)) p) *
            xpow D O (β + Pi.single i 1)) := by
      rw [Z.smul_eq, map_pow, toE_T, xpow_add, xpow_single]
      ring
    rw [this]
    exact Submodule.smul_mem _ _ (hp _)

theorem mem_span_xpow (y : coneRank_E D O) :
    letI := Z.algebraE
    y ∈ Submodule.span (weightedReesRing κ (Fin f) D.n) (Set.range (xpow D O)) := by
  let _ := Z.algebraE
  refine (Submodule.span_le.mpr ?_) (Z.mem_span_spanSet y)
  rintro _ ⟨⟨d, β⟩, rfl⟩
  exact Z.algebraMap_mul_xpow_mem d β

end ConeRankProjection

theorem coneRank_weightedMonomialIdeal_map {S S' : Type*} [CommRing S] [CommRing S']
    (g : S →+* S') {e : ℕ} (Y : Fin e → S) (w : Fin e → ℝ) (a : ℝ) {c : S}
    (hc : c ∈ weightedMonomialIdeal Y w a) : g c ∈ weightedMonomialIdeal (fun j => g (Y j)) w a := by
  unfold weightedMonomialIdeal at hc ⊢
  induction hc using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, hb, rfl⟩ := hx
    refine Submodule.subset_span ⟨b, hb, ?_⟩
    rw [map_prod]
    simp [map_pow]
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hx

namespace ConeRankProjection

variable (Z : ConeRankProjection D O κ f)

theorem algebraMap_comp :
    letI := Z.algebraE
    (algebraMap (weightedReesRing κ (Fin f) D.n) (coneRank_E D O)).comp
      (algebraMap (MvPowerSeries (Fin D.e ⊕ Fin f) κ) (weightedReesRing κ (Fin f) D.n)) =
      (algebraMap O (coneRank_E D O)).comp Z.ψ := by
  let _ := Z.algebraE
  exact RingHom.ext fun w => Z.toE_algebraMap w

theorem isIntegral_algebraMap (d : O) :
    letI := Z.algebraE
    IsIntegral (weightedReesRing κ (Fin f) D.n) (algebraMap O (coneRank_E D O) d) := by
  let _ := Z.algebraE
  let _ : Algebra (MvPowerSeries (Fin D.e ⊕ Fin f) κ) O := Z.ψ.toAlgebra
  have : Module.Finite (MvPowerSeries (Fin D.e ⊕ Fin f) κ) O := Z.finite
  obtain ⟨p, hp, hpd⟩ := Algebra.IsIntegral.isIntegral (R := MvPowerSeries (Fin D.e ⊕ Fin f) κ) d
  refine ⟨p.map (algebraMap _ (weightedReesRing κ (Fin f) D.n)), hp.map _, ?_⟩
  rw [Polynomial.eval₂_map, Z.algebraMap_comp, ← Polynomial.hom_eval₂]
  change algebraMap O (coneRank_E D O) (Polynomial.eval₂ Z.ψ d p) = 0
  rw [show Polynomial.eval₂ Z.ψ d p = 0 from hpd, map_zero]

theorem base_le (y : Laurent O 1)
    (hy : y ∈ genericRankVertexBase (fun j => algebraMap B O (D.Y j)) D.n) :
    y ∈ coneRank_E D O :=
  genericRankVertexBase_le _ _ _ _ hy

theorem isIntegral_base (y : Laurent O 1)
    (hy : y ∈ genericRankVertexBase (fun j => algebraMap B O (D.Y j)) D.n) :
    letI := Z.algebraE
    ∀ z : coneRank_E D O, (z : Laurent O 1) = y →
      IsIntegral (weightedReesRing κ (Fin f) D.n) z := by
  let _ := Z.algebraE
  induction hy using Algebra.adjoin_induction with
  | mem g hg =>
    intro z hz
    rcases hg with hg | ⟨j, rfl⟩
    · rw [Set.mem_singleton_iff] at hg
      subst hg
      have : z = tauE D O := Subtype.ext hz
      rw [this, ← Z.toE_T]
      exact _root_.isIntegral_algebraMap (x := weightedReesT κ (Fin f) D.n)
    · have : z = yE D O j := Subtype.ext hz
      rw [this, ← Z.toE_Y]
      exact _root_.isIntegral_algebraMap (x := weightedReesY κ (Fin f) D.n j)
  | algebraMap d =>
    intro z hz
    have : z = algebraMap O (coneRank_E D O) d :=
      Subtype.ext (by rw [hz, Subalgebra.coe_algebraMap])
    rw [this]
    exact Z.isIntegral_algebraMap d
  | add x y hx hy ihx ihy =>
    intro z hz
    have : z = ⟨x, base_le x hx⟩ + ⟨y, base_le y hy⟩ :=
      Subtype.ext (by rw [hz, Subalgebra.coe_add])
    rw [this]
    exact (ihx _ rfl).add (ihy _ rfl)
  | mul x y hx hy ihx ihy =>
    intro z hz
    have : z = ⟨x, base_le x hx⟩ * ⟨y, base_le y hy⟩ :=
      Subtype.ext (by rw [hz, Subalgebra.coe_mul])
    rw [this]
    exact (ihx _ rfl).mul (ihy _ rfl)

theorem coeffE_mem (i : Fin D.m) (l : ℕ) (hl : l ∈ Finset.Icc 1 (D.μ i)) :
    Laurent.monomial (fun _ => -((D.N * l : ℕ) : ℤ)) (algebraMap B O (D.c i l)) ∈
      genericRankVertexBase (fun j => algebraMap B O (D.Y j)) D.n := by
  rw [Finset.mem_Icc] at hl
  exact genericRankVertex_monomial_mem_base D.N_pos D.n _ l
    (coneRank_weightedMonomialIdeal_map (algebraMap B O) D.Y _ _ (D.c_mem i l hl.1 hl.2))

theorem isIntegral_xE (i : Fin D.m) :
    letI := Z.algebraE
    IsIntegral (weightedReesRing κ (Fin f) D.n) (xE D O i) := by
  classical
  let _ := Z.algebraE
  let a : ℕ → coneRank_E D O := fun l => if hl : l ∈ Finset.Icc 1 (D.μ i) then
    ⟨_, base_le _ (coeffE_mem i l hl)⟩ else 0
  refine genericRankFamily_isIntegral_of_relation (μ := D.μ i) a (fun l hl => ?_) ?_
  · simp only [a, dif_pos hl]
    exact Z.isIntegral_base _ (coeffE_mem i l hl) _ rfl
  · apply Subtype.ext
    have hrel := congrArg (algebraMap B O) (D.relation i)
    simp only [map_add, map_sum, map_mul, map_pow, map_zero] at hrel
    have h := genericRankVertex_relation (N := D.N) _ (fun l => algebraMap B O (D.c i l)) hrel
    simp only [Subalgebra.coe_add, Subalgebra.coe_pow, Subalgebra.coe_zero]
    rw [← h]
    congr 1
    rw [AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun l hl => ?_
    simp only [a, dif_pos hl, Subalgebra.coe_mul, Subalgebra.coe_pow]
    rfl

theorem moduleFinite :
    letI := Z.algebraE
    Module.Finite (weightedReesRing κ (Fin f) D.n) (coneRank_E D O) := by
  let _ := Z.algebraE
  let _ : Algebra (MvPowerSeries (Fin D.e ⊕ Fin f) κ) O := Z.ψ.toAlgebra
  have : Module.Finite (MvPowerSeries (Fin D.e ⊕ Fin f) κ) O := Z.finite
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := MvPowerSeries (Fin D.e ⊕ Fin f) κ) (M := O)
  let t : Set (coneRank_E D O) :=
    Set.range (xE D O) ∪ (algebraMap O (coneRank_E D O) '' (s : Set O))
  have hfin : t.Finite := (Set.finite_range _).union (s.finite_toSet.image _)
  have hint : ∀ y ∈ t, IsIntegral (weightedReesRing κ (Fin f) D.n) y := by
    rintro _ (⟨i, rfl⟩ | ⟨d, _, rfl⟩)
    · exact Z.isIntegral_xE i
    · exact Z.isIntegral_algebraMap d
  have htop : Algebra.adjoin (weightedReesRing κ (Fin f) D.n) t = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hy := Z.mem_span_spanSet y
    refine (Submodule.span_le.mpr ?_ :
      _ ≤ Subalgebra.toSubmodule (Algebra.adjoin (weightedReesRing κ (Fin f) D.n) t)) hy
    rintro _ ⟨⟨d, β⟩, rfl⟩
    change _ ∈ Algebra.adjoin (weightedReesRing κ (Fin f) D.n) t
    refine mul_mem ?_ (prod_mem fun i _ => pow_mem (Algebra.subset_adjoin (show xE D O i ∈ t from Or.inl (Set.mem_range_self i))) _)
    have hd : d ∈ Submodule.span (MvPowerSeries (Fin D.e ⊕ Fin f) κ) (s : Set O) :=
      hs ▸ Submodule.mem_top
    induction hd using Submodule.span_induction with
    | mem a ha =>
      exact Algebra.subset_adjoin (show algebraMap O (coneRank_E D O) a ∈ t from
        Or.inr (Set.mem_image_of_mem _ ha))
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [RingHom.map_add]; exact add_mem ha hb
    | smul w a _ ha =>
      rw [Algebra.smul_def, map_mul]
      have : algebraMap O (coneRank_E D O) (algebraMap (MvPowerSeries (Fin D.e ⊕ Fin f) κ) O w) =
          algebraMap (weightedReesRing κ (Fin f) D.n) (coneRank_E D O)
            (algebraMap _ (weightedReesRing κ (Fin f) D.n) w) := (Z.toE_algebraMap w).symm
      rw [this]
      exact mul_mem (Subalgebra.algebraMap_mem _ _) ha
  have hfg := fg_adjoin_of_finite hfin hint
  rw [htop, Algebra.top_toSubmodule] at hfg
  exact ⟨hfg⟩

theorem tau_smul_eq_zero (y : coneRank_E D O)
    (hy : (letI := Z.algebraE; weightedReesT κ (Fin f) D.n • y) = 0) : y = 0 := by
  let _ := Z.algebraE
  rw [Z.smul_eq, toE_T] at hy
  have h := congrArg (fun z : coneRank_E D O => Laurent.monomial (fun _ => (-1 : ℤ)) (1 : O) * (z : Laurent O 1)) hy
  simp only [Subalgebra.coe_mul, Subalgebra.coe_zero, mul_zero] at h
  rw [← mul_assoc] at h
  have h1 : Laurent.monomial (fun _ => (-1 : ℤ)) (1 : O) * ((tauE D O : coneRank_E D O) : Laurent O 1) = 1 := by
    change Laurent.monomial _ _ * Laurent.tau 0 = 1
    rw [genericRankVertex_tau_eq, genericRankVertex_monomial_mul, mul_one]
    have : ((fun _ => (-1 : ℤ)) + fun _ => 1 : Fin 1 → ℤ) = 0 := by funext; simp
    rw [this]
    rfl
  rw [h1, one_mul] at h
  exact Subtype.ext h

end ConeRankProjection

theorem coneRank_isDomain_W : IsDomain (MvPowerSeries (Fin D.e ⊕ Fin f) κ) :=
  NoZeroDivisors.to_isDomain _

theorem coneRank_isDomain_R : IsDomain (weightedReesRing κ (Fin f) D.n) := by
  have := coneRank_isDomain_W (D := D) (κ := κ) (f := f)
  have : IsDomain (LaurentPolynomial (MvPowerSeries (Fin D.e ⊕ Fin f) κ)) :=
    NoZeroDivisors.to_isDomain _
  infer_instance

theorem coneRank_algebraMap_ne_zero {w : MvPowerSeries (Fin D.e ⊕ Fin f) κ} (hw : w ≠ 0) :
    algebraMap _ (weightedReesRing κ (Fin f) D.n) w ≠ 0 := by
  intro h
  have h1 := congrArg (fun r : weightedReesRing κ (Fin f) D.n =>
    ((r : LaurentPolynomial (MvPowerSeries (Fin D.e ⊕ Fin f) κ))).coeff 0) h
  simp only [Subalgebra.coe_algebraMap, ZeroMemClass.coe_zero] at h1
  rw [← C_eq_algebraMap, C_apply, if_pos rfl] at h1
  exact hw (by simpa using h1)

theorem coneRank_T_ne_zero : weightedReesT κ (Fin f) D.n ≠ 0 := by
  intro h
  have h1 := congrArg (fun r : weightedReesRing κ (Fin f) D.n =>
    ((r : LaurentPolynomial (MvPowerSeries (Fin D.e ⊕ Fin f) κ))).coeff 1) h
  simp only [ZeroMemClass.coe_zero] at h1
  change (T 1 : LaurentPolynomial (MvPowerSeries (Fin D.e ⊕ Fin f) κ)).coeff 1 = _ at h1
  rw [T_apply, if_pos rfl] at h1
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h1
  exact one_ne_zero h1

namespace ConeRankProjection

variable (Z : ConeRankProjection D O κ f)

theorem coeff_toE_mul (r : weightedReesRing κ (Fin f) D.n) (d : O) (l : Fin 1 → ℤ) :
    ((Z.toE r * algebraMap O (coneRank_E D O) d : coneRank_E D O) :
      Laurent O 1).coeff l =
      Z.ψ ((r : LaurentPolynomial (MvPowerSeries (Fin D.e ⊕ Fin f) κ)).coeff (l 0)) * d := by
  rw [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, toE_coe, genericRankVertex_algebraMap]
  unfold Laurent.monomial
  rw [AddMonoidAlgebra.coeff_mul_single_zero, coneRank_laurentMap_coeff]

theorem algebraMap_prod_x (β : Fin D.m → ℕ) :
    algebraMap O (coneRank_E D O) (∏ i, algebraMap B O (D.x i) ^ β i) =
      tauE D O ^ (D.N * ∑ i, β i) * xpow D O β := by
  rw [map_prod]
  simp only [map_pow, algebraMap_x, mul_pow, Finset.prod_mul_distrib, ← pow_mul,
    Finset.prod_pow_eq_pow_sum, xpow]
  rw [Finset.mul_sum]

theorem rank_eq :
    letI := Z.ψ.toAlgebra
    letI := Z.algebraE
    genericRank (MvPowerSeries (Fin D.e ⊕ Fin f) κ) O =
      genericRank (weightedReesRing κ (Fin f) D.n) (coneRank_E D O) := by
  let _ : Algebra (MvPowerSeries (Fin D.e ⊕ Fin f) κ) O := Z.ψ.toAlgebra
  let _ := Z.algebraE
  have : Module.Finite (MvPowerSeries (Fin D.e ⊕ Fin f) κ) O := Z.finite
  have := coneRank_isDomain_W (D := D) (κ := κ) (f := f)
  have := coneRank_isDomain_R (D := D) (κ := κ) (f := f)
  obtain ⟨d, hd, ht⟩ := genericRankFamily_exists
    (R := MvPowerSeries (Fin D.e ⊕ Fin f) κ) (M := O)
  have hsmulW : ∀ (w : MvPowerSeries (Fin D.e ⊕ Fin f) κ) (c : O), w • c = Z.ψ w * c :=
    fun w c => Algebra.smul_def w c
  have hspan : ∀ v ∈ Submodule.span (MvPowerSeries (Fin D.e ⊕ Fin f) κ) (Set.range d),
      algebraMap O (coneRank_E D O) v ∈ Submodule.span (weightedReesRing κ (Fin f) D.n)
        (Set.range fun i => algebraMap O (coneRank_E D O) (d i)) := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨i, rfl⟩ := ha
      exact Submodule.subset_span ⟨i, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [RingHom.map_add]; exact add_mem ha hb
    | smul w a _ ha =>
      rw [hsmulW, map_mul, ← toE_algebraMap, ← Z.smul_eq]
      exact Submodule.smul_mem _ _ ha
  rw [genericRankFamily_eq_card
    (d := fun i => algebraMap O (coneRank_E D O) (d i)) ?_ ?_, Fintype.card_fin]
  · rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hk : ∀ k : ℤ, ∀ i, (g i : LaurentPolynomial (MvPowerSeries (Fin D.e ⊕ Fin f) κ)).coeff k = 0 := by
      intro k
      have hc := congrArg (fun z : coneRank_E D O => (z : Laurent O 1).coeff (fun _ => k)) hg
      simp only [Z.smul_eq, AddSubmonoidClass.coe_finsetSum, AddMonoidAlgebra.coeff_sum,
        Finsupp.finsetSum_apply, ZeroMemClass.coe_zero] at hc
      simp only [coeff_toE_mul] at hc
      refine Fintype.linearIndependent_iff.mp hd _ ?_
      simp only [hsmulW]
      simpa using hc
    apply Subtype.ext
    ext k : 1
    simpa using hk k i
  · intro ε
    refine genericRankFamily_torsion_mem_of_mem_span ?_ (Z.mem_span_spanSet ε)
    rintro _ ⟨⟨c, β⟩, rfl⟩
    obtain ⟨w, hw, hwc⟩ := ht (c * ∏ i, algebraMap B O (D.x i) ^ β i)
    refine ⟨algebraMap _ (weightedReesRing κ (Fin f) D.n) w *
      weightedReesT κ (Fin f) D.n ^ (D.N * ∑ i, β i),
      mul_ne_zero (coneRank_algebraMap_ne_zero hw) (pow_ne_zero _ coneRank_T_ne_zero), ?_⟩
    have key : (algebraMap _ (weightedReesRing κ (Fin f) D.n) w *
        weightedReesT κ (Fin f) D.n ^ (D.N * ∑ i, β i)) •
        (algebraMap O (coneRank_E D O) c * xpow D O β) =
        algebraMap O (coneRank_E D O) (w • (c * ∏ i, algebraMap B O (D.x i) ^ β i)) := by
      rw [Z.smul_eq, map_mul, map_pow, toE_algebraMap, toE_T, hsmulW, map_mul, map_mul,
        algebraMap_prod_x]
      ring
    rw [key]
    exact hspan _ hwc

end ConeRankProjection

section Tensor

variable (D O) in

def coneRank_j : D.rees ⊗[B] O →ₗ[B] Laurent O 1 :=
  ((AddMonoidAlgebra.coeffLinearEquiv B : Laurent O 1 ≃ₗ[B] ((Fin 1 → ℤ) →₀ O)).symm.toLinearMap ∘ₗ
    (TensorProduct.finsuppScalarLeft B O (Fin 1 → ℤ)).toLinearMap) ∘ₗ
    LinearMap.rTensor O ((AddMonoidAlgebra.coeffLinearEquiv B :
      Laurent B 1 ≃ₗ[B] ((Fin 1 → ℤ) →₀ B)).toLinearMap ∘ₗ D.rees.val.toLinearMap)

theorem coneRank_j_tmul (r : D.rees) (d : O) :
    coneRank_j D O (r ⊗ₜ d) =
      coneRank_mapB (r : Laurent B 1) * algebraMap O (Laurent O 1) d := by
  apply AddMonoidAlgebra.coeff_inj.mp
  ext l
  rw [genericRankVertex_algebraMap]
  unfold Laurent.monomial
  rw [AddMonoidAlgebra.coeff_mul_single_zero, coneRank_mapB,
    AddMonoidAlgebra.coeff_mapRingHom]
  simp [coneRank_j, Algebra.smul_def]

theorem coneRank_j_injective [Module.Flat B O] :
    Function.Injective (coneRank_j D O) := by
  unfold coneRank_j
  rw [LinearMap.coe_comp, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
    LinearEquiv.coe_toLinearMap]
  refine ((LinearEquiv.injective _).comp (LinearEquiv.injective _)).comp
    (Module.Flat.rTensor_preserves_injective_linearMap _ ?_)
  rw [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap]
  exact (LinearEquiv.injective _).comp Subtype.val_injective

theorem coneRank_j_mul (ξ η : D.rees ⊗[B] O) :
    coneRank_j D O (ξ * η) = coneRank_j D O ξ * coneRank_j D O η := by
  induction ξ using TensorProduct.induction_on with
  | zero => rw [zero_mul, map_zero, zero_mul]
  | add a b ha hb => rw [add_mul, map_add, map_add, ha, hb, add_mul]
  | tmul r d =>
    induction η using TensorProduct.induction_on with
    | zero => rw [mul_zero, map_zero, mul_zero]
    | add a b ha hb => rw [mul_add, map_add, map_add, ha, hb, mul_add]
    | tmul r' d' =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, coneRank_j_tmul, coneRank_j_tmul,
        coneRank_j_tmul, Subalgebra.coe_mul, map_mul, map_mul]
      ring

theorem coneRank_j_mem (ξ : D.rees ⊗[B] O) :
    coneRank_j D O ξ ∈ coneRank_E D O := by
  induction ξ using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact zero_mem _
  | add a b ha hb => rw [map_add]; exact add_mem ha hb
  | tmul r d =>
    rw [coneRank_j_tmul]
    exact mul_mem (coneRank_mapB_mem r) (Subalgebra.algebraMap_mem _ d)

theorem coneRank_j_surjective (y : Laurent O 1) (hy : y ∈ coneRank_E D O) :
    ∃ ξ : D.rees ⊗[B] O, coneRank_j D O ξ = y := by
  induction hy using Algebra.adjoin_induction with
  | mem g hg =>
    rcases hg with (hg | ⟨i, rfl⟩) | ⟨j, rfl⟩
    · rw [Set.mem_singleton_iff] at hg
      subst hg
      refine ⟨vertexT D.x D.Y D.N D.n ⊗ₜ 1, ?_⟩
      rw [coneRank_j_tmul, map_one, mul_one]
      change coneRank_mapB (Laurent.tau 0) = _
      unfold Laurent.tau
      rw [coneRank_mapB_monomial, map_one]
    · refine ⟨vertexX D.x D.Y D.N D.n i ⊗ₜ 1, ?_⟩
      rw [coneRank_j_tmul, map_one, mul_one]
      exact coneRank_mapB_monomial _ _
    · refine ⟨vertexY D.x D.Y D.N D.n j ⊗ₜ 1, ?_⟩
      rw [coneRank_j_tmul, map_one, mul_one]
      exact coneRank_mapB_monomial _ _
  | algebraMap d =>
    refine ⟨1 ⊗ₜ d, ?_⟩
    rw [coneRank_j_tmul, OneMemClass.coe_one, map_one, one_mul]
  | add x y _ _ hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ _ _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a * b, coneRank_j_mul a b⟩

variable (D) in

def coneRank_mulT : D.rees →ₗ[B] D.rees := LinearMap.mulLeft B (vertexT D.x D.Y D.N D.n)

theorem coneRank_j_mulT (ξ : D.rees ⊗[B] O) :
    coneRank_j D O ((coneRank_mulT D).rTensor O ξ) =
      Laurent.tau 0 * coneRank_j D O ξ := by
  induction ξ using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, mul_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, mul_add]
  | tmul r d =>
    rw [LinearMap.rTensor_tmul, coneRank_j_tmul, coneRank_j_tmul, coneRank_mulT,
      LinearMap.mulLeft_apply, Subalgebra.coe_mul, map_mul, mul_assoc]
    congr 1
    change coneRank_mapB (Laurent.tau 0) = _
    unfold Laurent.tau
    rw [coneRank_mapB_monomial, map_one]

variable (D) in

def coneRank_mkG : D.rees →ₗ[B] D.gr :=
  (Ideal.Quotient.mkₐ B (Ideal.span {vertexT D.x D.Y D.N D.n})).toLinearMap

theorem coneRank_rTensor_mkG_eq_zero [Module.Flat B O] (ξ : D.rees ⊗[B] O)
    (y : Laurent O 1) (hy : y ∈ coneRank_E D O)
    (h : coneRank_j D O ξ = Laurent.tau 0 * y) :
    (coneRank_mkG D).rTensor O ξ = 0 := by
  obtain ⟨η, rfl⟩ := coneRank_j_surjective y hy
  rw [← coneRank_j_mulT] at h
  rw [coneRank_j_injective h, ← LinearMap.rTensor_comp_apply]
  have h0 : coneRank_mkG D ∘ₗ coneRank_mulT D = 0 := by
    ext r
    simp only [LinearMap.comp_apply, coneRank_mulT, LinearMap.mulLeft_apply,
      coneRank_mkG, AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk, LinearMap.zero_apply]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  rw [h0, LinearMap.rTensor_zero, LinearMap.zero_apply]

end Tensor

end ConeRankData

namespace ConeRankData

open IsLocalRing LaurentPolynomial
open scoped TensorProduct

variable {B : Type u} [CommRing B] {D : ConeRankData B}
  {O : Type v} [CommRing O] [Algebra B O]
  {κ : Type w} [Field κ] {f : ℕ}

theorem coneRank_grMapA_mk (b : B) :
    D.grMapA (Ideal.Quotient.mk D.P b) = algebraMap B D.gr b :=
  rfl

theorem coneRank_mem_map_of_sum_tmul [Module.Flat B O] {Λ : Type*} [Fintype Λ]
    [DecidableEq Λ] (h : Λ → D.gr)
    (hh : ∀ a : Λ → D.A, ∑ l, D.grMapA (a l) * h l = 0 → a = 0)
    (d : Λ → O) (hd : ∑ l, h l ⊗ₜ[B] d l = 0) (μ : Λ) :
    d μ ∈ D.P.map (algebraMap B O) := by
  let L : (Λ → D.A) →ₗ[B] D.gr :=
    { toFun := fun a => ∑ l, D.grMapA (a l) * h l
      map_add' := fun a b => by simp only [Pi.add_apply, RingHom.map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun b a => by
        simp only [Pi.smul_apply, RingHom.id_apply]
        rw [Algebra.smul_def (R := B) (A := D.gr), Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Algebra.smul_def (R := B) (A := D.A), RingHom.map_mul, mul_assoc, Ideal.Quotient.algebraMap_eq,
          coneRank_grMapA_mk] }
  have hL : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    exact fun a ha => hh a ha
  have hLt := Module.Flat.rTensor_preserves_injective_linearMap (M := O) L hL
  have hsingle : ∀ l, L (Pi.single l 1) = h l := by
    intro l
    change ∑ k, D.grMapA ((Pi.single l (1 : D.A) : Λ → D.A) k) * h k = h l
    rw [Finset.sum_eq_single l (fun k _ hk => by rw [Pi.single_eq_of_ne hk, map_zero, zero_mul])
      (fun hl => absurd (Finset.mem_univ l) hl), Pi.single_eq_same, map_one, one_mul]
  have hz : (∑ l, (Pi.single l 1 : Λ → D.A) ⊗ₜ[B] d l) = 0 := by
    apply hLt
    rw [map_sum (LinearMap.rTensor O L), (LinearMap.rTensor O L).map_zero]
    simp only [LinearMap.rTensor_tmul, hsingle]
    exact hd
  have hp := congrArg ((LinearMap.proj μ : (Λ → D.A) →ₗ[B] D.A).rTensor O) hz
  rw [map_sum ((LinearMap.proj μ : (Λ → D.A) →ₗ[B] D.A).rTensor O),
    map_zero ((LinearMap.proj μ : (Λ → D.A) →ₗ[B] D.A).rTensor O)] at hp
  simp only [LinearMap.rTensor_tmul, LinearMap.proj_apply] at hp
  rw [Finset.sum_eq_single μ (fun k _ hk => by rw [Pi.single_eq_of_ne' hk, TensorProduct.zero_tmul])
    (fun hl => absurd (Finset.mem_univ μ) hl), Pi.single_eq_same] at hp
  have hq := congrArg (TensorProduct.quotTensorEquivQuotSMul O D.P) hp
  rw [TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul, map_zero,
    Submodule.Quotient.mk_eq_zero, Ideal.smul_top_eq_map] at hq
  exact hq

theorem coneRank_E_coeff_mem {y : Laurent O 1} (hy : y ∈ coneRank_E D O) :
    ∀ l : Fin 1 → ℤ, l 0 < 0 → y.coeff l ∈ D.P.map (algebraMap B O) := by
  classical
  have hsingle : ∀ (m : Fin 1 → ℤ) (c : O), (m 0 < 0 → c ∈ D.P.map (algebraMap B O)) →
      ∀ l : Fin 1 → ℤ, l 0 < 0 →
        (AddMonoidAlgebra.single m c : Laurent O 1).coeff l ∈ D.P.map (algebraMap B O) := by
    intro m c hc l hl
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · subst h
      exact hc hl
    · exact zero_mem _
  have hx : ∀ i, algebraMap B O (D.x i) ∈ D.P.map (algebraMap B O) := fun i =>
    Ideal.mem_map_of_mem _ (Ideal.subset_span (Or.inl ⟨i, rfl⟩))
  have hY : ∀ j, algebraMap B O (D.Y j) ∈ D.P.map (algebraMap B O) := fun j =>
    Ideal.mem_map_of_mem _ (Ideal.subset_span (Or.inr ⟨j, rfl⟩))
  induction hy using Algebra.adjoin_induction with
  | mem g hg =>
    rcases hg with (hg | ⟨i, rfl⟩) | ⟨j, rfl⟩
    · rw [Set.mem_singleton_iff] at hg
      subst hg
      refine hsingle _ _ (fun h => ?_)
      simp at h
    · exact hsingle _ _ (fun _ => hx i)
    · exact hsingle _ _ (fun _ => hY j)
  | algebraMap d =>
    rw [genericRankVertex_algebraMap]
    refine hsingle _ _ (fun h => ?_)
    simp at h
  | add x y _ _ hx' hy' =>
    intro l hl
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact add_mem (hx' l hl) (hy' l hl)
  | mul x y _ _ hx' hy' =>
    intro l hl
    rw [AddMonoidAlgebra.coeff_mul]
    refine Submodule.finsuppSum_mem _ _ _ _ fun a _ => Submodule.finsuppSum_mem _ _ _ _ fun c _ => ?_
    split_ifs with h
    · have h0 : a 0 + c 0 = l 0 := by rw [← h]; rfl
      rcases lt_or_ge (a 0) 0 with ha | ha
      · exact Ideal.mul_mem_right _ _ (hx' a ha)
      · exact Ideal.mul_mem_left _ _ (hy' c (by omega))
    · exact zero_mem _

section Kappa

variable (D κ f) in

def coneRank_pi0 : MvPowerSeries (Fin D.e ⊕ Fin f) κ →+* MvPowerSeries (Fin f) κ :=
  MvPolynomial.constantCoeff.comp
    ((Classical.choose (weightedRees_quotient_T_equiv (κ := κ) (υ := Fin f) D.n_pos)).toRingHom.comp
      ((Ideal.Quotient.mk _).comp (algebraMap _ (weightedReesRing κ (Fin f) D.n))))

theorem coneRank_pi0_coeff (w : MvPowerSeries (Fin D.e ⊕ Fin f) κ) (n : Fin f →₀ ℕ) :
    MvPowerSeries.coeff n (coneRank_pi0 D κ f w) =
      MvPowerSeries.coeff (Finsupp.mapDomain Sum.inr n) w := by
  have hspec := (Classical.choose_spec
    (weightedRees_quotient_T_equiv (κ := κ) (υ := Fin f) D.n_pos)).2 0 w
    (algebraMap _ (weightedReesRing κ (Fin f) D.n) w) (by
      rw [Subalgebra.coe_algebraMap, ← C_eq_algebraMap]
      simp [T_zero]) 0
  rw [if_pos (by simp)] at hspec
  simp only [coneRank_pi0, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingEquiv.coe_toRingHom]
  rw [show ∀ p : MvPolynomial (Fin D.e) (MvPowerSeries (Fin f) κ),
    MvPolynomial.constantCoeff p = MvPolynomial.coeff 0 p from
      fun p => MvPolynomial.constantCoeff_eq p, hspec]
  show MvPowerSeries.coeff (Finsupp.mapDomain Sum.inl 0 + Finsupp.mapDomain Sum.inr n) w = _
  rw [Finsupp.mapDomain_zero, zero_add]

variable (D κ f) in

def coneRank_ren : MvPowerSeries (Fin f) κ →+* MvPowerSeries (Fin D.e ⊕ Fin f) κ :=
  (MvPowerSeries.rename (R := κ) (⇑(Function.Embedding.inr : Fin f ↪ Fin D.e ⊕ Fin f))).toRingHom

theorem coneRank_ren_coeff (a : MvPowerSeries (Fin f) κ) (n : Fin f →₀ ℕ) :
    MvPowerSeries.coeff (Finsupp.mapDomain Sum.inr n) (coneRank_ren D κ f a) =
      MvPowerSeries.coeff n a := by
  have := MvPowerSeries.coeff_embDomain_rename (R := κ)
    (Function.Embedding.inr : Fin f ↪ Fin D.e ⊕ Fin f) a n
  rw [Finsupp.embDomain_eq_mapDomain] at this
  exact this

theorem coneRank_pi0_ren (a : MvPowerSeries (Fin f) κ) :
    coneRank_pi0 D κ f (coneRank_ren D κ f a) = a := by
  ext n
  rw [coneRank_pi0_coeff, coneRank_ren_coeff]

theorem coneRank_pi0_X (j : Fin D.e) :
    coneRank_pi0 D κ f (MvPowerSeries.X (Sum.inl j)) = 0 := by
  ext n
  rw [coneRank_pi0_coeff, MvPowerSeries.coeff_X, if_neg, map_zero]
  intro h
  have h1 := congrArg (fun c : Fin D.e ⊕ Fin f →₀ ℕ => c (Sum.inl j)) h
  simp only [Finsupp.single_eq_same] at h1
  rw [Finsupp.mapDomain_of_notMem_range _ _ (by simp)] at h1
  exact zero_ne_one h1

namespace ConeRankProjection

variable (Z : ConeRankProjection D O κ f)

theorem exists_prime :
    ∃ Q : Ideal O, Q.IsPrime ∧ D.P.map (algebraMap B O) ≤ Q ∧
      ∀ w, Z.ψ w ∈ Q → coneRank_pi0 D κ f w = 0 := by
  let _ : Algebra (MvPowerSeries (Fin D.e ⊕ Fin f) κ) O := Z.ψ.toAlgebra
  have : Module.Finite (MvPowerSeries (Fin D.e ⊕ Fin f) κ) O := Z.finite
  have : IsDomain (MvPowerSeries (Fin f) κ) := NoZeroDivisors.to_isDomain _
  have : (RingHom.ker (coneRank_pi0 D κ f)).IsPrime := RingHom.ker_isPrime _
  obtain ⟨Q, -, hQ, hQc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral
    (RingHom.ker (coneRank_pi0 D κ f)) (⊥ : Ideal O) (by
      intro w hw
      rw [Ideal.mem_comap, Ideal.mem_bot] at hw
      rw [show w = 0 from Z.injective (hw.trans (map_zero _).symm)]
      exact zero_mem _)
  have hmem : ∀ w, Z.ψ w ∈ Q → coneRank_pi0 D κ f w = 0 := by
    intro w hw
    have : w ∈ Ideal.under (MvPowerSeries (Fin D.e ⊕ Fin f) κ) Q := hw
    rw [hQc] at this
    exact this
  refine ⟨Q, hQ, ?_, hmem⟩
  have hYQ : ∀ j, algebraMap B O (D.Y j) ∈ Q := fun j => by
    rw [← Z.map_X]
    have : MvPowerSeries.X (Sum.inl j) ∈ Ideal.under (MvPowerSeries (Fin D.e ⊕ Fin f) κ) Q := by
      rw [hQc]
      exact coneRank_pi0_X j
    exact this
  have hwm : ∀ l : ℕ, 1 ≤ l → ∀ c ∈ weightedMonomialIdeal (fun j => algebraMap B O (D.Y j))
      (fun j => (D.n j : ℝ) / D.N) l, c ∈ Q := by
    intro l hl c hc
    unfold weightedMonomialIdeal at hc
    refine (Submodule.span_le.mpr ?_ : _ ≤ Q) hc
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨j, hj⟩ : ∃ j, b j ≠ 0 := by
      by_contra hall
      push Not at hall
      simp [hall] at hb
      have : (1 : ℝ) ≤ l := by exact_mod_cast hl
      linarith
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    exact Q.mul_mem_right _ (Q.pow_mem_of_mem (hYQ j) _ (Nat.pos_of_ne_zero hj))
  have hxQ : ∀ i, algebraMap B O (D.x i) ∈ Q := fun i => by
    apply hQ.mem_of_pow_mem (D.μ i)
    have hrel := congrArg (algebraMap B O) (D.relation i)
    simp only [map_add, map_sum, map_mul, map_pow, map_zero] at hrel
    rw [eq_neg_of_add_eq_zero_left hrel]
    refine Q.neg_mem (Q.sum_mem fun l hl => Q.mul_mem_right _ ?_)
    rw [Finset.mem_Icc] at hl
    exact hwm l hl.1 _ (coneRank_weightedMonomialIdeal_map _ _ _ _ (D.c_mem i l hl.1 hl.2))
  rw [Ideal.map_le_iff_le_comap, ConeRankData.P, Ideal.span_le]
  rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
  · exact hxQ i
  · exact hYQ j

theorem eq_zero_of_mem (a : MvPowerSeries (Fin f) κ)
    (ha : Z.ψ (coneRank_ren D κ f a) ∈ D.P.map (algebraMap B O)) : a = 0 := by
  obtain ⟨Q, _, hJQ, hQ⟩ := Z.exists_prime
  have := hQ _ (hJQ ha)
  rwa [coneRank_pi0_ren] at this

include Z in
theorem map_ne_top : D.P.map (algebraMap B O) ≠ ⊤ := by
  intro h
  obtain ⟨Q, hQ, hJQ, _⟩ := Z.exists_prime
  exact hQ.ne_top (top_le_iff.mp (h ▸ hJQ))

theorem sub_mem (w : MvPowerSeries (Fin D.e ⊕ Fin f) κ) :
    Z.ψ w - Z.ψ (coneRank_ren D κ f (coneRank_pi0 D κ f w)) ∈
      D.P.map (algebraMap B O) := by
  classical
  let _ := Z.algebraE
  set h := w - coneRank_ren D κ f (coneRank_pi0 D κ f w) with hdef
  have hh : ∀ c, MvPowerSeries.coeff c h ≠ 0 → ∃ s, c (Sum.inl s) ≠ 0 := by
    intro c hc
    by_contra hall
    push Not at hall
    apply hc
    have hcn : c = Finsupp.mapDomain Sum.inr
        (c.comapDomain Sum.inr Sum.inr_injective.injOn) := by
      ext x
      rcases x with s | t
      · rw [hall s, Finsupp.mapDomain_of_notMem_range _ _ (by simp)]
      · rw [Finsupp.mapDomain_apply_of_injective Sum.inr_injective, Finsupp.comapDomain_apply]
    rw [hdef, map_sub, hcn, coneRank_ren_coeff, coneRank_pi0_coeff, sub_self]
  have hT := weightedRees_algebraMap_mem_span_T D.n_pos hh
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hT
  have hE := congrArg (fun z => ((Z.toE z : coneRank_E D O) : Laurent O 1)) hr
  simp only [map_mul, toE_T, toE_algebraMap, Subalgebra.coe_mul, Subalgebra.coe_algebraMap] at hE
  have hc := congrArg (fun y : Laurent O 1 => y.coeff 0) hE
  rw [genericRankVertex_algebraMap] at hc
  unfold Laurent.monomial at hc
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at hc
  rw [← map_sub, ← hc]
  change (((Z.toE r : coneRank_E D O) : Laurent O 1) * Laurent.tau 0).coeff 0 ∈ _
  rw [genericRankVertex_tau_eq]
  unfold Laurent.monomial
  rw [AddMonoidAlgebra.coeff_mul_single_eq_coeff_mul (fun _ => -1), mul_one]
  · exact coneRank_E_coeff_mem (Z.toE r).2 _ (by norm_num)
  · intro m' _
    constructor
    · intro hm
      funext i
      have := congrFun hm i
      simp only [Pi.add_apply, Pi.zero_apply] at this
      omega
    · rintro rfl
      funext i
      simp

end ConeRankProjection

end Kappa

namespace ConeRankProjection

variable (Z : ConeRankProjection D O κ f)

def kappaMap : MvPowerSeries (Fin f) κ →+* O ⧸ D.P.map (algebraMap B O) :=
  (Ideal.Quotient.mk _).comp (Z.ψ.comp (coneRank_ren D κ f))

theorem kappaMap_bijective : Function.Bijective Z.kappaMap := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a ha
    exact Z.eq_zero_of_mem a (Ideal.Quotient.eq_zero_iff_mem.mp ha)
  · intro y
    obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨p, rfl⟩ := Z.surjective d
    refine ⟨coneRank_pi0 D κ f (MvPolynomial.constantCoeff p), ?_⟩
    have h1 : (Ideal.Quotient.mk (D.P.map (algebraMap B O))).comp
        (MvPolynomial.eval₂Hom Z.ψ fun i => algebraMap B O (D.x i)) =
        ((Ideal.Quotient.mk _).comp Z.ψ).comp MvPolynomial.constantCoeff := by
      apply MvPolynomial.ringHom_ext
      · intro w
        simp
      · intro i
        simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', MvPolynomial.constantCoeff_X,
          map_zero]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr
          (Ideal.mem_map_of_mem _ (Ideal.subset_span (Or.inl ⟨i, rfl⟩)))
    have h2 := congrArg (fun φ => φ p) h1
    simp only [RingHom.comp_apply] at h2
    show (Ideal.Quotient.mk _) (Z.ψ (coneRank_ren D κ f _)) =
      (Ideal.Quotient.mk _) ((MvPolynomial.eval₂Hom Z.ψ _) p)
    rw [h2, Ideal.Quotient.eq, ← neg_sub]
    exact neg_mem (Z.sub_mem _)

def kappaEquiv : MvPowerSeries (Fin f) κ ≃+* O ⧸ D.P.map (algebraMap B O) :=
  RingEquiv.ofBijective _ Z.kappaMap_bijective

def alpha : D.A →+* MvPowerSeries (Fin f) κ :=
  Z.kappaEquiv.symm.toRingHom.comp
    (Ideal.quotientMap (D.P.map (algebraMap B O)) (algebraMap B O) Ideal.le_comap_map)

theorem alpha_spec (b : B) :
    Z.ψ (coneRank_ren D κ f (Z.alpha (Ideal.Quotient.mk D.P b))) - algebraMap B O b ∈
      D.P.map (algebraMap B O) := by
  have h : Z.kappaMap (Z.alpha (Ideal.Quotient.mk D.P b)) =
      Ideal.Quotient.mk _ (algebraMap B O b) := by
    change Z.kappaEquiv (Z.kappaEquiv.symm _) = _
    rw [RingEquiv.apply_symm_apply, Ideal.quotientMap_mk]
  exact Ideal.Quotient.eq.mp h

include Z in

theorem comap_le [Module.Flat B O] [D.P.IsPrime] :
    (D.P.map (algebraMap B O)).comap (algebraMap B O) ≤ D.P := by
  intro b hb
  by_contra hbP
  have hA : (Ideal.Quotient.mk D.P b) ≠ 0 := fun h => hbP (Ideal.Quotient.eq_zero_iff_mem.mp h)
  let mb : D.A →ₗ[B] D.A := LinearMap.mulLeft B (Ideal.Quotient.mk D.P b)
  have hinj : Function.Injective mb := fun x y h => mul_left_cancel₀ hA h
  have hinjT := Module.Flat.rTensor_preserves_injective_linearMap (M := O) mb hinj
  have h1 : mb.rTensor O ((1 : D.A) ⊗ₜ[B] (1 : O)) = 0 := by
    rw [LinearMap.rTensor_tmul, LinearMap.mulLeft_apply, mul_one]
    apply (TensorProduct.quotTensorEquivQuotSMul O D.P).injective
    rw [TensorProduct.quotTensorEquivQuotSMul_mk_tmul, LinearEquiv.map_zero,
      Submodule.Quotient.mk_eq_zero, Ideal.smul_top_eq_map, Algebra.smul_def, mul_one]
    exact hb
  have h2 : (1 : D.A) ⊗ₜ[B] (1 : O) = 0 := hinjT (h1.trans (mb.rTensor O).map_zero.symm)
  have h3 := congrArg (TensorProduct.quotTensorEquivQuotSMul O D.P) h2
  rw [TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul, LinearEquiv.map_zero,
    Submodule.Quotient.mk_eq_zero, Ideal.smul_top_eq_map] at h3
  exact Z.map_ne_top ((Ideal.eq_top_iff_one _).mpr h3)

theorem alpha_injective [Module.Flat B O] [D.P.IsPrime] : Function.Injective Z.alpha :=
  Z.kappaEquiv.symm.injective.comp (Ideal.quotientMap_injective' Z.comap_le)

end ConeRankProjection

end ConeRankData

namespace ConeRankData

open IsLocalRing LaurentPolynomial
open scoped TensorProduct

variable {B : Type u} [CommRing B] {D : ConeRankData B}
  {O : Type v} [CommRing O] [Algebra B O]
  {κ : Type w} [Field κ] {f : ℕ}

theorem coneRank_reesMap_T :
    coneRank_reesMap D O (vertexT D.x D.Y D.N D.n) = ConeRankProjection.tauE D O := by
  apply Subtype.ext
  change coneRank_mapB (Laurent.tau 0) = Laurent.tau 0
  unfold Laurent.tau
  rw [coneRank_mapB_monomial, map_one]

theorem coneRank_reesMap_Y (j : Fin D.e) :
    coneRank_reesMap D O (vertexY D.x D.Y D.N D.n j) = ConeRankProjection.yE D O j :=
  Subtype.ext (coneRank_mapB_monomial _ _)

theorem coneRank_reesMap_X (i : Fin D.m) :
    coneRank_reesMap D O (vertexX D.x D.Y D.N D.n i) = ConeRankProjection.xE D O i :=
  Subtype.ext (coneRank_mapB_monomial _ _)

theorem coneRank_reesMap_algebraMap (b : B) :
    coneRank_reesMap D O (algebraMap B D.rees b) =
      algebraMap O (coneRank_E D O) (algebraMap B O b) := by
  apply Subtype.ext
  change coneRank_mapB (algebraMap B (Laurent B 1) b) = algebraMap O (Laurent O 1) _
  rw [genericRankVertex_algebraMap, coneRank_mapB_monomial, genericRankVertex_algebraMap]

variable (D κ f) in

abbrev coneRank_S : Type w :=
  weightedReesRing κ (Fin f) D.n ⧸ Ideal.span {weightedReesT κ (Fin f) D.n}

namespace ConeRankProjection

variable (Z : ConeRankProjection D O κ f)

abbrev idealT : Ideal (coneRank_E D O) :=
  letI := Z.algebraE
  (Ideal.span {weightedReesT κ (Fin f) D.n}).map
    (algebraMap (weightedReesRing κ (Fin f) D.n) (coneRank_E D O))

theorem idealT_eq : Z.idealT = Ideal.span {tauE D O} := by
  let _ := Z.algebraE
  simp only [idealT, Ideal.map_span, Set.image_singleton]
  congr 2
  exact Z.toE_T

theorem tauE_mem : tauE D O ∈ Z.idealT := by
  rw [idealT_eq]
  exact Ideal.mem_span_singleton_self _

theorem algebraMap_mem_idealT (d : O) (hd : d ∈ D.P.map (algebraMap B O)) :
    algebraMap O (coneRank_E D O) d ∈ Z.idealT := by
  have : D.P.map (algebraMap B O) ≤ Z.idealT.comap (algebraMap O (coneRank_E D O)) := by
    rw [Ideal.map_le_iff_le_comap, ConeRankData.P, Ideal.span_le]
    rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · change algebraMap O _ (algebraMap B O (D.x i)) ∈ Z.idealT
      rw [algebraMap_x]
      exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ Z.tauE_mem _ D.N_pos)
    · change algebraMap O _ (algebraMap B O (D.Y j)) ∈ Z.idealT
      rw [algebraMap_Y]
      exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ Z.tauE_mem _ (D.n_pos j))
  exact this hd

@[instance_reducible]
def algebraM : Algebra (coneRank_S D κ f) (coneRank_E D O ⧸ Z.idealT) :=
  letI := Z.algebraE
  Ideal.Quotient.algebraQuotientMapQuotient

def theta : D.gr →+* coneRank_E D O ⧸ Z.idealT :=
  Ideal.quotientMap _ (coneRank_reesMap D O) (by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap,
      coneRank_reesMap_T]
    exact Z.tauE_mem)

theorem theta_mk (r : D.rees) :
    Z.theta (Ideal.Quotient.mk _ r) = Ideal.Quotient.mk _ (coneRank_reesMap D O r) :=
  Ideal.quotientMap_mk

def omega : D.polyRing →+* coneRank_S D κ f :=
  (weightedReesBeta κ (Fin f) D.n).comp (MvPolynomial.map Z.alpha)

theorem omega_injective [Module.Flat B O] [D.P.IsPrime] : Function.Injective Z.omega :=
  weightedReesBeta_injective.comp (MvPolynomial.map_injective _ Z.alpha_injective)

theorem beta_C (c : MvPowerSeries (Fin f) κ) :
    weightedReesBeta κ (Fin f) D.n (MvPolynomial.C c) =
      Ideal.Quotient.mk _ (algebraMap _ (weightedReesRing κ (Fin f) D.n)
        (coneRank_ren D κ f c)) := by
  rw [weightedReesBeta, MvPolynomial.eval₂Hom_C]
  rfl

theorem beta_X (j : Fin D.e) :
    weightedReesBeta κ (Fin f) D.n (MvPolynomial.X j) =
      Ideal.Quotient.mk _ (weightedReesY κ (Fin f) D.n j) := by
  rw [weightedReesBeta, MvPolynomial.eval₂Hom_X']

theorem algebraMap_mk (r : weightedReesRing κ (Fin f) D.n) :
    letI := Z.algebraE
    algebraMap (coneRank_S D κ f) (coneRank_E D O ⧸ Z.idealT)
      (Ideal.Quotient.mk _ r) = Ideal.Quotient.mk _ (Z.toE r) :=
  rfl

theorem algebraMap_omega (a : D.polyRing) :
    letI := Z.algebraE
    algebraMap (coneRank_S D κ f) (coneRank_E D O ⧸ Z.idealT) (Z.omega a) =
      Z.theta (D.grMap a) := by
  let _ := Z.algebraE
  have h : (algebraMap (coneRank_S D κ f) (coneRank_E D O ⧸ Z.idealT)).comp Z.omega =
      Z.theta.comp D.grMap := by
    apply MvPolynomial.ringHom_ext
    · intro a
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
      simp only [RingHom.comp_apply, omega, MvPolynomial.map_C, beta_C, algebraMap_mk,
        toE_algebraMap, ConeRankData.grMap, MvPolynomial.eval₂Hom_C, coneRank_grMapA_mk]
      rw [← Ideal.Quotient.mk_algebraMap, theta_mk, coneRank_reesMap_algebraMap,
        Ideal.Quotient.eq, ← map_sub]
      exact Z.algebraMap_mem_idealT _ (Z.alpha_spec b)
    · intro j
      simp only [RingHom.comp_apply, omega, MvPolynomial.map_X, beta_X, algebraMap_mk, toE_Y,
        ConeRankData.grMap, MvPolynomial.eval₂Hom_X', theta_mk, coneRank_reesMap_Y]
  exact congrArg (fun φ => φ a) h

end ConeRankProjection

variable (D O) in

def coneRank_jE : D.rees ⊗[B] O →+ coneRank_E D O where
  toFun ξ := ⟨coneRank_j D O ξ, coneRank_j_mem ξ⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ a b)

theorem coneRank_jE_tmul (r : D.rees) (d : O) :
    coneRank_jE D O (r ⊗ₜ d) =
      coneRank_reesMap D O r * algebraMap O (coneRank_E D O) d :=
  Subtype.ext (coneRank_j_tmul r d)

theorem coneRank_grMap_monomial (c : Fin D.e →₀ ℕ) (a : D.A) :
    D.grMap (MvPolynomial.monomial c a) =
      D.grMapA a * Ideal.Quotient.mk _ (∏ j, vertexY D.x D.Y D.N D.n j ^ c j) := by
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod,
    map_prod]
  simp [ConeRankData.grMap, MvPolynomial.eval₂Hom_C]

namespace ConeRankProjection

variable (Z : ConeRankProjection D O κ f)

theorem beta_monomial (c : Fin D.e →₀ ℕ) (a : MvPowerSeries (Fin f) κ) :
    weightedReesBeta κ (Fin f) D.n (MvPolynomial.monomial c a) =
      Ideal.Quotient.mk _ (algebraMap _ (weightedReesRing κ (Fin f) D.n)
        (coneRank_ren D κ f a) * ∏ j, weightedReesY κ (Fin f) D.n j ^ c j) := by
  rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod,
    beta_C, map_mul, map_prod]
  simp [beta_X]

theorem toE_mul_prod (w : MvPowerSeries (Fin D.e ⊕ Fin f) κ) (c : Fin D.e →₀ ℕ) :
    Z.toE (algebraMap _ (weightedReesRing κ (Fin f) D.n) w * ∏ j, weightedReesY κ (Fin f) D.n j ^ c j) =
      algebraMap O (coneRank_E D O) (Z.ψ w) * ∏ j, yE D O j ^ c j := by
  rw [map_mul, toE_algebraMap, map_prod]
  simp [toE_Y]

end ConeRankProjection

namespace ConeRankProjection

variable (Z : ConeRankProjection D O κ f)

set_option maxHeartbeats 1000000 in
theorem theta_linearIndependent [Module.Flat B O] [D.P.IsPrime] {k : ℕ} (g : Fin k → D.gr)
    (hg : letI : Module D.polyRing D.gr := D.grAlgebra.toModule
      LinearIndependent D.polyRing g) :
    letI := Z.algebraM
    letI : Module (coneRank_S D κ f) (coneRank_E D O ⧸ Z.idealT) := Algebra.toModule
    LinearIndependent (coneRank_S D κ f) (fun i => Z.theta (g i)) := by
  classical
  let _ := Z.algebraE
  let _ := Z.algebraM
  let _ : Module (coneRank_S D κ f) (coneRank_E D O ⧸ Z.idealT) := Algebra.toModule
  let _ : Module D.polyRing D.gr := D.grAlgebra.toModule
  rw [Fintype.linearIndependent_iff]
  intro s hs i0
  choose P hP using fun i => weightedReesBeta_surjective (κ := κ) (υ := Fin f) D.n_pos (s i)
  choose ρ hρ using fun i => Ideal.Quotient.mk_surjective (g i)
  set C : Finset (Fin D.e →₀ ℕ) := Finset.univ.biUnion fun i => (P i).support with hCdef
  have hPsum : ∀ i, P i = ∑ c ∈ C, MvPolynomial.monomial c ((P i).coeff c) := by
    intro i
    conv_lhs => rw [MvPolynomial.as_sum (P i)]
    refine Finset.sum_subset (fun c hc => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hc⟩) ?_
    intro c _ hc
    rw [MvPolynomial.notMem_support_iff.mp hc, map_zero]
  let r : Fin k → weightedReesRing κ (Fin f) D.n := fun i => ∑ c ∈ C,
    algebraMap _ (weightedReesRing κ (Fin f) D.n) (coneRank_ren D κ f ((P i).coeff c)) *
      ∏ j, weightedReesY κ (Fin f) D.n j ^ c j
  have hs' : ∀ i, s i = Ideal.Quotient.mk _ (r i) := by
    intro i
    rw [← hP i, hPsum i, RingHom.map_finsetSum, RingHom.map_finsetSum]
    simp only [beta_monomial]
  let ξ : D.rees ⊗[B] O := ∑ i, ∑ c ∈ C, ((∏ j, vertexY D.x D.Y D.N D.n j ^ c j) * ρ i) ⊗ₜ
    Z.ψ (coneRank_ren D κ f ((P i).coeff c))
  have hξ : coneRank_jE D O ξ =
      ∑ i, Z.toE (r i) * coneRank_reesMap D O (ρ i) := by
    simp only [ξ, r, map_sum, coneRank_jE_tmul, Finset.sum_mul, map_mul,
      map_prod, map_pow, coneRank_reesMap_Y, toE_algebraMap, toE_Y]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => ?_
    ring
  have h0 : Ideal.Quotient.mk Z.idealT (coneRank_jE D O ξ) = 0 := by
    rw [hξ, map_sum, ← hs]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hs' i, ← hρ i, theta_mk]
    exact (Ideal.Quotient.mk_smul_mk_quotient_map_quotient _ _).symm
  have hmem := Ideal.Quotient.eq_zero_iff_mem.mp h0
  rw [idealT_eq, Ideal.mem_span_singleton'] at hmem
  obtain ⟨y, hy⟩ := hmem
  have hz := coneRank_rTensor_mkG_eq_zero ξ (y : Laurent O 1) y.2 (by
    have h1 := congrArg (fun e : coneRank_E D O => (e : Laurent O 1)) hy
    simp only [Subalgebra.coe_mul] at h1
    have e1 : ((coneRank_jE D O ξ : coneRank_E D O) : Laurent O 1) =
        coneRank_j D O ξ := rfl
    have e2 : ((tauE D O : coneRank_E D O) : Laurent O 1) = Laurent.tau 0 := rfl
    rw [← e1, ← h1, e2, mul_comm])
  let h : Fin k × C → D.gr := fun ic => D.grMap (MvPolynomial.monomial (ic.2 : Fin D.e →₀ ℕ) 1) * g ic.1
  let d : Fin k × C → O := fun ic => Z.ψ (coneRank_ren D κ f ((P ic.1).coeff ic.2))
  have hmon : ∀ (c : Fin D.e →₀ ℕ) (a : D.A), D.grMap (MvPolynomial.monomial c a) =
      D.grMapA a * D.grMap (MvPolynomial.monomial c 1) := by
    intro c a
    rw [coneRank_grMap_monomial, coneRank_grMap_monomial, map_one, one_mul]
  have hd : ∑ ic, h ic ⊗ₜ[B] d ic = 0 := by
    rw [← hz]
    simp only [ξ, map_sum, LinearMap.rTensor_tmul]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_coe_sort C]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [h, d, coneRank_mkG, AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk,
      RingHom.map_mul, coneRank_grMap_monomial, RingHom.map_one, one_mul, hρ]
  have hh : ∀ a : Fin k × C → D.A, ∑ ic, D.grMapA (a ic) * h ic = 0 → a = 0 := by
    intro a ha
    let Q : Fin k → D.polyRing := fun i => ∑ c : C, MvPolynomial.monomial (c : Fin D.e →₀ ℕ) (a (i, c))
    have hQ : ∑ i, D.grMap (Q i) * g i = 0 := by
      rw [← ha, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Q, RingHom.map_finsetSum, Finset.sum_mul, h]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hmon, mul_assoc]
    have hQ0 := Fintype.linearIndependent_iff.mp hg Q hQ
    funext ic
    obtain ⟨i, c⟩ := ic
    have := congrArg (MvPolynomial.coeff (c : Fin D.e →₀ ℕ)) (hQ0 i)
    simp only [Q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, MvPolynomial.coeff_zero_apply] at this
    rw [Fintype.sum_eq_single c (fun c' hc' => if_neg (fun h' => hc' (Subtype.ext h'))),
      if_pos rfl] at this
    exact this
  have hfam := coneRank_mem_map_of_sum_tmul h hh d hd
  have hcoeff : ∀ (c : Fin D.e →₀ ℕ) (hc : c ∈ C), (P i0).coeff c = 0 := fun c hc =>
    Z.eq_zero_of_mem _ (hfam (i0, ⟨c, hc⟩))
  rw [← hP i0, hPsum i0, Finset.sum_eq_zero fun c hc => by rw [hcoeff c hc, map_zero], map_zero]

end ConeRankProjection

namespace ConeRankProjection

variable (Z : ConeRankProjection D O κ f)

theorem theta_smul (a : D.polyRing) (γ : D.gr) :
    letI := Z.algebraM
    Z.theta (D.grMap a * γ) =
      algebraMap (coneRank_S D κ f) (coneRank_E D O ⧸ Z.idealT) (Z.omega a) *
        Z.theta γ := by
  let _ := Z.algebraE
  let _ := Z.algebraM
  rw [Z.theta.map_mul, ← Z.algebraMap_omega]

theorem mk_mem_span_theta (y : coneRank_E D O) :
    letI := Z.algebraM
    letI : Module (coneRank_S D κ f) (coneRank_E D O ⧸ Z.idealT) := Algebra.toModule
    Ideal.Quotient.mk Z.idealT y ∈
      Submodule.span (coneRank_S D κ f) (Set.range Z.theta) := by
  let _ := Z.algebraE
  let _ := Z.algebraM
  let _ : Module (coneRank_S D κ f) (coneRank_E D O ⧸ Z.idealT) := Algebra.toModule
  have hy := Z.mem_span_xpow y
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨β, rfl⟩ := hx
    refine Submodule.subset_span ⟨Ideal.Quotient.mk _ (∏ i, vertexX D.x D.Y D.N D.n i ^ β i), ?_⟩
    rw [theta_mk, map_prod]
    simp only [map_pow, coneRank_reesMap_X]
    rfl
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [RingHom.map_add]; exact add_mem ha hb
  | smul r x _ hx =>
    rw [Z.smul_eq]
    change Ideal.Quotient.mk _ (algebraMap (weightedReesRing κ (Fin f) D.n) _ r * x) ∈ _
    rw [← Ideal.Quotient.mk_smul_mk_quotient_map_quotient]
    exact Submodule.smul_mem _ _ hx

theorem moduleFinite_quot :
    letI := Z.algebraM
    letI : Module (coneRank_S D κ f) (coneRank_E D O ⧸ Z.idealT) := Algebra.toModule
    Module.Finite (coneRank_S D κ f) (coneRank_E D O ⧸ Z.idealT) := by
  classical
  let _ := Z.algebraE
  let _ := Z.algebraM
  let _ : Module (coneRank_S D κ f) (coneRank_E D O ⧸ Z.idealT) := Algebra.toModule
  have := Z.moduleFinite
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := weightedReesRing κ (Fin f) D.n)
    (M := coneRank_E D O)
  refine ⟨⟨s.image (Ideal.Quotient.mk Z.idealT), ?_⟩⟩
  rw [eq_top_iff]
  rintro m -
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective m
  have hy : y ∈ Submodule.span (weightedReesRing κ (Fin f) D.n) (s : Set _) := hs ▸ Submodule.mem_top
  rw [Finset.coe_image]
  induction hy using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => rw [map_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [RingHom.map_add]; exact add_mem ha hb
  | smul r x _ hx =>
    rw [Z.smul_eq]
    change Ideal.Quotient.mk _ (algebraMap (weightedReesRing κ (Fin f) D.n) _ r * x) ∈ _
    rw [← Ideal.Quotient.mk_smul_mk_quotient_map_quotient]
    exact Submodule.smul_mem _ _ hx

theorem rank_quot [Module.Flat B O] [D.P.IsPrime] :
    letI := Z.algebraM
    letI : Module (coneRank_S D κ f) (coneRank_E D O ⧸ Z.idealT) := Algebra.toModule
    genericRank (coneRank_S D κ f) (coneRank_E D O ⧸ Z.idealT) = D.rank := by
  classical
  let _ := Z.algebraE
  let _ := Z.algebraM
  let _ : Module (coneRank_S D κ f) (coneRank_E D O ⧸ Z.idealT) := Algebra.toModule
  let _ : Module D.polyRing D.gr := D.grAlgebra.toModule
  have := weightedReesT_span_isPrime (κ := κ) (υ := Fin f) D.n_pos
  have hdom : IsDomain (coneRank_S D κ f) := Ideal.Quotient.isDomain _
  have : Nontrivial (coneRank_S D κ f) := hdom.toNontrivial
  have : StrongRankCondition (coneRank_S D κ f) := commRing_strongRankCondition _
  have := Z.moduleFinite_quot
  obtain ⟨g, hg, htg⟩ := genericRankFamily_exists_of_bound (R := D.polyRing)
    (M := D.gr) (Module.finrank (coneRank_S D κ f) (coneRank_E D O ⧸ Z.idealT))
    (fun s hs => by
      have h1 := Z.theta_linearIndependent _ (hs.comp _ (Fintype.equivFin s).symm.injective)
      have h2 := h1.fintype_card_le_finrank
      rw [Fintype.card_fin, Fintype.card_coe] at h2
      exact h2)
  have hspan : ∀ x ∈ Submodule.span D.polyRing (Set.range g),
      Z.theta x ∈ Submodule.span (coneRank_S D κ f) (Set.range fun i => Z.theta (g i)) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact Submodule.subset_span ⟨i, rfl⟩
    | zero => rw [Z.theta.map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [Z.theta.map_add]; exact add_mem ha hb
    | smul a x _ hx =>
      change Z.theta (D.grMap a * x) ∈ _
      rw [Z.theta_smul, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ hx
  have h := genericRankFamily_eq_card (Z.theta_linearIndependent g hg) (fun m => by
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective m
    refine genericRankFamily_torsion_mem_of_mem_span ?_ (Z.mk_mem_span_theta y)
    rintro _ ⟨γ, rfl⟩
    obtain ⟨a, ha, haγ⟩ := htg γ
    refine ⟨Z.omega a, fun h0 => ha (Z.omega_injective (h0.trans (map_zero _).symm)), ?_⟩
    rw [Algebra.smul_def, ← Z.theta_smul]
    exact hspan _ haγ)
  rw [h, Fintype.card_fin]
  rfl

end ConeRankProjection

namespace ConeRankProjection

variable (Z : ConeRankProjection D O κ f)

theorem alpha_unique (α' : D.A →+* MvPowerSeries (Fin f) κ)
    (h : ∀ b : B, Z.ψ (coneRank_ren D κ f (α' (Ideal.Quotient.mk D.P b))) -
      algebraMap B O b ∈ D.P.map (algebraMap B O)) : α' = Z.alpha := by
  refine RingHom.ext fun a => ?_
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
  have h1 : Z.kappaEquiv (α' (Ideal.Quotient.mk D.P b)) =
      Ideal.Quotient.mk _ (algebraMap B O b) := Ideal.Quotient.eq.mpr (h b)
  have h2 : Z.kappaEquiv (Z.alpha (Ideal.Quotient.mk D.P b)) =
      Ideal.Quotient.mk _ (algebraMap B O b) := Ideal.Quotient.eq.mpr (Z.alpha_spec b)
  exact Z.kappaEquiv.injective (h1.trans h2.symm)

theorem omega_eq (ω' : D.polyRing →+* coneRank_S D κ f)
    (hC : ∀ a, ω' (MvPolynomial.C a) = Ideal.Quotient.mk _ (algebraMap _
      (weightedReesRing κ (Fin f) D.n) (coneRank_ren D κ f (Z.alpha a))))
    (hX : ∀ j, ω' (MvPolynomial.X j) = Ideal.Quotient.mk _ (weightedReesY κ (Fin f) D.n j)) :
    ω' = Z.omega := by
  apply MvPolynomial.ringHom_ext
  · intro a
    rw [hC, omega, RingHom.comp_apply, MvPolynomial.map_C, beta_C]
  · intro j
    rw [hX, omega, RingHom.comp_apply, MvPolynomial.map_X, beta_X]

theorem rank_eq_rank [Module.Flat B O] [D.P.IsPrime] :
    letI := Z.ψ.toAlgebra
    genericRank (MvPowerSeries (Fin D.e ⊕ Fin f) κ) O = D.rank := by
  let _ := Z.algebraE
  have := coneRank_isDomain_R (D := D) (κ := κ) (f := f)
  have : IsNoetherianRing (weightedReesRing κ (Fin f) D.n) :=
    weightedReesRing_isNoetherianRing (κ := κ) (υ := Fin f) (e := D.n)
  have := weightedReesT_span_isPrime (κ := κ) (υ := Fin f) D.n_pos
  have := Z.moduleFinite
  rw [Z.rank_eq, ← genericRank_quotient_span_singleton coneRank_T_ne_zero
    (fun e he => Z.tau_smul_eq_zero e he)]
  exact Z.rank_quot

end ConeRankProjection

end ConeRankData

end Mixed

end LargeCharacteristic

end

noncomputable section

set_option linter.style.haveILetI false

namespace LargeCharacteristic

namespace Mixed

section ConeRankChi

variable {S : Type*} [CommRing S] (I : Ideal S) {R₁ : Type*} [CommRing R₁] [IsDomain R₁]
  (φ₁ : R₁ →+* S ⧸ I)

@[reducible] def coneRankModule (M : Type*) [AddCommGroup M] [Module S M]
    (hM : Module.IsTorsionBySet S M I) : Module R₁ M :=
  letI : Module (S ⧸ I) M := hM.module
  Module.compHom M φ₁

def coneRankRk (M : Type*) [AddCommGroup M] [Module S M] (hM : Module.IsTorsionBySet S M I) :
    ℕ :=
  letI := coneRankModule I φ₁ M hM
  Module.finrank R₁ M

theorem coneRankModule_smul (M : Type*) [AddCommGroup M] [Module S M]
    (hM : Module.IsTorsionBySet S M I) {r : R₁} {s : S} (hs : Ideal.Quotient.mk I s = φ₁ r)
    (m : M) : (letI := coneRankModule I φ₁ M hM; r • m) = s • m := by
  show (letI : Module (S ⧸ I) M := hM.module; φ₁ r • m) = s • m
  rw [← hs]
  rfl

def coneRankLin {M M' : Type*} [AddCommGroup M] [Module S M] [AddCommGroup M'] [Module S M']
    (hM : Module.IsTorsionBySet S M I) (hM' : Module.IsTorsionBySet S M' I) (f : M →ₗ[S] M') :
    letI := coneRankModule I φ₁ M hM
    letI := coneRankModule I φ₁ M' hM'
    M →ₗ[R₁] M' :=
  letI := coneRankModule I φ₁ M hM
  letI := coneRankModule I φ₁ M' hM'
  { toFun := f
    map_add' := f.map_add
    map_smul' := fun r m => by
      obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (φ₁ r)
      rw [RingHom.id_apply, coneRankModule_smul I φ₁ M hM hs, coneRankModule_smul I φ₁ M' hM' hs,
        f.map_smul] }

theorem coneRankLin_apply {M M' : Type*} [AddCommGroup M] [Module S M] [AddCommGroup M']
    [Module S M'] (hM : Module.IsTorsionBySet S M I) (hM' : Module.IsTorsionBySet S M' I)
    (f : M →ₗ[S] M') (m : M) : coneRankLin I φ₁ hM hM' f m = f m :=
  rfl

theorem coneRankModule_finite (hφ : φ₁.Finite) (M : Type*) [AddCommGroup M] [Module S M]
    [Module.Finite S M] (hM : Module.IsTorsionBySet S M I) :
    letI := coneRankModule I φ₁ M hM
    Module.Finite R₁ M := by
  letI : Module (S ⧸ I) M := hM.module
  letI : Algebra R₁ (S ⧸ I) := φ₁.toAlgebra
  letI : Module R₁ M := Module.compHom M φ₁
  have : Module.Finite R₁ (S ⧸ I) := hφ
  have : IsScalarTower S (S ⧸ I) M :=
    ⟨fun a b m => by
      induction b using Quotient.inductionOn' with
      | h c => exact smul_assoc a c m⟩
  have : Module.Finite (S ⧸ I) M := Module.Finite.of_restrictScalars_finite S (S ⧸ I) M
  have : IsScalarTower R₁ (S ⧸ I) M :=
    ⟨fun r q m => by
      show (φ₁ r * q) • m = φ₁ r • (q • m)
      rw [mul_smul]⟩
  exact Module.Finite.trans (S ⧸ I) M

theorem coneRankRk_exact (hφ : φ₁.Finite) {M' M M'' : Type*} [AddCommGroup M'] [Module S M']
    [AddCommGroup M] [Module S M] [Module.Finite S M] [AddCommGroup M''] [Module S M'']
    (hM' : Module.IsTorsionBySet S M' I) (hM : Module.IsTorsionBySet S M I)
    (hM'' : Module.IsTorsionBySet S M'' I) (f : M' →ₗ[S] M) (g : M →ₗ[S] M'')
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : LinearMap.range f = LinearMap.ker g) :
    coneRankRk I φ₁ M hM = coneRankRk I φ₁ M' hM' + coneRankRk I φ₁ M'' hM'' := by
  letI := coneRankModule I φ₁ M' hM'
  letI := coneRankModule I φ₁ M hM
  letI := coneRankModule I φ₁ M'' hM''
  have := coneRankModule_finite I φ₁ hφ M hM
  have h := genericRank_eq_add_of_exact (R := R₁) (coneRankLin I φ₁ hM' hM f)
    (coneRankLin I φ₁ hM hM'' g) hf hg (by
      ext m
      have := SetLike.ext_iff.1 hfg m
      simpa [LinearMap.mem_range, LinearMap.mem_ker, coneRankLin_apply] using this)
  simpa only [coneRankRk, finiteAlgebraRank_genericRank_eq_finrank] using h

theorem coneRankRk_congr {M M' : Type*} [AddCommGroup M] [Module S M] [AddCommGroup M']
    [Module S M'] (hM : Module.IsTorsionBySet S M I) (hM' : Module.IsTorsionBySet S M' I)
    (g : M ≃ₗ[S] M') : coneRankRk I φ₁ M hM = coneRankRk I φ₁ M' hM' := by
  letI := coneRankModule I φ₁ M hM
  letI := coneRankModule I φ₁ M' hM'
  let g' : M ≃ₗ[R₁] M' :=
    { coneRankLin I φ₁ hM hM' g.toLinearMap with
      invFun := g.symm
      left_inv := g.left_inv
      right_inv := g.right_inv }
  exact g'.finrank_eq

theorem coneRankRk_of_subsingleton {M : Type*} [AddCommGroup M] [Module S M] [Subsingleton M]
    (hM : Module.IsTorsionBySet S M I) : coneRankRk I φ₁ M hM = 0 := by
  letI := coneRankModule I φ₁ M hM
  exact Module.finrank_zero_of_subsingleton

end ConeRankChi

section ConeRankChiHelpers

variable {S : Type*} [CommRing S] (T : S) (J : Ideal S)

theorem coneRankChi_mem_smul_top {M : Type*} [AddCommGroup M] [Module S M] (m : M) :
    m ∈ (Ideal.span {T} • ⊤ : Submodule S M) ↔ ∃ y : M, T • y = m := by
  rw [Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists]
  simp

theorem coneRankChi_sub_killed {M : Type*} [AddCommGroup M] [Module S M] {K : Ideal S}
    (p : Submodule S M) (h : Module.IsTorsionBySet S M K) : Module.IsTorsionBySet S p K :=
  fun x a => Subtype.ext (by simpa using @h x.1 a)

theorem coneRankChi_quot_killed (M : Type*) [AddCommGroup M] [Module S M]
    (hJ : Module.IsTorsionBySet S M J) :
    Module.IsTorsionBySet S (M ⧸ (Ideal.span {T} • ⊤ : Submodule S M))
      (Ideal.span {T} ⊔ J : Ideal S) := by
  intro q a
  obtain ⟨a, ha⟩ := a
  induction q using Submodule.Quotient.induction_on with
  | H m =>
    obtain ⟨b, hb, c, hc, rfl⟩ := Submodule.mem_sup.1 ha
    show (b + c) • Submodule.Quotient.mk m = 0
    rw [add_smul, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
      (Submodule.Quotient.mk_eq_zero _).2 (Submodule.smul_mem_smul hb Submodule.mem_top),
      @hJ m ⟨c, hc⟩, Submodule.Quotient.mk_zero, add_zero]

theorem coneRankChi_tors_killed (M : Type*) [AddCommGroup M] [Module S M]
    (hJ : Module.IsTorsionBySet S M J) :
    Module.IsTorsionBySet S (Submodule.torsionBy S M T) (Ideal.span {T} ⊔ J : Ideal S) := by
  intro x a
  obtain ⟨a, ha⟩ := a
  obtain ⟨b, hb, c, hc, rfl⟩ := Submodule.mem_sup.1 ha
  obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.1 hb
  have hx : T • (x : M) = 0 := (Submodule.mem_torsionBy_iff _ _).1 x.2
  apply Subtype.ext
  show ((d * T + c) • (x : M)) = 0
  rw [add_smul, mul_smul, hx, smul_zero, zero_add]
  exact @hJ x.1 ⟨c, hc⟩

end ConeRankChiHelpers

section ConeRankChiLemma

universe u

variable {S : Type*} [CommRing S] [IsNoetherianRing S] {R₁ : Type*} [CommRing R₁] [IsDomain R₁]
  (T : S) (J : Ideal S) (φ₁ : R₁ →+* S ⧸ (Ideal.span {T} ⊔ J))

theorem coneRankChi (hφ : φ₁.Finite) (k : ℕ) :
    ∀ (M : Type u) [AddCommGroup M] [Module S M] [Module.Finite S M]
      (hJ : Module.IsTorsionBySet S M J), (∀ m : M, T ^ k • m = 0) →
      coneRankRk _ φ₁ (M ⧸ (Ideal.span {T} • ⊤ : Submodule S M))
          (coneRankChi_quot_killed T J M hJ) =
        coneRankRk _ φ₁ (Submodule.torsionBy S M T) (coneRankChi_tors_killed T J M hJ) := by
  induction k with
  | zero =>
    intro M _ _ _ hJ hk
    have : Subsingleton M := ⟨fun a b => by
      rw [← one_smul S a, ← one_smul S b, ← pow_zero T, hk, hk]⟩
    rw [coneRankRk_of_subsingleton, coneRankRk_of_subsingleton]
  | succ k ih =>
    intro M _ _ _ hJ hk
    let τ : M →ₗ[S] M := T • LinearMap.id
    have hτ : ∀ m, τ m = T • m := fun m => rfl
    let N : Submodule S M := LinearMap.range τ
    have hNJ : Module.IsTorsionBySet S N J := coneRankChi_sub_killed N hJ
    have hNk : ∀ n : N, T ^ k • n = 0 := by
      rintro ⟨_, m, rfl⟩
      apply Subtype.ext
      show T ^ k • τ m = 0
      rw [hτ, smul_smul, ← pow_succ, hk]
    have hIH := ih N hNJ hNk
    let α : M →ₗ[S] N := τ.rangeRestrict
    have hα : Function.Surjective α := LinearMap.surjective_rangeRestrict τ
    let PM : Submodule S M := Ideal.span {T} • ⊤
    let PN : Submodule S N := Ideal.span {T} • ⊤
    have hle : PM ≤ PN.comap α := by
      rw [← Submodule.map_le_iff_le_comap, Submodule.map_smul'']
      exact Submodule.smul_mono le_rfl le_top
    let αb : (M ⧸ PM) →ₗ[S] (N ⧸ PN) := PM.mapQ PN α hle
    have hαb : Function.Surjective αb := by
      intro q
      induction q using Submodule.Quotient.induction_on with
      | H n =>
        obtain ⟨m, rfl⟩ := hα n
        exact ⟨Submodule.Quotient.mk m, rfl⟩
    let f1 : Submodule.torsionBy S M T →ₗ[S] M ⧸ PM :=
      PM.mkQ.comp (Submodule.torsionBy S M T).subtype
    have hrange : LinearMap.range f1 = LinearMap.ker αb := by
      ext q
      constructor
      · rintro ⟨x, rfl⟩
        rw [LinearMap.mem_ker]
        have hx : T • (x : M) = 0 := (Submodule.mem_torsionBy_iff _ _).1 x.2
        have h0 : α x = 0 := Subtype.ext (by
          show τ x = 0
          rw [hτ, hx])
        show Submodule.Quotient.mk (α x) = 0
        rw [h0, Submodule.Quotient.mk_zero]
      · intro hq
        induction q using Submodule.Quotient.induction_on with
        | H m =>
          rw [LinearMap.mem_ker] at hq
          change Submodule.Quotient.mk (α m) = 0 at hq
          rw [Submodule.Quotient.mk_eq_zero, coneRankChi_mem_smul_top] at hq
          obtain ⟨n, hn⟩ := hq
          obtain ⟨m', hm'⟩ := hα n
          have hTm : T • m = T • (T • m') := by
            have := congrArg Subtype.val hn
            rw [← hm'] at this
            exact this.symm
          have hmem : m - T • m' ∈ Submodule.torsionBy S M T := by
            rw [Submodule.mem_torsionBy_iff, smul_sub, hTm, sub_self]
          refine ⟨⟨_, hmem⟩, ?_⟩
          show Submodule.Quotient.mk (m - T • m') = Submodule.Quotient.mk m
          rw [Submodule.Quotient.eq, sub_sub_cancel_left, neg_mem_iff, coneRankChi_mem_smul_top]
          exact ⟨m', rfl⟩
    have hQM := coneRankChi_quot_killed T J M hJ
    have hQN := coneRankChi_quot_killed T J N hNJ
    have hTM := coneRankChi_tors_killed T J M hJ
    have hTN := coneRankChi_tors_killed T J N hNJ
    have hR := coneRankChi_sub_killed (LinearMap.range f1) hQM
    have hK := coneRankChi_sub_killed (LinearMap.ker f1) hTM
    have E1 := coneRankRk_exact _ φ₁ hφ hR hQM hQN (LinearMap.range f1).subtype αb
      (Submodule.injective_subtype _) hαb (by rw [Submodule.range_subtype, hrange])
    have E2 := coneRankRk_exact _ φ₁ hφ hK hTM hR (LinearMap.ker f1).subtype f1.rangeRestrict
      (Submodule.injective_subtype _) (LinearMap.surjective_rangeRestrict f1)
      (by rw [Submodule.range_subtype, LinearMap.ker_rangeRestrict])
    have hmemN : ∀ x : LinearMap.ker f1, ((x : Submodule.torsionBy S M T) : M) ∈ N := by
      intro x
      have hx : f1 x = 0 := x.2
      change Submodule.Quotient.mk _ = 0 at hx
      rw [Submodule.Quotient.mk_eq_zero, coneRankChi_mem_smul_top] at hx
      obtain ⟨y, hy⟩ := hx
      exact ⟨y, hy⟩
    let iso : LinearMap.ker f1 ≃ₗ[S] Submodule.torsionBy S N T :=
      { toFun := fun x => ⟨⟨x.1.1, hmemN x⟩, by
          rw [Submodule.mem_torsionBy_iff]
          apply Subtype.ext
          exact (Submodule.mem_torsionBy_iff _ _).1 x.1.2⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        invFun := fun z => ⟨⟨z.1.1, by
            rw [Submodule.mem_torsionBy_iff]
            exact congrArg Subtype.val ((Submodule.mem_torsionBy_iff _ _).1 z.2)⟩, by
          show Submodule.Quotient.mk _ = 0
          rw [Submodule.Quotient.mk_eq_zero, coneRankChi_mem_smul_top]
          obtain ⟨y, hy⟩ := z.1.2
          exact ⟨y, hy⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have E3 := coneRankRk_congr _ φ₁ hK hTN iso
    omega

end ConeRankChiLemma

end Mixed

end LargeCharacteristic

end

noncomputable section

set_option linter.style.haveILetI false

open IsLocalRing

namespace LargeCharacteristic

namespace Mixed

section ConeRankBar

universe u

variable {D : Type u} [CommRing D] {s : ℕ} (e : Fin s → D) (nE : Fin s → ℕ) (j₀ : Fin s)

abbrev ConeRankOff : Type := {k : Fin s // k ≠ j₀}

abbrev ConeRankSel : Type := {k : ConeRankOff j₀ // 0 < nE k.1}

abbrev ConeRankZer : Type := {k : ConeRankOff j₀ // ¬ 0 < nE k.1}

abbrev ConeRankIY (a : ℕ) : Type := Fin a ⊕ ConeRankSel nE j₀

abbrev ConeRankIU (f : ℕ) : Type := Fin f ⊕ ConeRankZer nE j₀

def coneRankEY (a : ℕ) : Fin (Fintype.card (ConeRankIY nE j₀ a)) ≃ ConeRankIY nE j₀ a :=
  (Fintype.equivFin _).symm

def coneRankEU (f : ℕ) : Fin (Fintype.card (ConeRankIU nE j₀ f)) ≃ ConeRankIU nE j₀ f :=
  (Fintype.equivFin _).symm

def coneRankYv {a : ℕ} (Y : Fin a → D) : ConeRankIY nE j₀ a → D :=
  Sum.elim Y fun k => e k.1.1

def coneRankNv {a : ℕ} (nY : Fin a → ℕ) : ConeRankIY nE j₀ a → ℕ :=
  Sum.elim nY fun k => nE k.1.1

def coneRankUv {f : ℕ} (u : Fin f → D) : ConeRankIU nE j₀ f → D :=
  Sum.elim u fun k => e k.1.1

def coneRankYb {a : ℕ} (Y : Fin a → D) :
    Fin (Fintype.card (ConeRankIY nE j₀ a)) → D ⧸ Ideal.span {e j₀} :=
  fun i => Ideal.Quotient.mk _ (coneRankYv e nE j₀ Y (coneRankEY nE j₀ a i))

def coneRankNb {a : ℕ} (nY : Fin a → ℕ) : Fin (Fintype.card (ConeRankIY nE j₀ a)) → ℕ :=
  fun i => coneRankNv nE j₀ nY (coneRankEY nE j₀ a i)

def coneRankUb {f : ℕ} (u : Fin f → D) :
    Fin (Fintype.card (ConeRankIU nE j₀ f)) → D ⧸ Ideal.span {e j₀} :=
  fun i => Ideal.Quotient.mk _ (coneRankUv e nE j₀ u (coneRankEU nE j₀ f i))

theorem coneRank_monomial_map {a : ℕ} (Y : Fin a → D) (nY : Fin a → ℕ) {N l : ℕ} (hN : 0 < N)
    {g : D} (hg : g ∈ valuativeMonomialIdeal (Fin.append Y e) (Fin.append nY nE) (l * N)) :
    Ideal.Quotient.mk (Ideal.span {e j₀}) g ∈ weightedMonomialIdeal (coneRankYb e nE j₀ Y)
      (fun i => (coneRankNb nE j₀ nY i : ℝ) / N) l := by
  classical
  unfold valuativeMonomialIdeal at hg
  induction hg using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨β, hβ, rfl⟩ := hg
    set βY : Fin a → ℕ := fun j => β (Fin.castAdd s j) with hβY
    set βE : Fin s → ℕ := fun k => β (Fin.natAdd a k) with hβE
    have hsplit : ∏ i, Fin.append Y e i ^ β i = (∏ j, Y j ^ βY j) * ∏ k, e k ^ βE k := by
      rw [Fin.prod_univ_add]
      simp [βY, βE]
    have hsum : ∑ i, Fin.append nY nE i * β i = ∑ j, nY j * βY j + ∑ k, nE k * βE k := by
      rw [Fin.sum_univ_add]
      simp [βY, βE]
    rw [hsplit]
    by_cases h0 : 0 < βE j₀
    · have hz : Ideal.Quotient.mk (Ideal.span {e j₀}) (∏ k, e k ^ βE k) = 0 := by
        rw [Ideal.Quotient.eq_zero_iff_mem]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
        refine Ideal.mul_mem_right _ _ ?_
        exact Ideal.pow_mem_of_mem _ (Ideal.mem_span_singleton_self _) _ h0
      rw [map_mul, hz, mul_zero]
      exact zero_mem _
    · have h0' : βE j₀ = 0 := by omega
      have hE := Fintype.prod_eq_mul_prod_subtype_ne (fun k => e k ^ βE k) j₀
      rw [h0', pow_zero, one_mul] at hE
      have hE2 := Fintype.prod_subtype_mul_prod_subtype (fun k : ConeRankOff j₀ => 0 < nE k.1)
        (fun k : ConeRankOff j₀ => e k.1 ^ βE k.1)
      set b : Fin (Fintype.card (ConeRankIY nE j₀ a)) → ℕ := fun i =>
        Sum.elim βY (fun k : ConeRankSel nE j₀ => βE k.1.1) (coneRankEY nE j₀ a i) with hb
      have hprod : Ideal.Quotient.mk (Ideal.span {e j₀}) ((∏ j, Y j ^ βY j) *
          ∏ k : ConeRankSel nE j₀, e k.1.1 ^ βE k.1.1) = ∏ i, coneRankYb e nE j₀ Y i ^ b i := by
        rw [map_mul, map_prod, map_prod]
        have := (coneRankEY nE j₀ a).prod_comp (fun v : ConeRankIY nE j₀ a =>
          Ideal.Quotient.mk (Ideal.span {e j₀}) (coneRankYv e nE j₀ Y v) ^
            Sum.elim βY (fun k : ConeRankSel nE j₀ => βE k.1.1) v)
        simp only [coneRankYb, hb]
        rw [this, Fintype.prod_sum_type]
        simp [coneRankYv]
      have hweight : (l : ℝ) ≤ ∑ i, ((Finsupp.equivFunOnFinite.symm b) i : ℝ) *
          ((coneRankNb nE j₀ nY i : ℝ) / N) := by
        have hNr : (0 : ℝ) < N := by exact_mod_cast hN
        have key : ∑ i, b i * coneRankNb nE j₀ nY i =
            ∑ j, nY j * βY j + ∑ k : ConeRankSel nE j₀, nE k.1.1 * βE k.1.1 := by
          have := (coneRankEY nE j₀ a).sum_comp (fun v : ConeRankIY nE j₀ a =>
            Sum.elim βY (fun k : ConeRankSel nE j₀ => βE k.1.1) v * coneRankNv nE j₀ nY v)
          simp only [coneRankNb, hb]
          rw [this, Fintype.sum_sum_type]
          simp [coneRankNv, mul_comm]
        have hE3 : ∑ k, nE k * βE k = ∑ k : ConeRankSel nE j₀, nE k.1.1 * βE k.1.1 := by
          rw [Fintype.sum_eq_add_sum_subtype_ne _ j₀, h0', mul_zero, zero_add,
            ← Fintype.sum_subtype_add_sum_subtype (fun k : ConeRankOff j₀ => 0 < nE k.1)]
          have hz : ∑ k : ConeRankZer nE j₀, nE k.1.1 * βE k.1.1 = 0 :=
            Finset.sum_eq_zero fun k _ => by
              have : nE k.1.1 = 0 := by have := k.2; omega
              rw [this, zero_mul]
          rw [hz, add_zero]
        have hle : l * N ≤ ∑ i, b i * coneRankNb nE j₀ nY i := by
          rw [key, ← hE3, ← hsum]
          exact hβ
        have hle' : ((l * N : ℕ) : ℝ) ≤ ((∑ i, b i * coneRankNb nE j₀ nY i : ℕ) : ℝ) := by
          exact_mod_cast hle
        push_cast at hle'
        have hre : ∑ i, ((Finsupp.equivFunOnFinite.symm b) i : ℝ) *
            ((coneRankNb nE j₀ nY i : ℝ) / N) =
            (∑ i, (b i : ℝ) * (coneRankNb nE j₀ nY i : ℝ)) / N := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [mul_div_assoc]
        rw [hre, le_div_iff₀ hNr]
        exact hle'
      have hmem : ∏ i, coneRankYb e nE j₀ Y i ^ b i ∈ weightedMonomialIdeal (coneRankYb e nE j₀ Y)
          (fun i => (coneRankNb nE j₀ nY i : ℝ) / N) l :=
        Ideal.subset_span ⟨Finsupp.equivFunOnFinite.symm b, hweight, by simp⟩
      rw [hE, ← hE2, ← mul_assoc, map_mul, hprod]
      exact Ideal.mul_mem_right _ _ hmem
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hx

end ConeRankBar

section ConeRankBarData

universe u

variable {D : Type u} [CommRing D] {s : ℕ} (e : Fin s → D) (nE : Fin s → ℕ) (j₀ : Fin s)

theorem coneRank_append_weights {a : ℕ} (nY : Fin a → ℕ) :
    (Fin.append (fun j => (nY j : ℝ)) fun j => (nE j : ℝ)) =
      fun i => ((Fin.append nY nE i : ℕ) : ℝ) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

theorem coneRank_exists_relation [IsReduced D] [IsNoetherianRing D] {m a : ℕ} (x : Fin m → D)
    (Y : Fin a → D) (N : ℕ) (nY : Fin a → ℕ)
    (hmem : ∀ i, x i ∈ valuativeLevel (Fin.append Y e)
      (Fin.append (fun j => (nY j : ℝ)) fun j => (nE j : ℝ)) N) (i : Fin m) :
    ∃ (M : ℕ) (c : ℕ → D), 1 ≤ M ∧
      (∀ l, c l ∈ valuativeMonomialIdeal (Fin.append Y e) (Fin.append nY nE) (l * N)) ∧
        x i ^ M + ∑ l ∈ Finset.Icc 1 M, c l * x i ^ (M - l) = 0 := by
  have h := hmem i
  rw [coneRank_append_weights] at h
  exact (valuativeLevel_iff_equation _ _ N _).1 h

def coneRankBarData [IsReduced D] [IsNoetherianRing D] {m a : ℕ} (x : Fin m → D)
    (Y : Fin a → D) (N : ℕ) (nY : Fin a → ℕ) (hN : 0 < N) (hnY : ∀ j, 0 < nY j)
    (hmem : ∀ i, x i ∈ valuativeLevel (Fin.append Y e)
      (Fin.append (fun j => (nY j : ℝ)) fun j => (nE j : ℝ)) N) :
    ConeRankData (D ⧸ Ideal.span {e j₀}) where
  m := m
  μ := fun i => (coneRank_exists_relation e nE x Y N nY hmem i).choose
  e := Fintype.card (ConeRankIY nE j₀ a)
  x := fun i => Ideal.Quotient.mk _ (x i)
  Y := coneRankYb e nE j₀ Y
  N := N
  n := coneRankNb nE j₀ nY
  N_pos := hN
  n_pos := fun i => by
    simp only [coneRankNb, coneRankNv]
    rcases coneRankEY nE j₀ a i with j | k
    · exact hnY j
    · exact k.2
  c := fun i l => Ideal.Quotient.mk _
    ((coneRank_exists_relation e nE x Y N nY hmem i).choose_spec.choose l)
  c_mem := fun i l _ _ => coneRank_monomial_map e nE j₀ Y nY hN
    ((coneRank_exists_relation e nE x Y N nY hmem i).choose_spec.choose_spec.2.1 l)
  relation := fun i => by
    have h := (coneRank_exists_relation e nE x Y N nY hmem i).choose_spec.choose_spec.2.2
    have h' := congrArg (Ideal.Quotient.mk (Ideal.span {e j₀})) h
    simpa only [map_add, map_sum, map_mul, map_pow, map_zero] using h'

theorem coneRankYb_symm {a : ℕ} (Y : Fin a → D) (v : ConeRankIY nE j₀ a) :
    coneRankYb e nE j₀ Y ((coneRankEY nE j₀ a).symm v) =
      Ideal.Quotient.mk _ (coneRankYv e nE j₀ Y v) := by
  simp [coneRankYb]

theorem coneRankNb_symm {a : ℕ} (nY : Fin a → ℕ) (v : ConeRankIY nE j₀ a) :
    coneRankNb nE j₀ nY ((coneRankEY nE j₀ a).symm v) = coneRankNv nE j₀ nY v := by
  simp [coneRankNb]

theorem coneRankUb_symm {f : ℕ} (u : Fin f → D) (v : ConeRankIU nE j₀ f) :
    coneRankUb e nE j₀ u ((coneRankEU nE j₀ f).symm v) =
      Ideal.Quotient.mk _ (coneRankUv e nE j₀ u v) := by
  simp [coneRankUb]

def coneRankCentre {m a : ℕ} (x : Fin m → D) (Y : Fin a → D) : Ideal D :=
  Ideal.span (Set.range x ∪ Set.range Y ∪ {z | ∃ j, (0 < nE j ∨ j = j₀) ∧ z = e j})

theorem coneRankBarData_P [IsReduced D] [IsNoetherianRing D] {m a : ℕ} (x : Fin m → D)
    (Y : Fin a → D) (N : ℕ) (nY : Fin a → ℕ) (hN : 0 < N) (hnY : ∀ j, 0 < nY j)
    (hmem : ∀ i, x i ∈ valuativeLevel (Fin.append Y e)
      (Fin.append (fun j => (nY j : ℝ)) fun j => (nE j : ℝ)) N) :
    (coneRankBarData e nE j₀ x Y N nY hN hnY hmem).P =
      (coneRankCentre e nE j₀ x Y).map (Ideal.Quotient.mk (Ideal.span {e j₀})) := by
  classical
  rw [ConeRankData.P, coneRankCentre, Ideal.map_span]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact Ideal.subset_span ⟨x i, Or.inl (Or.inl ⟨i, rfl⟩), rfl⟩
    · show coneRankYb e nE j₀ Y i ∈ _
      rw [← (coneRankEY nE j₀ a).symm_apply_apply i, coneRankYb_symm]
      rcases coneRankEY nE j₀ a i with j | k
      · exact Ideal.subset_span ⟨Y j, Or.inl (Or.inr ⟨j, rfl⟩), rfl⟩
      · exact Ideal.subset_span ⟨e k.1.1, Or.inr ⟨k.1.1, Or.inl k.2, rfl⟩, rfl⟩
  · rw [Ideal.span_le]
    rintro _ ⟨z, ((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨k, hk, rfl⟩), rfl⟩
    · exact Ideal.subset_span (Or.inl ⟨i, rfl⟩)
    · exact Ideal.subset_span (Or.inr ⟨(coneRankEY nE j₀ a).symm (Sum.inl j),
        coneRankYb_symm e nE j₀ Y (Sum.inl j)⟩)
    · by_cases hkj : k = j₀
      · subst hkj
        rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)]
        exact zero_mem _
      · have hpos : 0 < nE k := hk.resolve_right hkj
        exact Ideal.subset_span (Or.inr ⟨(coneRankEY nE j₀ a).symm
          (Sum.inr ⟨⟨k, hkj⟩, hpos⟩), coneRankYb_symm e nE j₀ Y (Sum.inr ⟨⟨k, hkj⟩, hpos⟩)⟩)

theorem coneRankBarData_isPrime [IsReduced D] [IsNoetherianRing D] {m a : ℕ} (x : Fin m → D)
    (Y : Fin a → D) (N : ℕ) (nY : Fin a → ℕ) (hN : 0 < N) (hnY : ∀ j, 0 < nY j)
    (hmem : ∀ i, x i ∈ valuativeLevel (Fin.append Y e)
      (Fin.append (fun j => (nY j : ℝ)) fun j => (nE j : ℝ)) N)
    (hP : (coneRankCentre e nE j₀ x Y).IsPrime) :
    (coneRankBarData e nE j₀ x Y N nY hN hnY hmem).P.IsPrime := by
  rw [coneRankBarData_P]
  refine Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective ?_
  rw [Ideal.mk_ker, Ideal.span_le, Set.singleton_subset_iff]
  exact Ideal.subset_span (Or.inr ⟨j₀, Or.inr rfl, rfl⟩)

end ConeRankBarData

section ConeRankBarRank

universe u

variable {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ} (e : Fin s → D) (nE : Fin s → ℕ)
  (j₀ : Fin s)

theorem coneRank_range_append {α : Type*} {a f : ℕ} (g : Fin a → α) (h : Fin f → α) :
    Set.range (Fin.append g h) = Set.range g ∪ Set.range h := by
  ext z
  constructor
  · rintro ⟨i, rfl⟩
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]; exact Or.inl ⟨j, rfl⟩
    · rw [Fin.append_right]; exact Or.inr ⟨j, rfl⟩
  · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨Fin.castAdd f j, Fin.append_left _ _ _⟩
    · exact ⟨Fin.natAdd a j, Fin.append_right _ _ _⟩

def coneRankTau (a f : ℕ) : Fin (a + f) ⊕ ConeRankOff j₀ ≃
    Fin (Fintype.card (ConeRankIY nE j₀ a)) ⊕ Fin (Fintype.card (ConeRankIU nE j₀ f)) :=
  (Equiv.sumCongr finSumFinEquiv.symm (Equiv.sumCompl fun k : ConeRankOff j₀ => 0 < nE k.1).symm).trans
    ((Equiv.sumSumSumComm (Fin a) (Fin f) (ConeRankSel nE j₀) (ConeRankZer nE j₀)).trans
      (Equiv.sumCongr (coneRankEY nE j₀ a).symm (coneRankEU nE j₀ f).symm))

theorem coneRankTau_elim {a f : ℕ} (Y : Fin a → D) (u : Fin f → D)
    (v : Fin (a + f) ⊕ ConeRankOff j₀) :
    Sum.elim (coneRankYb e nE j₀ Y) (coneRankUb e nE j₀ u) (coneRankTau nE j₀ a f v) =
      Ideal.Quotient.mk (Ideal.span {e j₀}) (Sum.elim (Fin.append Y u) (fun k => e k.1) v) := by
  classical
  rcases v with i | k
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [coneRankTau, coneRankYb_symm, coneRankYv]
    · simp [coneRankTau, coneRankUb_symm, coneRankUv]
  · by_cases hk : 0 < nE k.1
    · have h1 : (Equiv.sumCompl fun k : ConeRankOff j₀ => 0 < nE k.1).symm k =
          Sum.inl ⟨k, hk⟩ := Equiv.sumCompl_symm_apply_of_pos (p := fun k : ConeRankOff j₀ => 0 < nE k.1) hk
      simp [coneRankTau, h1, coneRankYb_symm, coneRankYv]
    · have h1 : (Equiv.sumCompl fun k : ConeRankOff j₀ => 0 < nE k.1).symm k =
          Sum.inr ⟨k, hk⟩ := Equiv.sumCompl_symm_apply_of_neg (p := fun k : ConeRankOff j₀ => 0 < nE k.1) hk
      simp [coneRankTau, h1, coneRankUb_symm, coneRankUv]

end ConeRankBarRank

section ConeRankBarMu

universe u

variable {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ} (e : Fin s → D) (nE : Fin s → ℕ)
  (j₀ : Fin s)

theorem coneRankBarData_rank {p₀ N₀ : ℕ} (hD : IsLogGerm D e p₀ N₀) [IsReduced D]
    [IsNoetherianRing D] {m a f : ℕ} (x : Fin m → D) (Y : Fin a → D) (u : Fin f → D) (N : ℕ)
    (nY : Fin a → ℕ) (hN : 0 < N) (hnY : ∀ j, 0 < nY j)
    (hmem : ∀ i, x i ∈ valuativeLevel (Fin.append Y e)
      (Fin.append (fun j => (nY j : ℝ)) fun j => (nE j : ℝ)) N)
    (hspan : Ideal.span (Set.range x ∪ Set.range Y ∪ Set.range u ∪ Set.range e) = maximalIdeal D)
    (hdim : ringKrullDim D = ((a + f + s : ℕ) : WithBot ℕ∞))
    (hred : ∃ M : ℕ, (maximalIdeal D).map (logStratumMk D e) ^ (M + 1) =
      Ideal.span (Set.range (fun j => logStratumMk D e (Y j)) ∪
        Set.range (fun k => logStratumMk D e (u k))) *
        (maximalIdeal D).map (logStratumMk D e) ^ M)
    [(coneRankBarData e nE j₀ x Y N nY hN hnY hmem).P.IsPrime] :
    (coneRankBarData e nE j₀ x Y N nY hN hnY hmem).rank = logMu D e := by
  classical
  have hs : 0 < s := j₀.pos
  haveI : IsAdicComplete (maximalIdeal D) D := hD.isAdicComplete
  set J : Ideal D := Ideal.span {e j₀} with hJdef
  set Cd := coneRankBarData e nE j₀ x Y N nY hN hnY hmem with hCd
  have hJm : J ≤ maximalIdeal D :=
    Ideal.span_le.2 (Set.singleton_subset_iff.2 (hD.mem_maximalIdeal j₀))
  have hJ : J ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal D).ne_top hJm
  haveI : IsLocalRing (D ⧸ J) := sepFinite_quotient_isLocalRing _ hJ
  haveI : IsAdicComplete (maximalIdeal (D ⧸ J)) (D ⧸ J) := sepFinite_quotient_isAdicComplete _ hJ

  set p := ringChar (ResidueField D) with hpdef
  have hp : p.Prime := hD.prime_residueChar
  haveI : Fact p.Prime := ⟨hp⟩
  have hpA : ((p : ℕ) : D ⧸ J) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk J)]
    rcases hD.vertical with h | ⟨_, h⟩
    · rw [h, map_zero]
    · exact Ideal.Quotient.eq_zero_iff_mem.2 (h j₀)
  haveI : CharP (D ⧸ J) p := (CharP.charP_iff_prime_eq_zero hp).2 hpA
  haveI : CharP (ResidueField (D ⧸ J)) p := (CharP.charP_iff_prime_eq_zero hp).2 (by
    rw [← map_natCast (residue (D ⧸ J)), hpA, map_zero])
  obtain ⟨ι, hι⟩ := exists_coefficientField (p := p) (D := D ⧸ J)

  set ne := Fintype.card (ConeRankIY nE j₀ a) with hne
  set nf := Fintype.card (ConeRankIU nE j₀ f) with hnf
  have hcard : a + f + (s - 1) = ne + nf := by
    have h1 := Fintype.card_congr (coneRankTau nE j₀ a f)
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fin] at h1
    have h2 : Fintype.card (ConeRankOff j₀) = s - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
    rw [← h2]
    exact h1
  have hdimJ : ringKrullDim (D ⧸ J) = ((ne + nf : ℕ) : WithBot ℕ∞) := by
    have hnzd : e j₀ ∈ nonZeroDivisors D := logBasicMu_mem_nonZeroDivisors hD j₀
    have hht : ((maximalIdeal D).height : WithBot ℕ∞) = ringKrullDim D := by
      rw [IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
    have h0 := Module.ringKrullDim_quotient_add_one_of_mem_nonZeroDivisors hnzd hht
      (hD.mem_maximalIdeal j₀)
    rw [hdim, show a + f + s = (ne + nf) + 1 by omega] at h0
    obtain ⟨c, hc, hc'⟩ := logBasicMu_withBot_add_eq (c := 1) (n := ne + nf + 1) (by
      exact_mod_cast h0)
    rw [hc]
    congr 1
    omega
  set t : Fin (ne + nf) → D ⧸ J :=
    Fin.append (coneRankYb e nE j₀ Y) (coneRankUb e nE j₀ u) with ht
  set xb : Fin m → D ⧸ J := fun i => Ideal.Quotient.mk J (x i) with hxb
  have hmaxJ : (maximalIdeal D).map (Ideal.Quotient.mk J) = maximalIdeal (D ⧸ J) :=
    map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective
  have hspanJ : Ideal.span (Set.range xb ∪ Set.range t) = maximalIdeal (D ⧸ J) := by
    rw [← hmaxJ, ← hspan, Ideal.map_span]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact Ideal.subset_span ⟨x i, Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)), rfl⟩
      · refine Fin.addCases (fun k => ?_) (fun k => ?_) i
        · rw [ht, Fin.append_left]
          obtain ⟨v, rfl⟩ := (coneRankEY nE j₀ a).symm.surjective k
          rw [coneRankYb_symm]
          rcases v with j | k'
          · exact Ideal.subset_span ⟨Y j, Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)), rfl⟩
          · exact Ideal.subset_span ⟨e k'.1.1, Or.inr ⟨k'.1.1, rfl⟩, rfl⟩
        · rw [ht, Fin.append_right]
          obtain ⟨v, rfl⟩ := (coneRankEU nE j₀ f).symm.surjective k
          rw [coneRankUb_symm]
          rcases v with j | k'
          · exact Ideal.subset_span ⟨u j, Or.inl (Or.inr ⟨j, rfl⟩), rfl⟩
          · exact Ideal.subset_span ⟨e k'.1.1, Or.inr ⟨k'.1.1, rfl⟩, rfl⟩
    · rw [Ideal.span_le]
      rintro _ ⟨z, (((⟨i, rfl⟩ | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨k, rfl⟩), rfl⟩
      · exact Ideal.subset_span (Or.inl ⟨i, rfl⟩)
      · refine Ideal.subset_span (Or.inr ⟨Fin.castAdd nf ((coneRankEY nE j₀ a).symm (Sum.inl j)), ?_⟩)
        rw [ht, Fin.append_left, coneRankYb_symm]
        rfl
      · refine Ideal.subset_span (Or.inr ⟨Fin.natAdd ne ((coneRankEU nE j₀ f).symm (Sum.inl j)), ?_⟩)
        rw [ht, Fin.append_right, coneRankUb_symm]
        rfl
      · by_cases hkj : k = j₀
        · subst hkj
          rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)]
          exact zero_mem _
        · by_cases hk : 0 < nE k
          · refine Ideal.subset_span (Or.inr ⟨Fin.castAdd nf
              ((coneRankEY nE j₀ a).symm (Sum.inr ⟨⟨k, hkj⟩, hk⟩)), ?_⟩)
            rw [ht, Fin.append_left, coneRankYb_symm]
            rfl
          · refine Ideal.subset_span (Or.inr ⟨Fin.natAdd ne
              ((coneRankEU nE j₀ f).symm (Sum.inr ⟨⟨k, hkj⟩, hk⟩)), ?_⟩)
            rw [ht, Fin.append_right, coneRankUb_symm]
            rfl
  have hYspan : ∀ l : ℕ, 1 ≤ l → weightedMonomialIdeal (coneRankYb e nE j₀ Y)
      (fun i => (coneRankNb nE j₀ nY i : ℝ) / N) l ≤ Ideal.span (Set.range t) := by
    intro l hl
    rw [weightedMonomialIdeal, Ideal.span_le]
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨i, hi⟩ : ∃ i, b i ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : ∑ j, ((b j : ℕ) : ℝ) * ((coneRankNb nE j₀ nY j : ℝ) / N) = 0 :=
        Finset.sum_eq_zero fun j _ => by rw [hall j]; simp
      rw [h0] at hb
      have : (1 : ℝ) ≤ l := by exact_mod_cast hl
      linarith
    rw [SetLike.mem_coe, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hYi : coneRankYb e nE j₀ Y i ∈ Ideal.span (Set.range t) :=
      Ideal.subset_span ⟨Fin.castAdd nf i, by rw [ht, Fin.append_left]⟩
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hYi _ (Nat.pos_of_ne_zero hi))
  have hnil : ∀ i, ∃ r : ℕ, xb i ^ r ∈ Ideal.span (Set.range t) := by
    intro i
    refine ⟨Cd.μ i, ?_⟩
    have hrel := Cd.relation i
    change xb i ^ Cd.μ i + ∑ l ∈ Finset.Icc 1 (Cd.μ i), Cd.c i l * xb i ^ (Cd.μ i - l) = 0 at hrel
    rw [eq_neg_of_add_eq_zero_left hrel]
    refine neg_mem (Ideal.sum_mem _ fun l hl => Ideal.mul_mem_right _ _ ?_)
    rw [Finset.mem_Icc] at hl
    exact hYspan l hl.1 (Cd.c_mem i l hl.1 hl.2)
  obtain ⟨Φ, hΦC, hΦX, hΦ, hΦs⟩ :=
    Descent.liftProjection_exists_projection ι hι hdimJ t xb hspanJ hnil
  set κ := ResidueField (D ⧸ J) with hκ
  let ρ0 : MvPowerSeries (Fin ne ⊕ Fin nf) κ →+* MvPowerSeries (Fin (ne + nf)) κ :=
    (MvPowerSeries.renameEquiv κ finSumFinEquiv).toRingEquiv.toRingHom
  have hρ0 : Function.Bijective ρ0 := (MvPowerSeries.renameEquiv κ finSumFinEquiv).bijective
  let ψ : MvPowerSeries (Fin ne ⊕ Fin nf) κ →+* D ⧸ J := Φ.comp ρ0
  have hψX : ∀ v, ψ (MvPowerSeries.X v) =
      Sum.elim (coneRankYb e nE j₀ Y) (coneRankUb e nE j₀ u) v := by
    intro v
    show Φ (MvPowerSeries.rename finSumFinEquiv (MvPowerSeries.X v)) = _
    rw [MvPowerSeries.rename_X, hΦX, ht]
    rcases v with j | j
    · simp
    · simp
  have hψC : ∀ c, ψ (MvPowerSeries.C c) = ι c := by
    intro c
    show Φ (MvPowerSeries.rename finSumFinEquiv (MvPowerSeries.C c)) = _
    rw [MvPowerSeries.rename_C, ← hΦC]
    rfl
  have hψinj : Function.Injective ψ := hΦ.injective.comp hρ0.injective
  have hψfin : ψ.Finite := RingHom.Finite.comp hΦ.finite (RingHom.Finite.of_surjective _ hρ0.surjective)
  have hψs : Function.Surjective (MvPolynomial.eval₂Hom ψ xb) := by
    intro y
    obtain ⟨q, hq⟩ := hΦs y
    let ρ1 : MvPowerSeries (Fin (ne + nf)) κ →+* MvPowerSeries (Fin ne ⊕ Fin nf) κ :=
      (MvPowerSeries.renameEquiv κ finSumFinEquiv).symm.toRingEquiv.toRingHom
    refine ⟨MvPolynomial.map ρ1 q, ?_⟩
    rw [MvPolynomial.eval₂Hom_map_hom]
    have hc : ψ.comp ρ1 = Φ := by
      ext w
      show Φ (MvPowerSeries.renameEquiv κ finSumFinEquiv
        ((MvPowerSeries.renameEquiv κ finSumFinEquiv).symm w)) = Φ w
      rw [AlgEquiv.apply_symm_apply]
    rw [hc]
    exact hq
  let Z : ConeRankData.ConeRankProjection Cd (D ⧸ J) κ nf :=
    { ψ := ψ
      injective := hψinj
      finite := hψfin
      map_X := fun j => hψX (Sum.inl j)
      surjective := hψs }
  have hR := Z.rank_eq_rank
  let τ := coneRankTau nE j₀ a f
  let ρτ : MvPowerSeries (Fin (a + f) ⊕ {k : Fin s // k ≠ j₀}) κ →+*
      MvPowerSeries (Fin ne ⊕ Fin nf) κ := (MvPowerSeries.renameEquiv κ τ).toRingEquiv.toRingHom
  have hρτ : Function.Bijective ρτ := (MvPowerSeries.renameEquiv κ τ).bijective
  let ψ' : MvPowerSeries (Fin (a + f) ⊕ {k : Fin s // k ≠ j₀}) κ →+* D ⧸ J := ψ.comp ρτ
  have hψ'X : ∀ v, ψ' (MvPowerSeries.X v) =
      Ideal.Quotient.mk J (Sum.elim (Fin.append Y u) (fun k => e k.1) v) := by
    intro v
    show ψ (MvPowerSeries.rename τ (MvPowerSeries.X v)) = _
    rw [MvPowerSeries.rename_X, hψX]
    exact coneRankTau_elim e nE j₀ Y u v
  have hψ'C : ∀ c, ψ' (MvPowerSeries.C c) = ι c := by
    intro c
    show ψ (MvPowerSeries.rename τ (MvPowerSeries.C c)) = _
    rw [MvPowerSeries.rename_C, hψC]
  have hmemMax : ∀ i, Fin.append Y u i ∈ maximalIdeal D := by
    intro i
    rw [← hspan]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]; exact Ideal.subset_span (Or.inl (Or.inl (Or.inr ⟨j, rfl⟩)))
    · rw [Fin.append_right]; exact Ideal.subset_span (Or.inl (Or.inr ⟨j, rfl⟩))
  have hstr : (fun i => logStratumMk D e (Fin.append Y u i)) =
      Fin.append (fun j => logStratumMk D e (Y j)) (fun k => logStratumMk D e (u k)) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  have hmemR : (letI := ψ'.toModule; genericRank
      (MvPowerSeries (Fin (a + f) ⊕ {k : Fin s // k ≠ j₀}) κ) (D ⧸ J)) ∈ logMuRanks D e := by
    refine ⟨j₀, κ, inferInstance, a + f, ψ', hdim, hψinj.comp hρτ.injective,
      RingHom.Finite.comp hψfin (RingHom.Finite.of_surjective _ hρτ.surjective), ?_, ?_, ?_,
      ⟨Fin.append Y u, fun i => (hψ'X (Sum.inl i)).symm, ?_⟩, rfl⟩
    · intro y
      refine ⟨residue _ y, ?_, ?_⟩
      · dsimp only
        rw [hψ'C, hmaxJ, ← IsLocalRing.residue_eq_zero_iff, map_sub, hι, sub_self]
      · intro c hc
        rw [hψ'C, hmaxJ, ← IsLocalRing.residue_eq_zero_iff, map_sub, hι, sub_eq_zero] at hc
        exact hc.symm
    · intro i
      rw [hψ'X]
      exact Ideal.mem_map_of_mem _ (hmemMax i)
    · intro k
      rw [hψ'X]
      rfl
    · obtain ⟨M, hM⟩ := hred
      refine ⟨M, ?_⟩
      rw [hstr, coneRank_range_append]
      exact hM
  have hmu := logMu_eq_of_mem hD hs hmemR
  have hcong : (letI := ψ'.toModule; genericRank
      (MvPowerSeries (Fin (a + f) ⊕ {k : Fin s // k ≠ j₀}) κ) (D ⧸ J)) =
      (letI := ψ.toModule; genericRank (MvPowerSeries (Fin ne ⊕ Fin nf) κ) (D ⧸ J)) := by
    letI := ψ'.toModule
    letI := ψ.toModule
    exact logBasicMu_genericRank_congr ρτ hρτ (AddEquiv.refl _) fun v d => rfl
  rw [← hmu, hcong]
  exact hR.symm

end ConeRankBarMu

end Mixed

end LargeCharacteristic

end

noncomputable section

set_option linter.style.haveILetI false

open IsLocalRing

namespace LargeCharacteristic

namespace Mixed

section ConeRankLam

universe u

variable {D : Type u} [CommRing D] {s m a : ℕ} (x : Fin m → D) (Y : Fin a → D) (e : Fin s → D)
  (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ) (j₀ : Fin s)

def coneRankLam : Laurent D 1 →+* Laurent (D ⧸ Ideal.span {e j₀}) 1 :=
  AddMonoidAlgebra.mapRingHom _ (Ideal.Quotient.mk (Ideal.span {e j₀}))

theorem coneRankLam_monomial (l : Fin 1 → ℤ) (d : D) :
    coneRankLam e j₀ (Laurent.monomial l d) =
      Laurent.monomial l (Ideal.Quotient.mk (Ideal.span {e j₀}) d) := by
  simp [coneRankLam, Laurent.monomial]

theorem coneRankLam_coeff (z : Laurent D 1) (l : Fin 1 → ℤ) :
    (coneRankLam e j₀ z).coeff l = Ideal.Quotient.mk (Ideal.span {e j₀}) (z.coeff l) := by
  simp [coneRankLam]

theorem coneRankLam_algebraMap (d : D) :
    coneRankLam e j₀ (algebraMap D (Laurent D 1) d) =
      algebraMap (D ⧸ Ideal.span {e j₀}) (Laurent (D ⧸ Ideal.span {e j₀}) 1)
        (Ideal.Quotient.mk (Ideal.span {e j₀}) d) := by
  rw [genericRankVertex_algebraMap, coneRankLam_monomial, genericRankVertex_algebraMap]

theorem coneRankLam_tau :
    coneRankLam e j₀ (Laurent.tau 0 : Laurent D 1) =
      (Laurent.tau 0 : Laurent (D ⧸ Ideal.span {e j₀}) 1) := by
  unfold Laurent.tau
  rw [coneRankLam_monomial, map_one]

abbrev coneRankRees : Subalgebra (D ⧸ Ideal.span {e j₀}) (Laurent (D ⧸ Ideal.span {e j₀}) 1) :=
  vertexAlgebra (fun i => Ideal.Quotient.mk (Ideal.span {e j₀}) (x i)) (coneRankYb e nE j₀ Y) N
    (coneRankNb nE j₀ nY)

theorem coneRankRees_gen (v : ConeRankIY nE j₀ a) :
    Laurent.monomial (fun _ => -((coneRankNv nE j₀ nY v : ℕ) : ℤ))
      (Ideal.Quotient.mk (Ideal.span {e j₀}) (coneRankYv e nE j₀ Y v)) ∈
      coneRankRees x Y e N nY nE j₀ := by
  have h := Algebra.subset_adjoin (R := D ⧸ Ideal.span {e j₀})
    (A := Laurent (D ⧸ Ideal.span {e j₀}) 1)
    (s := ({(Laurent.tau 0 : Laurent (D ⧸ Ideal.span {e j₀}) 1)} ∪ Set.range (fun i => Laurent.monomial (fun _ => -(N : ℤ))
      (Ideal.Quotient.mk (Ideal.span {e j₀}) (x i))) ∪
      Set.range (fun j => Laurent.monomial (fun _ => -(coneRankNb nE j₀ nY j : ℤ))
        (coneRankYb e nE j₀ Y j)))) (Or.inr ⟨(coneRankEY nE j₀ a).symm v, rfl⟩)
  have e1 := coneRankYb_symm e nE j₀ Y v
  have e2 := coneRankNb_symm nE j₀ nY v
  simp only [e1, e2] at h
  exact h

theorem coneRankLam_mem {z : Laurent D 1} (hz : z ∈ logVertexAlgebra x Y e N nY nE) :
    coneRankLam e j₀ z ∈ coneRankRees x Y e N nY nE j₀ := by
  classical
  induction hz using Algebra.adjoin_induction with
  | mem g hg =>
    rcases hg with ((hg | ⟨i, rfl⟩) | ⟨j, rfl⟩) | ⟨k, rfl⟩
    · rw [Set.mem_singleton_iff] at hg
      subst hg
      rw [coneRankLam_tau]
      exact Algebra.subset_adjoin (Or.inl (Or.inl rfl))
    · rw [coneRankLam_monomial]
      exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))
    · rw [coneRankLam_monomial]
      exact coneRankRees_gen x Y e N nY nE j₀ (Sum.inl j)
    · rw [coneRankLam_monomial]
      by_cases hkj : k = j₀
      · subst hkj
        rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _),
          genericRankVertex_monomial_zero]
        exact zero_mem _
      · by_cases hk : 0 < nE k
        · exact coneRankRees_gen x Y e N nY nE j₀ (Sum.inr ⟨⟨k, hkj⟩, hk⟩)
        · have h0 : nE k = 0 := by omega
          have : (fun _ : Fin 1 => -((nE k : ℕ) : ℤ)) = 0 := by
            funext i
            simp [h0]
          rw [this, ← genericRankVertex_algebraMap]
          exact Subalgebra.algebraMap_mem _ _
  | algebraMap d =>
    rw [coneRankLam_algebraMap]
    exact Subalgebra.algebraMap_mem _ _
  | add z w _ _ hz hw => rw [map_add]; exact add_mem hz hw
  | mul z w _ _ hz hw => rw [map_mul]; exact mul_mem hz hw

def coneRankLamB : logVertexAlgebra x Y e N nY nE →+* coneRankRees x Y e N nY nE j₀ :=
  ((coneRankLam e j₀).comp (logVertexAlgebra x Y e N nY nE).val.toRingHom).codRestrict _
    fun z => coneRankLam_mem x Y e N nY nE j₀ z.2

theorem coneRankLamB_coe (z : logVertexAlgebra x Y e N nY nE) :
    ((coneRankLamB x Y e N nY nE j₀ z : coneRankRees x Y e N nY nE j₀) :
      Laurent (D ⧸ Ideal.span {e j₀}) 1) = coneRankLam e j₀ z :=
  rfl

theorem coneRankLamB_surjective : Function.Surjective (coneRankLamB x Y e N nY nE j₀) := by
  classical
  rintro ⟨z, hz⟩
  suffices h : ∃ b : logVertexAlgebra x Y e N nY nE, coneRankLam e j₀ b = z by
    obtain ⟨b, hb⟩ := h
    exact ⟨b, Subtype.ext hb⟩
  induction hz using Algebra.adjoin_induction with
  | mem g hg =>
    rcases hg with (hg | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · rw [Set.mem_singleton_iff] at hg
      subst hg
      exact ⟨logVertexT x Y e N nY nE, coneRankLam_tau e j₀⟩
    · exact ⟨logVertexX x Y e N nY nE i, coneRankLam_monomial e j₀ _ _⟩
    · obtain ⟨v, rfl⟩ := (coneRankEY nE j₀ a).symm.surjective i
      simp only [coneRankYb_symm, coneRankNb_symm]
      rcases v with j | k
      · exact ⟨logVertexY x Y e N nY nE j, coneRankLam_monomial e j₀ _ _⟩
      · exact ⟨logVertexE x Y e N nY nE k.1.1, coneRankLam_monomial e j₀ _ _⟩
  | algebraMap d =>
    obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective d
    exact ⟨algebraMap D _ d, by
      rw [Subalgebra.coe_algebraMap, coneRankLam_algebraMap]⟩
  | add z w _ _ hz hw =>
    obtain ⟨b, hb⟩ := hz
    obtain ⟨c, hc⟩ := hw
    exact ⟨b + c, by rw [Subalgebra.coe_add, map_add, hb, hc]⟩
  | mul z w _ _ hz hw =>
    obtain ⟨b, hb⟩ := hz
    obtain ⟨c, hc⟩ := hw
    exact ⟨b * c, by rw [Subalgebra.coe_mul, map_mul, hb, hc]⟩

theorem coneRank_monomial_nat_mem (j : ℕ) (c : D) :
    Laurent.monomial (fun _ => (j : ℤ)) c ∈ logVertexAlgebra x Y e N nY nE := by
  have h : (Laurent.monomial (fun _ => (j : ℤ)) c : Laurent D 1) =
      (Laurent.tau 0 : Laurent D 1) ^ j * algebraMap D (Laurent D 1) c := by
    rw [genericRankVertex_tau_eq, genericRankVertex_monomial_pow, genericRankVertex_algebraMap,
      genericRankVertex_monomial_mul, one_pow, one_mul]
    congr 1
    funext i
    simp
  rw [h]
  exact mul_mem (pow_mem (logVertexT x Y e N nY nE).2 j) (Subalgebra.algebraMap_mem _ _)

theorem coneRank_exists_tau_pow_mul_mem (z : Laurent D 1) :
    ∃ k : ℕ, (Laurent.tau 0 : Laurent D 1) ^ k * z ∈ logVertexAlgebra x Y e N nY nE := by
  induction z using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, by rw [mul_zero]; exact zero_mem _⟩
  | add z w hz hw =>
    obtain ⟨k, hk⟩ := hz
    obtain ⟨l, hl⟩ := hw
    refine ⟨k + l, ?_⟩
    have hT := (logVertexT x Y e N nY nE).2
    rw [mul_add, pow_add]
    refine add_mem ?_ ?_
    · rw [mul_comm ((Laurent.tau 0 : Laurent D 1) ^ k), mul_assoc]
      exact mul_mem (pow_mem hT l) hk
    · rw [mul_assoc]
      exact mul_mem (pow_mem hT k) hl
  | single l r =>
    refine ⟨(l 0).natAbs, ?_⟩
    have h : (Laurent.tau 0 : Laurent D 1) ^ (l 0).natAbs * AddMonoidAlgebra.single l r =
        Laurent.monomial (fun _ => (((l 0 + (l 0).natAbs).toNat : ℕ) : ℤ)) r := by
      rw [genericRankVertex_tau_eq, genericRankVertex_monomial_pow, one_pow]
      show Laurent.monomial _ 1 * Laurent.monomial l r = _
      rw [genericRankVertex_monomial_mul, one_mul]
      congr 1
      funext i
      fin_cases i
      have : 0 ≤ l 0 + ((l 0).natAbs : ℤ) := by
        have := neg_abs_le (l 0)
        rw [Int.abs_eq_natAbs] at this
        omega
      simp only [Pi.add_apply, Pi.smul_apply]
      rw [Int.toNat_of_nonneg this]
      simp only [nsmul_eq_mul, mul_one]
      exact add_comm _ _
    rw [h]
    exact coneRank_monomial_nat_mem x Y e N nY nE _ _

theorem coneRankLam_E : coneRankLam e j₀ (logVertexE x Y e N nY nE j₀ : Laurent D 1) = 0 := by
  show coneRankLam e j₀ (Laurent.monomial _ (e j₀)) = 0
  rw [coneRankLam_monomial, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _),
    genericRankVertex_monomial_zero]

theorem coneRank_tau_pow_cancel {R : Type*} [CommRing R] (k : ℕ) :
    Laurent.monomial (fun _ => -(k : ℤ)) (1 : R) * (Laurent.tau 0 : Laurent R 1) ^ k = 1 := by
  rw [genericRankVertex_tau_eq, genericRankVertex_monomial_pow, genericRankVertex_monomial_mul,
    one_pow, one_mul]
  have : ((fun _ : Fin 1 => -(k : ℤ)) + k • fun _ : Fin 1 => (1 : ℤ)) = 0 := by
    funext i
    simp
  rw [this]
  rfl

theorem coneRankLam_eq_zero_iff (b : logVertexAlgebra x Y e N nY nE) :
    coneRankLam e j₀ (b : Laurent D 1) = 0 ↔ ∃ k : ℕ, logVertexT x Y e N nY nE ^ k * b ∈
      Ideal.span {logVertexE x Y e N nY nE j₀} := by
  classical
  constructor
  · intro hb
    set B : Laurent D 1 := b.1
    have hc : ∀ l, ∃ c : D, c * e j₀ = B.coeff l := fun l => by
      have h := congrArg (fun z : Laurent (D ⧸ Ideal.span {e j₀}) 1 => z.coeff l) hb
      simp only [coneRankLam_coeff] at h
      exact Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 (by simpa using h))
    let c' : (Fin 1 → ℤ) → D := fun l => if B.coeff l = 0 then 0 else (hc l).choose
    have hc' : ∀ l, c' l * e j₀ = B.coeff l := fun l => by
      by_cases h : B.coeff l = 0
      · simp [c', h]
      · simp only [c', if_neg h]
        exact (hc l).choose_spec
    let B' : Laurent D 1 := AddMonoidAlgebra.ofCoeff (Finsupp.onFinset B.coeff.support c' (by
      intro l hl
      rw [Finsupp.mem_support_iff]
      intro h0
      exact hl (by simp [c', h0])))
    have hB : B = algebraMap D (Laurent D 1) (e j₀) * B' := by
      ext l
      rw [← Algebra.smul_def]
      simp [B', ← hc' l, mul_comm]
    obtain ⟨k, hk⟩ := coneRank_exists_tau_pow_mul_mem x Y e N nY nE
      (Laurent.monomial (fun _ => (nE j₀ : ℤ)) 1 * B')
    refine ⟨k, Ideal.mem_span_singleton'.2 ⟨⟨_, hk⟩, Subtype.ext ?_⟩⟩
    show (Laurent.tau 0 : Laurent D 1) ^ k * (Laurent.monomial (fun _ => (nE j₀ : ℤ)) 1 * B') *
        Laurent.monomial (fun _ => -(nE j₀ : ℤ)) (e j₀) = (Laurent.tau 0 : Laurent D 1) ^ k * B
    rw [hB, genericRankVertex_algebraMap]
    have h1 : (Laurent.monomial (fun _ => (nE j₀ : ℤ)) (1 : D) : Laurent D 1) *
        Laurent.monomial (fun _ => -(nE j₀ : ℤ)) (e j₀) = Laurent.monomial 0 (e j₀) := by
      rw [genericRankVertex_monomial_mul, one_mul]
      congr 1
      funext i
      simp
    calc (Laurent.tau 0 : Laurent D 1) ^ k * (Laurent.monomial (fun _ => (nE j₀ : ℤ)) 1 * B') *
          Laurent.monomial (fun _ => -(nE j₀ : ℤ)) (e j₀)
        = (Laurent.tau 0 : Laurent D 1) ^ k * ((Laurent.monomial (fun _ => (nE j₀ : ℤ)) 1 *
          Laurent.monomial (fun _ => -(nE j₀ : ℤ)) (e j₀)) * B') := by ring
      _ = _ := by rw [h1]
  · rintro ⟨k, hk⟩
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 hk
    have h := congrArg (fun z : logVertexAlgebra x Y e N nY nE => coneRankLam e j₀ (z : Laurent D 1)) hw
    simp only [Subalgebra.coe_mul, SubmonoidClass.coe_pow, map_mul, map_pow, coneRankLam_E,
      mul_zero] at h
    have h2 : coneRankLam e j₀ (logVertexT x Y e N nY nE : Laurent D 1) = Laurent.tau 0 :=
      coneRankLam_tau e j₀
    rw [h2] at h
    have h3 := congrArg (fun z => Laurent.monomial (fun _ => -(k : ℤ)) (1 : D ⧸ Ideal.span {e j₀}) * z) h
    simp only [mul_zero, ← mul_assoc, coneRank_tau_pow_cancel, one_mul] at h3
    exact h3.symm

end ConeRankLam

end Mixed

end LargeCharacteristic

end

noncomputable section

set_option linter.style.haveILetI false

open IsLocalRing

namespace LargeCharacteristic

namespace Mixed

section ConeRankSeqAbstract

universe u v

variable {S : Type u} [CommRing S] (T ε : S) {V : Type v} [CommRing V] (Λ : S →+* V)

def ConeRankGrM : Type v := V ⧸ Ideal.span {Λ T}

instance : AddCommGroup (ConeRankGrM T Λ) :=
  inferInstanceAs (AddCommGroup (V ⧸ Ideal.span {Λ T}))

instance : Module S (ConeRankGrM T Λ) :=
  ((Ideal.Quotient.mk (Ideal.span {Λ T})).comp Λ).toModule

def coneRankToM (z : V ⧸ Ideal.span {Λ T}) : ConeRankGrM T Λ := z

def coneRankOfM (z : ConeRankGrM T Λ) : V ⧸ Ideal.span {Λ T} := z

theorem coneRankGrM_smul (b : S) (z : V ⧸ Ideal.span {Λ T}) :
    b • coneRankToM T Λ z = coneRankToM T Λ (Ideal.Quotient.mk _ (Λ b) * z) :=
  rfl

theorem coneRankToM_add (z w : V ⧸ Ideal.span {Λ T}) :
    coneRankToM T Λ (z + w) = coneRankToM T Λ z + coneRankToM T Λ w :=
  rfl

theorem coneRankToM_zero : coneRankToM T Λ (0 : V ⧸ Ideal.span {Λ T}) = 0 :=
  rfl

theorem coneRankGrM_killed (hε : Λ ε = 0) :
    Module.IsTorsionBySet S (ConeRankGrM T Λ) (Ideal.span {T} ⊔ Ideal.span {ε} : Ideal S) := by
  intro z r
  obtain ⟨r, hr⟩ := r
  change (Ideal.Quotient.mk (Ideal.span {Λ T}) (Λ r) * coneRankOfM T Λ z :
    V ⧸ Ideal.span {Λ T}) = (0 : V ⧸ Ideal.span {Λ T})
  have : Ideal.Quotient.mk (Ideal.span {Λ T}) (Λ r) = 0 := by
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 hr
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hp
    obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.1 hq
    rw [map_add, map_mul, map_mul, hε, mul_zero, add_zero, map_mul,
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), mul_zero]
  rw [this, zero_mul]

def coneRankTor : Submodule S (S ⧸ Ideal.span {ε}) where
  carrier := {z | ∃ k : ℕ, T ^ k • z = 0}
  add_mem' := by
    rintro z w ⟨k, hk⟩ ⟨l, hl⟩
    refine ⟨k + l, ?_⟩
    have h1 : T ^ (k + l) • z = T ^ l • (T ^ k • z) := by rw [pow_add, mul_comm, mul_smul]
    have h2 : T ^ (k + l) • w = T ^ k • (T ^ l • w) := by rw [pow_add, mul_smul]
    rw [smul_add, h1, h2, hk, hl, smul_zero, smul_zero, add_zero]
  zero_mem' := ⟨0, smul_zero _⟩
  smul_mem' := by
    rintro c z ⟨k, hk⟩
    exact ⟨k, by rw [smul_comm, hk, smul_zero]⟩

theorem coneRankQuot_killed :
    Module.IsTorsionBySet S (S ⧸ Ideal.span {ε}) (Ideal.span {ε} : Ideal S) := by
  intro z r
  obtain ⟨r, hr⟩ := r
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
  change Ideal.Quotient.mk (Ideal.span {ε}) (r * b) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mul_mem_right _ _ hr

variable (hε : Λ ε = 0)

def coneRankLift : S ⧸ Ideal.span {ε} →+* V :=
  Ideal.Quotient.lift _ Λ fun z hz => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hz
    rw [map_mul, hε, mul_zero]

theorem coneRankLift_mk (b : S) : coneRankLift ε Λ hε (Ideal.Quotient.mk _ b) = Λ b :=
  rfl

theorem coneRankLift_eq_zero_iff (hker : ∀ b, Λ b = 0 ↔ ∃ k : ℕ, T ^ k * b ∈ Ideal.span {ε})
    (z : S ⧸ Ideal.span {ε}) : coneRankLift ε Λ hε z = 0 ↔ z ∈ coneRankTor T ε := by
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [coneRankLift_mk, hker]
  refine exists_congr fun k => ?_
  change _ ↔ Ideal.Quotient.mk (Ideal.span {ε}) (T ^ k * b) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]

end ConeRankSeqAbstract

section ConeRankSeqExact

universe u v

variable {S : Type u} [CommRing S] [IsNoetherianRing S] (T ε : S) {V : Type v} [CommRing V]
  (Λ : S →+* V) (hΛ : Function.Surjective Λ) (hε : Λ ε = 0)
  (hker : ∀ b, Λ b = 0 ↔ ∃ k : ℕ, T ^ k * b ∈ Ideal.span {ε})
  {R₁ : Type*} [CommRing R₁] [IsDomain R₁] (φ₁ : R₁ →+* S ⧸ (Ideal.span {T} ⊔ Ideal.span {ε}))

include hΛ hker in

theorem coneRank_seq (hφ : φ₁.Finite) :
    coneRankRk _ φ₁ ((S ⧸ Ideal.span {ε}) ⧸ (Ideal.span {T} • ⊤ : Submodule S (S ⧸ Ideal.span {ε})))
        (coneRankChi_quot_killed _ _ _ (coneRankQuot_killed ε)) =
      coneRankRk _ φ₁ (Submodule.torsionBy S (S ⧸ Ideal.span {ε}) T)
        (coneRankChi_tors_killed _ _ _ (coneRankQuot_killed ε)) +
      coneRankRk _ φ₁ (ConeRankGrM T Λ) (coneRankGrM_killed T ε Λ hε) := by
  classical
  set Tor := coneRankTor T ε with hTordef
  have hJB := coneRankQuot_killed (S := S) ε
  have hJT : Module.IsTorsionBySet S Tor (Ideal.span {ε} : Ideal S) := coneRankChi_sub_killed Tor hJB
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ∀ t : Tor, T ^ k • t = 0 := by
    let F : ℕ →o Submodule S (S ⧸ Ideal.span {ε}) :=
      ⟨fun n => Submodule.torsionBy _ _ (T ^ n), fun n n' h z hz => by
        rw [Submodule.mem_torsionBy_iff] at hz ⊢
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
        rw [pow_add, mul_comm, mul_smul, hz, smul_zero]⟩
    obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance F
    refine ⟨n, fun t => ?_⟩
    apply Subtype.ext
    rw [Submodule.coe_smul, ZeroMemClass.coe_zero]
    obtain ⟨j, hj⟩ := t.2
    have h1 : (t : S ⧸ Ideal.span {ε}) ∈ F (max n j) := by
      show _ ∈ Submodule.torsionBy _ _ (T ^ max n j)
      rw [Submodule.mem_torsionBy_iff]
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_max_right n j)
      rw [hd, pow_add, mul_comm, mul_smul, hj, smul_zero]
    rw [← hn (max n j) (le_max_left n j)] at h1
    exact (Submodule.mem_torsionBy_iff _ _).1 h1
  have hchi := coneRankChi T (Ideal.span {ε}) φ₁ hφ k Tor hJT hk
  let PT : Submodule S Tor := Ideal.span {T} • ⊤
  let PB : Submodule S (S ⧸ Ideal.span {ε}) := Ideal.span {T} • ⊤
  have hle : PT ≤ PB.comap Tor.subtype := by
    rw [← Submodule.map_le_iff_le_comap, Submodule.map_smul'']
    exact Submodule.smul_mono le_rfl le_top
  let f : (Tor ⧸ PT) →ₗ[S] ((S ⧸ Ideal.span {ε}) ⧸ PB) := PT.mapQ PB Tor.subtype hle
  let gB : (S ⧸ Ideal.span {ε}) →ₗ[S] ConeRankGrM T Λ :=
    { toFun := fun z => coneRankToM T Λ (Ideal.Quotient.mk _ (coneRankLift ε Λ hε z))
      map_add' := fun z w => by rw [map_add, map_add, coneRankToM_add]
      map_smul' := fun r z => by
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
        rw [RingHom.id_apply, coneRankGrM_smul]
        change coneRankToM T Λ (Ideal.Quotient.mk _ (coneRankLift ε Λ hε
          (Ideal.Quotient.mk _ (r * b)))) = _
        rw [coneRankLift_mk, coneRankLift_mk, map_mul, map_mul] }
  have hgB : PB ≤ LinearMap.ker gB := by
    intro z hz
    rw [coneRankChi_mem_smul_top] at hz
    obtain ⟨y, rfl⟩ := hz
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [LinearMap.mem_ker]
    change coneRankToM T Λ (Ideal.Quotient.mk _ (coneRankLift ε Λ hε
      (Ideal.Quotient.mk _ (T * b)))) = 0
    rw [coneRankLift_mk, map_mul, map_mul,
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), zero_mul]
    rfl
  let g := PB.liftQ gB hgB
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro q hq
    induction q using Submodule.Quotient.induction_on with
    | H t =>
      change Submodule.Quotient.mk (t : S ⧸ Ideal.span {ε}) = 0 at hq
      rw [Submodule.Quotient.mk_eq_zero, coneRankChi_mem_smul_top] at hq
      obtain ⟨y, hy⟩ := hq
      obtain ⟨j, hj⟩ := t.2
      have hyT : y ∈ Tor := ⟨j + 1, by
        rw [pow_succ, mul_smul, hy]
        exact hj⟩
      rw [Submodule.Quotient.mk_eq_zero, coneRankChi_mem_smul_top]
      exact ⟨⟨y, hyT⟩, Subtype.ext hy⟩
  have hg : Function.Surjective g := by
    intro z
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective (coneRankOfM T Λ z)
    obtain ⟨b, rfl⟩ := hΛ v
    exact ⟨Submodule.Quotient.mk (Ideal.Quotient.mk _ b), rfl⟩
  have hfg : LinearMap.range f = LinearMap.ker g := by
    ext q
    constructor
    · rintro ⟨q', rfl⟩
      induction q' using Submodule.Quotient.induction_on with
      | H t =>
        rw [LinearMap.mem_ker]
        change coneRankToM T Λ (Ideal.Quotient.mk _ (coneRankLift ε Λ hε
          (t : S ⧸ Ideal.span {ε}))) = 0
        rw [(coneRankLift_eq_zero_iff T ε Λ hε hker _).2 t.2, map_zero]
        rfl
    · intro hq
      induction q using Submodule.Quotient.induction_on with
      | H z =>
        rw [LinearMap.mem_ker] at hq
        change Ideal.Quotient.mk _ (coneRankLift ε Λ hε z) = 0 at hq
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at hq
        obtain ⟨w', hw'⟩ := hq
        obtain ⟨b, rfl⟩ := hΛ w'
        have hmem : z - T • Ideal.Quotient.mk (Ideal.span {ε}) b ∈ Tor := by
          rw [← coneRankLift_eq_zero_iff T ε Λ hε hker]
          change coneRankLift ε Λ hε (z - Ideal.Quotient.mk _ (T * b)) = 0
          rw [map_sub, coneRankLift_mk, map_mul, ← hw', mul_comm, sub_self]
        refine ⟨Submodule.Quotient.mk ⟨_, hmem⟩, ?_⟩
        change Submodule.Quotient.mk (z - T • Ideal.Quotient.mk _ b) = Submodule.Quotient.mk z
        rw [Submodule.Quotient.eq, sub_sub_cancel_left, neg_mem_iff, coneRankChi_mem_smul_top]
        exact ⟨_, rfl⟩
  have hQT := coneRankChi_quot_killed T (Ideal.span {ε}) Tor hJT
  have hQB := coneRankChi_quot_killed T (Ideal.span {ε}) _ hJB
  have E1 := coneRankRk_exact _ φ₁ hφ hQT hQB (coneRankGrM_killed T ε Λ hε) f g hf hg hfg
  have hTT := coneRankChi_tors_killed T (Ideal.span {ε}) Tor hJT
  have hTB := coneRankChi_tors_killed T (Ideal.span {ε}) _ hJB
  let iso : Submodule.torsionBy S Tor T ≃ₗ[S] Submodule.torsionBy S (S ⧸ Ideal.span {ε}) T :=
    { toFun := fun z => ⟨z.1.1, by
        rw [Submodule.mem_torsionBy_iff]
        exact congrArg Subtype.val ((Submodule.mem_torsionBy_iff _ _).1 z.2)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun z => ⟨⟨z.1, ⟨1, by
          rw [pow_one]
          exact (Submodule.mem_torsionBy_iff _ _).1 z.2⟩⟩, by
        rw [Submodule.mem_torsionBy_iff]
        exact Subtype.ext ((Submodule.mem_torsionBy_iff _ _).1 z.2)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have E2 := coneRankRk_congr _ φ₁ hTT hTB iso
  rw [E1, hchi, E2]

end ConeRankSeqExact

end Mixed

end LargeCharacteristic

end

noncomputable section

set_option linter.style.haveILetI false

open IsLocalRing

namespace LargeCharacteristic

namespace Mixed

section ConeRankFin

universe u v w

variable {S : Type u} [CommRing S] (T ε : S) {RR : Type w} [CommRing RR]
  (ρ : RR →+* S ⧸ Ideal.span {T}) (ε' : RR) (hρε : ρ ε' = Ideal.Quotient.mk _ ε)

def coneRankPhi : RR ⧸ Ideal.span {ε'} →+* S ⧸ (Ideal.span {T} ⊔ Ideal.span {ε}) :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.factor (le_sup_left :
      Ideal.span {T} ≤ Ideal.span {T} ⊔ Ideal.span {ε})).comp ρ) (by
    intro z hz
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hz
    simp only [map_mul, RingHom.comp_apply, hρε, Ideal.Quotient.factor_mk,
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)),
      mul_zero])

theorem coneRankPhi_mk (r : RR) :
    coneRankPhi T ε ρ ε' hρε (Ideal.Quotient.mk _ r) = Ideal.Quotient.factor (le_sup_left :
      Ideal.span {T} ≤ Ideal.span {T} ⊔ Ideal.span {ε}) (ρ r) :=
  rfl

theorem coneRankPhi_finite (hρ : ρ.Finite) : (coneRankPhi T ε ρ ε' hρε).Finite := by
  have h2 : ((Ideal.Quotient.factor (le_sup_left :
      Ideal.span {T} ≤ Ideal.span {T} ⊔ Ideal.span {ε})).comp ρ).Finite :=
    RingHom.Finite.comp (RingHom.Finite.of_surjective _ (Ideal.Quotient.factor_surjective _)) hρ
  have h1 : (coneRankPhi T ε ρ ε' hρε).comp (Ideal.Quotient.mk (Ideal.span {ε'})) =
      (Ideal.Quotient.factor (le_sup_left :
        Ideal.span {T} ≤ Ideal.span {T} ⊔ Ideal.span {ε})).comp ρ := by
    ext r
    rfl
  rw [← h1] at h2
  exact RingHom.Finite.of_comp_finite h2

def coneRankQuotEquiv {M : Type*} [AddCommGroup M] {A B : Type*} [Ring A] [Ring B] [Module A M]
    [Module B M] (p : Submodule A M) (q : Submodule B M) (h : ∀ x, x ∈ p ↔ x ∈ q) :
    (M ⧸ p) ≃+ (M ⧸ q) :=
  ((Submodule.Quotient.restrictScalarsEquiv ℤ p).symm.trans ((Submodule.quotEquivOfEq _ _
    (Submodule.ext fun x => h x)).trans (Submodule.Quotient.restrictScalarsEquiv ℤ q))).toAddEquiv

theorem coneRankQuotEquiv_mk {M : Type*} [AddCommGroup M] {A B : Type*} [Ring A] [Ring B]
    [Module A M] [Module B M] (p : Submodule A M) (q : Submodule B M) (h : ∀ x, x ∈ p ↔ x ∈ q)
    (x : M) : coneRankQuotEquiv p q h (Submodule.Quotient.mk x) = Submodule.Quotient.mk x :=
  rfl

end ConeRankFin

section ConeRankFinRank

universe u v w

variable {S : Type u} [CommRing S] (T ε : S) {RR : Type w} [CommRing RR] [IsDomain RR]
  [IsNoetherianRing RR] (ρ : RR →+* S ⧸ Ideal.span {T}) (ε' : RR)
  (hρε : ρ ε' = Ideal.Quotient.mk _ ε)

theorem coneRank_rankFormula (hT : T ∈ nonZeroDivisors S) (hε : ε ∈ nonZeroDivisors S)
    (hρ : ρ.Finite) (hne : ε' ≠ 0) [(Ideal.span {ε'}).IsPrime] :
    (letI := ρ.toModule; genericRank RR (S ⧸ Ideal.span {T})) +
      coneRankRk _ (coneRankPhi T ε ρ ε' hρε) (Submodule.torsionBy S (S ⧸ Ideal.span {ε}) T)
        (coneRankChi_tors_killed _ _ _ (coneRankQuot_killed ε)) =
    coneRankRk _ (coneRankPhi T ε ρ ε' hρε)
        ((S ⧸ Ideal.span {ε}) ⧸ (Ideal.span {T} • ⊤ : Submodule S (S ⧸ Ideal.span {ε})))
        (coneRankChi_quot_killed _ _ _ (coneRankQuot_killed ε)) := by
  letI : Algebra RR (S ⧸ Ideal.span {T}) := ρ.toAlgebra
  have : Module.Finite RR (S ⧸ Ideal.span {T}) := hρ
  have RF := rankFormula_genericRank hne (S ⧸ Ideal.span {T})
  set φ₁ := coneRankPhi T ε ρ ε' hρε with hφ₁
  have hlift : ∀ r₀ : RR, ∃ s : S, Ideal.Quotient.mk (Ideal.span {T}) s = ρ r₀ ∧
      Ideal.Quotient.mk (Ideal.span {T} ⊔ Ideal.span {ε}) s = φ₁ (Ideal.Quotient.mk _ r₀) := by
    intro r₀
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (ρ r₀)
    refine ⟨s, hs, ?_⟩
    rw [hφ₁, coneRankPhi_mk, ← hs, Ideal.Quotient.factor_mk]
  have hTors : genericRank (RR ⧸ Ideal.span {ε'})
      (Submodule.torsionBy RR (S ⧸ Ideal.span {T}) ε') =
      coneRankRk _ φ₁ (Submodule.torsionBy S (S ⧸ Ideal.span {ε}) T)
        (coneRankChi_tors_killed _ _ _ (coneRankQuot_killed ε)) := by
    obtain ⟨g, hg⟩ := logBasicMu_exists_torsion_equiv hT hε
    have hmem1 : ∀ x : S ⧸ Ideal.span {T}, x ∈ Submodule.torsionBy RR (S ⧸ Ideal.span {T}) ε' ↔
        x ∈ Submodule.torsionBy (S ⧸ Ideal.span {T}) (S ⧸ Ideal.span {T})
          (Ideal.Quotient.mk (Ideal.span {T}) ε) := by
      intro x
      rw [Submodule.mem_torsionBy_iff, Submodule.mem_torsionBy_iff, Algebra.smul_def, smul_eq_mul]
      show ρ ε' * x = 0 ↔ _
      rw [hρε]
    have hmem3 : ∀ x : S ⧸ Ideal.span {ε}, x ∈ Submodule.torsionBy (S ⧸ Ideal.span {ε})
        (S ⧸ Ideal.span {ε}) (Ideal.Quotient.mk (Ideal.span {ε}) T) ↔
        x ∈ Submodule.torsionBy S (S ⧸ Ideal.span {ε}) T := by
      intro x
      rw [Submodule.mem_torsionBy_iff, Submodule.mem_torsionBy_iff, smul_eq_mul, Algebra.smul_def,
        Ideal.Quotient.algebraMap_eq]
    let e1 : Submodule.torsionBy RR (S ⧸ Ideal.span {T}) ε' ≃+ Submodule.torsionBy
        (S ⧸ Ideal.span {T}) (S ⧸ Ideal.span {T}) (Ideal.Quotient.mk (Ideal.span {T}) ε) :=
      { toFun := fun m => ⟨m.1, (hmem1 _).1 m.2⟩
        invFun := fun m => ⟨m.1, (hmem1 _).2 m.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl }
    let e3 : Submodule.torsionBy (S ⧸ Ideal.span {ε}) (S ⧸ Ideal.span {ε})
        (Ideal.Quotient.mk (Ideal.span {ε}) T) ≃+ Submodule.torsionBy S (S ⧸ Ideal.span {ε}) T :=
      { toFun := fun m => ⟨m.1, (hmem3 _).1 m.2⟩
        invFun := fun m => ⟨m.1, (hmem3 _).2 m.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl }
    letI := coneRankModule _ φ₁ (Submodule.torsionBy S (S ⧸ Ideal.span {ε}) T)
      (coneRankChi_tors_killed _ _ _ (coneRankQuot_killed ε))
    rw [coneRankRk, ← finiteAlgebraRank_genericRank_eq_finrank]
    refine logBasicMu_genericRank_congr (RingHom.id _) Function.bijective_id
      ((e1.trans g).trans e3) ?_
    intro r m
    obtain ⟨r₀, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨s, hs1, hs2⟩ := hlift r₀
    rw [RingHom.id_apply, coneRankModule_smul _ φ₁ _ _ hs2]
    have step1 : e1 (Ideal.Quotient.mk (Ideal.span {ε'}) r₀ • m) =
        Ideal.Quotient.mk (Ideal.span {T}) s • e1 m := by
      apply Subtype.ext
      show ρ r₀ * (m : S ⧸ Ideal.span {T}) = Ideal.Quotient.mk (Ideal.span {T}) s * m
      rw [hs1]
    show e3 (g (e1 _)) = s • e3 (g (e1 m))
    rw [step1, hg]
    apply Subtype.ext
    show Ideal.Quotient.mk (Ideal.span {ε}) s * ((g (e1 m)) : S ⧸ Ideal.span {ε}) =
      s • ((g (e1 m)) : S ⧸ Ideal.span {ε})
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq]
  have hQuot : genericRank (RR ⧸ Ideal.span {ε'}) ((S ⧸ Ideal.span {T}) ⧸
      (Ideal.span {ε'} • ⊤ : Submodule RR (S ⧸ Ideal.span {T}))) =
      coneRankRk _ φ₁ ((S ⧸ Ideal.span {ε}) ⧸ (Ideal.span {T} • ⊤ : Submodule S (S ⧸ Ideal.span {ε})))
        (coneRankChi_quot_killed _ _ _ (coneRankQuot_killed ε)) := by
    obtain ⟨g, hg⟩ := logBasicMu_exists_quot_equiv T ε
    have h1 : ∀ x : S ⧸ Ideal.span {T},
        x ∈ (Ideal.span {ε'} • ⊤ : Submodule RR (S ⧸ Ideal.span {T})) ↔
        x ∈ (Ideal.span {Ideal.Quotient.mk (Ideal.span {T}) ε} • ⊤ :
          Submodule (S ⧸ Ideal.span {T}) (S ⧸ Ideal.span {T})) := by
      intro x
      rw [coneRankChi_mem_smul_top, coneRankChi_mem_smul_top]
      refine exists_congr fun y => ?_
      rw [Algebra.smul_def, smul_eq_mul]
      show ρ ε' * y = x ↔ _
      rw [hρε]
    have h3 : ∀ x : S ⧸ Ideal.span {ε},
        x ∈ (Ideal.span {Ideal.Quotient.mk (Ideal.span {ε}) T} • ⊤ :
          Submodule (S ⧸ Ideal.span {ε}) (S ⧸ Ideal.span {ε})) ↔
        x ∈ (Ideal.span {T} • ⊤ : Submodule S (S ⧸ Ideal.span {ε})) := by
      intro x
      rw [coneRankChi_mem_smul_top, coneRankChi_mem_smul_top]
      refine exists_congr fun y => ?_
      rw [smul_eq_mul, Algebra.smul_def, Ideal.Quotient.algebraMap_eq]
    let e1 := coneRankQuotEquiv _ _ h1
    let e3 := coneRankQuotEquiv _ _ h3
    letI := coneRankModule _ φ₁
      ((S ⧸ Ideal.span {ε}) ⧸ (Ideal.span {T} • ⊤ : Submodule S (S ⧸ Ideal.span {ε})))
      (coneRankChi_quot_killed T (Ideal.span {ε}) (S ⧸ Ideal.span {ε}) (coneRankQuot_killed ε))
    rw [coneRankRk, ← finiteAlgebraRank_genericRank_eq_finrank]
    refine logBasicMu_genericRank_congr (RingHom.id _) Function.bijective_id
      ((e1.trans g).trans e3) ?_
    intro r m
    obtain ⟨r₀, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨s, hs1, hs2⟩ := hlift r₀
    rw [RingHom.id_apply, coneRankModule_smul _ φ₁ _ _ hs2]
    induction m using Submodule.Quotient.induction_on with
    | H x =>
      have step1 : e1 (Ideal.Quotient.mk (Ideal.span {ε'}) r₀ • Submodule.Quotient.mk x) =
          Ideal.Quotient.mk (Ideal.span {T}) s • e1 (Submodule.Quotient.mk x) := by
        show Submodule.Quotient.mk (ρ r₀ * x) =
          Submodule.Quotient.mk (Ideal.Quotient.mk (Ideal.span {T}) s * x)
        rw [hs1]
      show e3 (g (e1 _)) = s • e3 (g (e1 (Submodule.Quotient.mk x)))
      rw [step1, hg]
      obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ (g (e1 (Submodule.Quotient.mk x)))
      rw [← hz]
      show Submodule.Quotient.mk (p := (Ideal.span {T} • ⊤ : Submodule S (S ⧸ Ideal.span {ε})))
          (Ideal.Quotient.mk (Ideal.span {ε}) s * z) =
        s • Submodule.Quotient.mk (p := (Ideal.span {T} • ⊤ : Submodule S (S ⧸ Ideal.span {ε}))) z
      rw [← Submodule.Quotient.mk_smul]
      rfl
  rw [hTors, hQuot] at RF
  exact RF

end ConeRankFinRank

section ConeRankMain

universe u v w x

variable {S : Type u} [CommRing S] [IsNoetherianRing S] (T ε : S) {V : Type v} [CommRing V]
  (Λ : S →+* V) {RR : Type w} [CommRing RR] [IsDomain RR] [IsNoetherianRing RR]
  (ρ : RR →+* S ⧸ Ideal.span {T}) (ε' : RR) (hρε : ρ ε' = Ideal.Quotient.mk _ ε)

def coneRankPibar (hε0 : Λ ε = 0) :
    S ⧸ (Ideal.span {T} ⊔ Ideal.span {ε}) →+* V ⧸ Ideal.span {Λ T} :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp Λ) (by
    intro z hz
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 hz
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hp
    obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.1 hq
    simp only [RingHom.comp_apply, map_add, map_mul, hε0, mul_zero, map_zero, add_zero,
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)])

theorem coneRankPibar_mk (hε0 : Λ ε = 0) (s : S) :
    coneRankPibar T ε Λ hε0 (Ideal.Quotient.mk _ s) = Ideal.Quotient.mk _ (Λ s) :=
  rfl

theorem coneRankPibar_phi_mk (hε0 : Λ ε = 0) (r₀ : RR) (s : S)
    (hs : ρ r₀ = Ideal.Quotient.mk _ s) :
    coneRankPibar T ε Λ hε0 (coneRankPhi T ε ρ ε' hρε (Ideal.Quotient.mk _ r₀)) =
      Ideal.Quotient.mk _ (Λ s) := by
  rw [coneRankPhi_mk, hs, Ideal.Quotient.factor_mk, coneRankPibar_mk]

include hρε in

theorem coneRank_main (hT : T ∈ nonZeroDivisors S) (hε : ε ∈ nonZeroDivisors S)
    (hρ : ρ.Finite) (hne : ε' ≠ 0) [(Ideal.span {ε'}).IsPrime] (hΛ : Function.Surjective Λ)
    (hε0 : Λ ε = 0) (hker : ∀ b, Λ b = 0 ↔ ∃ k : ℕ, T ^ k * b ∈ Ideal.span {ε})
    {P₀ : Type x} [CommRing P₀] [IsDomain P₀] (ψ₀ : P₀ →+* V ⧸ Ideal.span {Λ T})
    (Φ : P₀ →+* RR ⧸ Ideal.span {ε'}) (hΦ : Function.Bijective Φ)
    (hcomp : ∀ r, coneRankPibar T ε Λ hε0 (coneRankPhi T ε ρ ε' hρε (Φ r)) = ψ₀ r) :
    (letI := ρ.toModule; genericRank RR (S ⧸ Ideal.span {T})) =
      (letI := ψ₀.toModule; genericRank P₀ (V ⧸ Ideal.span {Λ T})) := by
  have RF := coneRank_rankFormula T ε ρ ε' hρε hT hε hρ hne
  have SQ := coneRank_seq T ε Λ hΛ hker (coneRankPhi T ε ρ ε' hρε)
    (coneRankPhi_finite T ε ρ ε' hρε hρ) (hε := hε0)
  have GR : (letI := ψ₀.toModule; genericRank P₀ (V ⧸ Ideal.span {Λ T})) =
      coneRankRk _ (coneRankPhi T ε ρ ε' hρε) (ConeRankGrM T Λ) (coneRankGrM_killed T ε Λ hε0) := by
    letI := ψ₀.toModule
    letI := coneRankModule _ (coneRankPhi T ε ρ ε' hρε) (ConeRankGrM T Λ)
      (coneRankGrM_killed T ε Λ hε0)
    rw [coneRankRk, ← finiteAlgebraRank_genericRank_eq_finrank]
    refine logBasicMu_genericRank_congr Φ hΦ
      ((AddEquiv.refl (V ⧸ Ideal.span {Λ T}) : (V ⧸ Ideal.span {Λ T}) ≃+ ConeRankGrM T Λ)) ?_
    intro r m
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (coneRankPhi T ε ρ ε' hρε (Φ r))
    rw [coneRankModule_smul _ _ _ _ hs]
    show ψ₀ r * m = Ideal.Quotient.mk _ (Λ s) * m
    rw [← hcomp r, ← hs, coneRankPibar_mk]
  omega

end ConeRankMain

end Mixed

end LargeCharacteristic

end

noncomputable section

set_option linter.style.haveILetI false

set_option synthInstance.maxHeartbeats 400000

open IsLocalRing

namespace LargeCharacteristic

namespace Mixed

section ConeRankIso

universe u

variable {D : Type u} [CommRing D] {s m a : ℕ} (x : Fin m → D) (Y : Fin a → D) (e : Fin s → D)
  (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ) (j₀ : Fin s)

def coneRankEps : MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE) :=
  if h : 0 < nE j₀ then MvPolynomial.X (Sum.inr ⟨j₀, h⟩)
  else MvPolynomial.C (Ideal.Quotient.mk _ (e j₀))

def coneRankVarOf : ConeRankIY nE j₀ a → LogConeVar a nE :=
  Sum.elim Sum.inl fun k => Sum.inr ⟨k.1.1, k.2⟩

variable [IsReduced D] [IsNoetherianRing D] (hN : 0 < N) (hnY : ∀ j, 0 < nY j)
  (hmem : ∀ i, x i ∈ valuativeLevel (Fin.append Y e)
    (Fin.append (fun j => (nY j : ℝ)) fun j => (nE j : ℝ)) N)
  (hker : logConeKer x Y e N nY nE =
    Ideal.span (Set.range x ∪ Set.range Y ∪ {z | ∃ j, 0 < nE j ∧ z = e j}))

include hker in
theorem coneRank_mkA_eq_zero {d : D}
    (hd : d ∈ Ideal.span (Set.range x ∪ Set.range Y ∪ {z | ∃ j, 0 < nE j ∧ z = e j})) :
    Ideal.Quotient.mk (RingHom.ker (algebraMap D (logGr x Y e N nY nE))) d = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem]
  change d ∈ logConeKer x Y e N nY nE
  rw [hker]
  exact hd

include hker in
theorem coneRankBeta_aux (z : D) (hz : z ∈ Ideal.span {e j₀}) :
    ((Ideal.Quotient.mk (Ideal.span {coneRankEps x Y e N nY nE j₀})).comp
      (MvPolynomial.C.comp (Ideal.Quotient.mk _))) z = 0 := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hz
  simp only [RingHom.comp_apply, map_mul]
  by_cases h : 0 < nE j₀
  · rw [coneRank_mkA_eq_zero x Y e N nY nE hker (Ideal.subset_span (Or.inr ⟨j₀, h, rfl⟩)),
      map_zero, map_zero, mul_zero]
  · have : MvPolynomial.C (Ideal.Quotient.mk (RingHom.ker (algebraMap D (logGr x Y e N nY nE)))
        (e j₀)) = coneRankEps x Y e N nY nE j₀ := by
      rw [coneRankEps, dif_neg h]
    rw [this, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), mul_zero]

def coneRankBeta : D ⧸ Ideal.span {e j₀} →+*
    MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE) ⧸
      Ideal.span {coneRankEps x Y e N nY nE j₀} :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp (MvPolynomial.C.comp (Ideal.Quotient.mk _)))
    (coneRankBeta_aux x Y e N nY nE j₀ hker)

theorem coneRankBeta_mk (d : D) : coneRankBeta x Y e N nY nE j₀ hker (Ideal.Quotient.mk _ d) =
    Ideal.Quotient.mk _ (MvPolynomial.C (Ideal.Quotient.mk _ d)) :=
  rfl

include hker in
theorem coneRankAlpha_aux (z : D ⧸ Ideal.span {e j₀})
    (hz : z ∈ (coneRankBarData e nE j₀ x Y N nY hN hnY hmem).P) :
    coneRankBeta x Y e N nY nE j₀ hker z = 0 := by
  classical
  have hle : (coneRankBarData e nE j₀ x Y N nY hN hnY hmem).P ≤
      RingHom.ker (coneRankBeta x Y e N nY nE j₀ hker) := by
    rw [ConeRankData.P, Ideal.span_le]
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · rw [SetLike.mem_coe, RingHom.mem_ker]
      show coneRankBeta x Y e N nY nE j₀ hker (Ideal.Quotient.mk _ (x i)) = 0
      rw [coneRankBeta_mk, coneRank_mkA_eq_zero x Y e N nY nE hker
        (Ideal.subset_span (Or.inl (Or.inl ⟨i, rfl⟩))), map_zero, map_zero]
    · rw [SetLike.mem_coe, RingHom.mem_ker]
      show coneRankBeta x Y e N nY nE j₀ hker (coneRankYb e nE j₀ Y i) = 0
      rw [← (coneRankEY nE j₀ a).symm_apply_apply i, coneRankYb_symm, coneRankBeta_mk]
      rcases coneRankEY nE j₀ a i with j | k
      · rw [show coneRankYv e nE j₀ Y (Sum.inl j) = Y j from rfl, coneRank_mkA_eq_zero x Y e N nY nE
          hker (Ideal.subset_span (Or.inl (Or.inr ⟨j, rfl⟩))), map_zero, map_zero]
      · rw [show coneRankYv e nE j₀ Y (Sum.inr k) = e k.1.1 from rfl, coneRank_mkA_eq_zero x Y e N
          nY nE hker (Ideal.subset_span (Or.inr ⟨k.1.1, k.2, rfl⟩)), map_zero, map_zero]
  exact hle hz

def coneRankAlpha : (coneRankBarData e nE j₀ x Y N nY hN hnY hmem).A →+*
    MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE) ⧸
      Ideal.span {coneRankEps x Y e N nY nE j₀} :=
  Ideal.Quotient.lift _ (coneRankBeta x Y e N nY nE j₀ hker)
    (coneRankAlpha_aux x Y e N nY nE j₀ hN hnY hmem hker)

def coneRankPhiIso : (coneRankBarData e nE j₀ x Y N nY hN hnY hmem).polyRing →+*
    MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE) ⧸
      Ideal.span {coneRankEps x Y e N nY nE j₀} :=
  MvPolynomial.eval₂Hom (coneRankAlpha x Y e N nY nE j₀ hN hnY hmem hker)
    fun i => Ideal.Quotient.mk _ (MvPolynomial.X (coneRankVarOf nE j₀ (coneRankEY nE j₀ a i)))

end ConeRankIso

section ConeRankIsoInv

universe u

variable {D : Type u} [CommRing D] {s m a : ℕ} (x : Fin m → D) (Y : Fin a → D) (e : Fin s → D)
  (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ) (j₀ : Fin s)
  [IsReduced D] [IsNoetherianRing D] (hN : 0 < N) (hnY : ∀ j, 0 < nY j)
  (hmem : ∀ i, x i ∈ valuativeLevel (Fin.append Y e)
    (Fin.append (fun j => (nY j : ℝ)) fun j => (nE j : ℝ)) N)
  (hker : logConeKer x Y e N nY nE =
    Ideal.span (Set.range x ∪ Set.range Y ∪ {z | ∃ j, 0 < nE j ∧ z = e j}))

include hker in
theorem coneRankGamma_aux (d : D) (hd : d ∈ RingHom.ker (algebraMap D (logGr x Y e N nY nE))) :
    ((Ideal.Quotient.mk (coneRankBarData e nE j₀ x Y N nY hN hnY hmem).P).comp
      (Ideal.Quotient.mk (Ideal.span {e j₀}))) d = 0 := by
  rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem, coneRankBarData_P]
  apply Ideal.mem_map_of_mem
  change d ∈ logConeKer x Y e N nY nE at hd
  rw [hker] at hd
  refine (Ideal.span_mono ?_) hd
  rintro z ((h | h) | ⟨j, hj, rfl⟩)
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr ⟨j, Or.inl hj, rfl⟩

def coneRankGamma : logConeBase x Y e N nY nE →+*
    (coneRankBarData e nE j₀ x Y N nY hN hnY hmem).A :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp (Ideal.Quotient.mk _))
    (coneRankGamma_aux x Y e N nY nE j₀ hN hnY hmem hker)

def coneRankIdx (v : ConeRankIY nE j₀ a) : Fin (coneRankBarData e nE j₀ x Y N nY hN hnY hmem).e :=
  (coneRankEY nE j₀ a).symm v

def coneRankVarBack : LogConeVar a nE → (coneRankBarData e nE j₀ x Y N nY hN hnY hmem).polyRing
  | Sum.inl j => MvPolynomial.X (coneRankIdx x Y e N nY nE j₀ hN hnY hmem (Sum.inl j))
  | Sum.inr k => if h : k.1 = j₀ then 0
      else MvPolynomial.X (coneRankIdx x Y e N nY nE j₀ hN hnY hmem (Sum.inr ⟨⟨k.1, h⟩, k.2⟩))

include hker in
theorem coneRankPsi_aux (z : MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE))
    (hz : z ∈ Ideal.span {coneRankEps x Y e N nY nE j₀}) :
    MvPolynomial.eval₂Hom (MvPolynomial.C.comp (coneRankGamma x Y e N nY nE j₀ hN hnY hmem hker))
      (coneRankVarBack x Y e N nY nE j₀ hN hnY hmem) z = 0 := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hz
  rw [map_mul]
  suffices h : MvPolynomial.eval₂Hom (MvPolynomial.C.comp (coneRankGamma x Y e N nY nE j₀ hN hnY
      hmem hker)) (coneRankVarBack x Y e N nY nE j₀ hN hnY hmem) (coneRankEps x Y e N nY nE j₀) = 0 by
    rw [h, mul_zero]
  unfold coneRankEps
  split_ifs with h
  · rw [MvPolynomial.eval₂Hom_X']
    simp [coneRankVarBack]
  · rw [MvPolynomial.eval₂Hom_C, RingHom.comp_apply]
    have : coneRankGamma x Y e N nY nE j₀ hN hnY hmem hker (Ideal.Quotient.mk _ (e j₀)) = 0 := by
      show Ideal.Quotient.mk _ (Ideal.Quotient.mk (Ideal.span {e j₀}) (e j₀)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), map_zero]
    rw [this, map_zero]

def coneRankPsiIso : MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE) ⧸
    Ideal.span {coneRankEps x Y e N nY nE j₀} →+*
      (coneRankBarData e nE j₀ x Y N nY hN hnY hmem).polyRing :=
  Ideal.Quotient.lift _ (MvPolynomial.eval₂Hom
    (MvPolynomial.C.comp (coneRankGamma x Y e N nY nE j₀ hN hnY hmem hker))
    (coneRankVarBack x Y e N nY nE j₀ hN hnY hmem))
    (coneRankPsi_aux x Y e N nY nE j₀ hN hnY hmem hker)

theorem coneRankPhiIso_X (v : ConeRankIY nE j₀ a) :
    coneRankPhiIso x Y e N nY nE j₀ hN hnY hmem hker
      (MvPolynomial.X (coneRankIdx x Y e N nY nE j₀ hN hnY hmem v)) =
      Ideal.Quotient.mk _ (MvPolynomial.X (coneRankVarOf nE j₀ v)) := by
  rw [coneRankPhiIso, MvPolynomial.eval₂Hom_X']
  simp only [coneRankIdx, Equiv.apply_symm_apply]

theorem coneRankPhiIso_bijective :
    Function.Bijective (coneRankPhiIso x Y e N nY nE j₀ hN hnY hmem hker) := by
  classical
  have h1 : (coneRankPsiIso x Y e N nY nE j₀ hN hnY hmem hker).comp
      (coneRankPhiIso x Y e N nY nE j₀ hN hnY hmem hker) = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro c
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective c
      obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective b
      simp only [RingHom.comp_apply, RingHom.id_apply, coneRankPhiIso, coneRankPsiIso,
        coneRankAlpha, coneRankBeta, coneRankGamma, MvPolynomial.eval₂Hom_C,
        Ideal.Quotient.lift_mk]
    · intro i
      obtain ⟨v, rfl⟩ := (coneRankEY nE j₀ a).symm.surjective i
      have hv := coneRankPhiIso_X x Y e N nY nE j₀ hN hnY hmem hker v
      simp only [coneRankIdx] at hv
      rw [RingHom.comp_apply, hv, RingHom.id_apply, coneRankPsiIso, Ideal.Quotient.lift_mk,
        MvPolynomial.eval₂Hom_X']
      rcases v with j | k
      · rfl
      · have hk : k.1.1 ≠ j₀ := k.1.2
        simp only [coneRankVarOf, Sum.elim_inr, coneRankVarBack, dif_neg hk]
        rfl
  have h2 : (coneRankPhiIso x Y e N nY nE j₀ hN hnY hmem hker).comp
      (coneRankPsiIso x Y e N nY nE j₀ hN hnY hmem hker) = RingHom.id _ := by
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro c
      obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective c
      simp only [RingHom.comp_apply, RingHom.id_apply, coneRankPhiIso, coneRankPsiIso,
        coneRankAlpha, coneRankBeta, coneRankGamma, MvPolynomial.eval₂Hom_C,
        Ideal.Quotient.lift_mk]
    · intro v
      simp only [RingHom.comp_apply, RingHom.id_apply, coneRankPsiIso, Ideal.Quotient.lift_mk,
        MvPolynomial.eval₂Hom_X']
      rcases v with j | ⟨k, hk⟩
      · simp only [coneRankVarBack]
        rw [coneRankPhiIso_X]
        rfl
      · by_cases hkj : k = j₀
        · simp only [coneRankVarBack, dif_pos hkj, map_zero]
          symm
          rw [Ideal.Quotient.eq_zero_iff_mem]
          subst hkj
          have : coneRankEps x Y e N nY nE k = MvPolynomial.X (Sum.inr ⟨k, hk⟩) := by
            rw [coneRankEps, dif_pos hk]
          rw [← this]
          exact Ideal.mem_span_singleton_self _
        · simp only [coneRankVarBack, dif_neg hkj]
          rw [coneRankPhiIso_X]
          rfl
  refine Function.bijective_iff_has_inverse.2 ⟨coneRankPsiIso x Y e N nY nE j₀ hN hnY hmem hker,
    fun r => ?_, fun r => ?_⟩
  · exact congrArg (fun g => g r) h1
  · exact congrArg (fun g => g r) h2

end ConeRankIsoInv

section ConeRankBB

universe u

variable {D : Type u} [CommRing D] {s m a : ℕ} (x : Fin m → D) (Y : Fin a → D) (e : Fin s → D)
  (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ) (j₀ : Fin s)

theorem coneRankLamB_E : coneRankLamB x Y e N nY nE j₀ (logVertexE x Y e N nY nE j₀) = 0 :=
  Subtype.ext (coneRankLam_E x Y e N nY nE j₀)

theorem coneRankLamB_T : coneRankLamB x Y e N nY nE j₀ (logVertexT x Y e N nY nE) =
    vertexT (fun i => Ideal.Quotient.mk (Ideal.span {e j₀}) (x i)) (coneRankYb e nE j₀ Y) N
      (coneRankNb nE j₀ nY) :=
  Subtype.ext (coneRankLam_tau e j₀)

theorem coneRankLamB_eq_zero_iff (b : logVertexAlgebra x Y e N nY nE) :
    coneRankLamB x Y e N nY nE j₀ b = 0 ↔ ∃ k : ℕ, logVertexT x Y e N nY nE ^ k * b ∈
      Ideal.span {logVertexE x Y e N nY nE j₀} := by
  rw [← coneRankLam_eq_zero_iff]
  exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

theorem coneRank_isNoetherianRing_BB [IsNoetherianRing D] :
    IsNoetherianRing (logVertexAlgebra x Y e N nY nE) := by
  have hfin : ({(Laurent.tau 0 : Laurent D 1)} ∪
      Set.range (fun i => Laurent.monomial (fun _ => -(N : ℤ)) (x i)) ∪
      Set.range (fun j => Laurent.monomial (fun _ => -(nY j : ℤ)) (Y j)) ∪
      Set.range (fun j => Laurent.monomial (fun _ => -(nE j : ℤ)) (e j))).Finite :=
    (((Set.finite_singleton _).union (Set.finite_range _)).union (Set.finite_range _)).union
      (Set.finite_range _)
  have : Algebra.FiniteType D (logVertexAlgebra x Y e N nY nE) :=
    ⟨(Subalgebra.fg_top _).2 ⟨hfin.toFinset, by rw [Set.Finite.coe_toFinset]; rfl⟩⟩
  exact Algebra.FiniteType.isNoetherianRing D _

theorem coneRank_T_mem_nonZeroDivisors :
    logVertexT x Y e N nY nE ∈ nonZeroDivisors (logVertexAlgebra x Y e N nY nE) := by
  rw [mem_nonZeroDivisors_iff_right]
  intro z hz
  apply Subtype.ext
  have h := congrArg (fun w : logVertexAlgebra x Y e N nY nE =>
    Laurent.monomial (fun _ => -((1 : ℕ) : ℤ)) (1 : D) * (w : Laurent D 1)) hz
  simp only [Subalgebra.coe_mul, ZeroMemClass.coe_zero, mul_zero] at h
  rw [mul_comm (z : Laurent D 1), ← mul_assoc] at h
  have h1 := coneRank_tau_pow_cancel (R := D) 1
  rw [pow_one] at h1
  change Laurent.monomial (fun _ => -((1 : ℕ) : ℤ)) (1 : D) * Laurent.tau 0 * (z : Laurent D 1) = 0 at h
  rw [h1, one_mul] at h
  exact h

theorem coneRank_E_mem_nonZeroDivisors (he : e j₀ ∈ nonZeroDivisors D) :
    logVertexE x Y e N nY nE j₀ ∈ nonZeroDivisors (logVertexAlgebra x Y e N nY nE) := by
  rw [mem_nonZeroDivisors_iff_right]
  intro z hz
  apply Subtype.ext
  have h := congrArg (fun w : logVertexAlgebra x Y e N nY nE =>
    (w : Laurent D 1) * Laurent.monomial (fun _ => (nE j₀ : ℤ)) (1 : D)) hz
  simp only [Subalgebra.coe_mul, ZeroMemClass.coe_zero, zero_mul] at h
  rw [mul_assoc] at h
  have h1 : ((logVertexE x Y e N nY nE j₀ : logVertexAlgebra x Y e N nY nE) : Laurent D 1) *
      Laurent.monomial (fun _ => (nE j₀ : ℤ)) (1 : D) = algebraMap D (Laurent D 1) (e j₀) := by
    change Laurent.monomial _ (e j₀) * _ = _
    rw [genericRankVertex_monomial_mul, mul_one, genericRankVertex_algebraMap]
    congr 1
    funext i
    simp
  rw [h1, mul_comm, ← Algebra.smul_def] at h
  ext l
  have h2 := congrArg (fun w : Laurent D 1 => w.coeff l) h
  simp only [AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_zero] at h2
  have := (mem_nonZeroDivisors_iff_right.1 he) _ (by rw [mul_comm]; exact h2)
  simpa using this

end ConeRankBB

section ConeRankFinal

universe u

variable {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ} {e : Fin s → D} {m a f : ℕ}
  {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D} {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ}

theorem coneRank_centre_map_eq (j₀ : Fin s) (hnE : ¬ 0 < nE j₀)
    (hker : logConeKer x Y e N nY nE =
      Ideal.span (Set.range x ∪ Set.range Y ∪ {z | ∃ j, 0 < nE j ∧ z = e j})) :
    (coneRankCentre e nE j₀ x Y).map
        (Ideal.Quotient.mk (RingHom.ker (algebraMap D (logGr x Y e N nY nE)))) =
      Ideal.span {Ideal.Quotient.mk (RingHom.ker (algebraMap D (logGr x Y e N nY nE))) (e j₀)} := by
  have h0 : ∀ d ∈ Set.range x ∪ Set.range Y ∪ {z | ∃ j, 0 < nE j ∧ z = e j},
      Ideal.Quotient.mk (RingHom.ker (algebraMap D (logGr x Y e N nY nE))) d = 0 := by
    intro d hd
    rw [Ideal.Quotient.eq_zero_iff_mem]
    change d ∈ logConeKer x Y e N nY nE
    rw [hker]
    exact Ideal.subset_span hd
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap, coneRankCentre, Ideal.span_le]
    rintro z ((h | h) | ⟨j, hj, rfl⟩)
    · rw [SetLike.mem_coe, Ideal.mem_comap, h0 z (Or.inl (Or.inl h))]
      exact zero_mem _
    · rw [SetLike.mem_coe, Ideal.mem_comap, h0 z (Or.inl (Or.inr h))]
      exact zero_mem _
    · rw [SetLike.mem_coe, Ideal.mem_comap]
      rcases hj with hj | rfl
      · rw [h0 _ (Or.inr ⟨j, hj, rfl⟩)]
        exact zero_mem _
      · exact Ideal.mem_span_singleton_self _
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Or.inr ⟨j₀, Or.inr rfl, rfl⟩))

end ConeRankFinal

section ConeRankHelpers

universe u

variable {D : Type u} [CommRing D] {s m a : ℕ} (x : Fin m → D) (Y : Fin a → D) (e : Fin s → D)
  (N : ℕ) (nY : Fin a → ℕ) (nE : Fin s → ℕ)

theorem coneRank_logConeMap_C (d : D) :
    logConeMap x Y e N nY nE (MvPolynomial.C (Ideal.Quotient.mk _ d)) =
      Ideal.Quotient.mk _ (algebraMap D (logVertexAlgebra x Y e N nY nE) d) := by
  rw [logConeMap, MvPolynomial.eval₂Hom_C, RingHom.kerLift_mk, Ideal.Quotient.mk_algebraMap]

theorem coneRank_logConeMap_X (v : LogConeVar a nE) :
    logConeMap x Y e N nY nE (MvPolynomial.X v) = logConeGen x Y e N nY nE v := by
  rw [logConeMap, MvPolynomial.eval₂Hom_X']

theorem coneRankData_grMap_C {B : Type u} [CommRing B] (Dd : ConeRankData B) (b : B) :
    Dd.grMap (MvPolynomial.C (Ideal.Quotient.mk _ b)) =
      Ideal.Quotient.mk _ (algebraMap B Dd.rees b) := by
  rw [ConeRankData.grMap, MvPolynomial.eval₂Hom_C, ConeRankData.grMapA, Ideal.Quotient.lift_mk]
  rfl

theorem coneRankData_grMap_X {B : Type u} [CommRing B] (Dd : ConeRankData B) (i : Fin Dd.e) :
    Dd.grMap (MvPolynomial.X i) = Ideal.Quotient.mk _ (vertexY Dd.x Dd.Y Dd.N Dd.n i) := by
  rw [ConeRankData.grMap, MvPolynomial.eval₂Hom_X']

end ConeRankHelpers

section ConeRankTheorem

universe u

variable {D : Type u} [CommRing D] [IsLocalRing D] {s : ℕ} {e : Fin s → D} {m a f : ℕ}
  {x : Fin m → D} {Y : Fin a → D} {u : Fin f → D} {N : ℕ} {nY : Fin a → ℕ} {nE : Fin s → ℕ}

set_option maxHeartbeats 1000000 in

theorem coneRank_rank_of_index {p₀ N₀ : ℕ} (hD : IsLogGerm D e p₀ N₀)
    (hspan : Ideal.span (Set.range x ∪ Set.range Y ∪ Set.range u ∪ Set.range e) = maximalIdeal D)
    (hdim : ringKrullDim D = ((a + f + s : ℕ) : WithBot ℕ∞))
    (hred : ∃ M : ℕ, (maximalIdeal D).map (logStratumMk D e) ^ (M + 1) =
      Ideal.span (Set.range (fun j => logStratumMk D e (Y j)) ∪
        Set.range (fun k => logStratumMk D e (u k))) *
        (maximalIdeal D).map (logStratumMk D e) ^ M)
    (hN : 0 < N) (hnY : ∀ j, 0 < nY j)
    (hmem : ∀ i, x i ∈ valuativeLevel (Fin.append Y e)
      (Fin.append (fun j => (nY j : ℝ)) fun j => (nE j : ℝ)) N) (j₀ : Fin s)
    (hker : logConeKer x Y e N nY nE =
      Ideal.span (Set.range x ∪ Set.range Y ∪ {z | ∃ j, 0 < nE j ∧ z = e j}))
    (hP : (coneRankCentre e nE j₀ x Y).IsPrime)
    (hnot : nE j₀ = 0 → e j₀ ∉ logConeKer x Y e N nY nE)
    (hfin : (logConeMap x Y e N nY nE).Finite) [IsDomain (logConeBase x Y e N nY nE)] :
    (letI := (logConeMap x Y e N nY nE).toModule;
      genericRank (MvPolynomial (LogConeVar a nE) (logConeBase x Y e N nY nE))
        (logGr x Y e N nY nE)) = logMu D e := by
  classical
  haveI := hD.isNoetherianRing
  haveI := hD.isReduced
  haveI := coneRank_isNoetherianRing_BB x Y e N nY nE
  haveI := coneRankBarData_isPrime e nE j₀ x Y N nY hN hnY hmem hP
  have hρε : logConeMap x Y e N nY nE (coneRankEps x Y e N nY nE j₀) =
      Ideal.Quotient.mk _ (logVertexE x Y e N nY nE j₀) := by
    unfold coneRankEps
    split_ifs with h
    · rw [logConeMap, MvPolynomial.eval₂Hom_X']
      rfl
    · rw [logConeMap, MvPolynomial.eval₂Hom_C, RingHom.kerLift_mk, ← Ideal.Quotient.mk_algebraMap]
      congr 1
      apply Subtype.ext
      show algebraMap D (Laurent D 1) (e j₀) = Laurent.monomial _ (e j₀)
      have h0 : nE j₀ = 0 := by omega
      rw [genericRankVertex_algebraMap]
      congr 1
      funext i
      simp [h0]
  have hne : coneRankEps x Y e N nY nE j₀ ≠ 0 := by
    unfold coneRankEps
    split_ifs with h
    · exact MvPolynomial.X_ne_zero _
    · rw [Ne, MvPolynomial.C_eq_zero, Ideal.Quotient.eq_zero_iff_mem]
      exact hnot (by omega)
  haveI hprime : (Ideal.span {coneRankEps x Y e N nY nE j₀}).IsPrime := by
    unfold coneRankEps
    split_ifs with h
    · exact (Ideal.span_singleton_prime (MvPolynomial.X_ne_zero _)).2 MvPolynomial.X_prime
    · set A := logConeBase x Y e N nY nE
      set c : A := Ideal.Quotient.mk _ (e j₀)
      have hpc : (Ideal.span {c}).IsPrime := by
        rw [← coneRank_centre_map_eq j₀ h hker]
        refine Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective ?_
        rw [Ideal.mk_ker]
        change logConeKer x Y e N nY nE ≤ _
        rw [hker, coneRankCentre]
        refine Ideal.span_mono ?_
        rintro z ((h1 | h1) | ⟨j, hj, rfl⟩)
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr h1)
        · exact Or.inr ⟨j, Or.inl hj, rfl⟩
      have hk : Ideal.span {MvPolynomial.C c} = RingHom.ker
          (MvPolynomial.map (σ := LogConeVar a nE) (Ideal.Quotient.mk (Ideal.span {c}))) := by
        rw [MvPolynomial.ker_map, Ideal.mk_ker, Ideal.map_span, Set.image_singleton]
      rw [hk]
      exact RingHom.ker_isPrime _
  set ε' := coneRankEps x Y e N nY nE j₀ with hε'
  set Cd := coneRankBarData e nE j₀ x Y N nY hN hnY hmem with hCd
  let Λ : logVertexAlgebra x Y e N nY nE →+* Cd.rees := coneRankLamB x Y e N nY nE j₀
  have hΛcoe : ∀ b, ((Λ b : Cd.rees) : Laurent (D ⧸ Ideal.span {e j₀}) 1) =
      coneRankLam e j₀ (b : Laurent D 1) := fun b => rfl
  have hε0 : Λ (logVertexE x Y e N nY nE j₀) = 0 := coneRankLamB_E x Y e N nY nE j₀
  have hΛs : Function.Surjective Λ := coneRankLamB_surjective x Y e N nY nE j₀
  have hΛk : ∀ b, Λ b = 0 ↔ ∃ k : ℕ, logVertexT x Y e N nY nE ^ k * b ∈
      Ideal.span {logVertexE x Y e N nY nE j₀} := coneRankLamB_eq_zero_iff x Y e N nY nE j₀
  have hspanT : Ideal.span {vertexT Cd.x Cd.Y Cd.N Cd.n} =
      Ideal.span {Λ (logVertexT x Y e N nY nE)} := by
    congr 2
    exact (coneRankLamB_T x Y e N nY nE j₀).symm
  let ψ₀ : Cd.polyRing →+* Cd.rees ⧸ Ideal.span {Λ (logVertexT x Y e N nY nE)} :=
    (Ideal.quotEquivOfEq hspanT).toRingHom.comp Cd.grMap
  have hψ₀ : ∀ r, ψ₀ r = Ideal.quotEquivOfEq hspanT (Cd.grMap r) := fun r => rfl
  have hcomp : ∀ r, coneRankPibar _ _ Λ hε0 (coneRankPhi _ _ _ ε' hρε
      (coneRankPhiIso x Y e N nY nE j₀ hN hnY hmem hker r)) = ψ₀ r := by
    suffices h : (coneRankPibar _ _ Λ hε0).comp ((coneRankPhi _ _ _ ε' hρε).comp
        (coneRankPhiIso x Y e N nY nE j₀ hN hnY hmem hker)) = ψ₀ by
      intro r
      exact congrArg (fun g => g r) h
    apply MvPolynomial.ringHom_ext
    · intro c
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective c
      obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective b
      have e1 : coneRankPhiIso x Y e N nY nE j₀ hN hnY hmem hker
          (MvPolynomial.C (Ideal.Quotient.mk _ (Ideal.Quotient.mk _ d))) =
          Ideal.Quotient.mk _ (MvPolynomial.C (Ideal.Quotient.mk _ d)) := by
        simp only [coneRankPhiIso, MvPolynomial.eval₂Hom_C, coneRankAlpha, coneRankBeta,
          Ideal.Quotient.lift_mk, RingHom.comp_apply]
      rw [RingHom.comp_apply, RingHom.comp_apply, e1,
        coneRankPibar_phi_mk _ _ _ _ _ hρε hε0 _ _ (coneRank_logConeMap_C x Y e N nY nE d),
        hψ₀, coneRankData_grMap_C, Ideal.quotEquivOfEq_mk]
      congr 1
      apply Subtype.ext
      rw [hΛcoe]
      exact coneRankLam_algebraMap e j₀ d
    · intro i
      obtain ⟨v, rfl⟩ : ∃ v, coneRankIdx x Y e N nY nE j₀ hN hnY hmem v = i :=
        (coneRankEY nE j₀ a).symm.surjective i
      have hv := coneRankPhiIso_X x Y e N nY nE j₀ hN hnY hmem hker v
      rw [RingHom.comp_apply, RingHom.comp_apply, hv, hψ₀, coneRankData_grMap_X,
        Ideal.quotEquivOfEq_mk]
      rcases v with j | k
      · rw [coneRankPibar_phi_mk _ _ _ _ _ hρε hε0 _ (logVertexY x Y e N nY nE j)
          (coneRank_logConeMap_X x Y e N nY nE _)]
        congr 1
        apply Subtype.ext
        rw [hΛcoe]
        calc coneRankLam e j₀ ((logVertexY x Y e N nY nE j : logVertexAlgebra x Y e N nY nE) :
              Laurent D 1)
            = coneRankLam e j₀ (Laurent.monomial (fun _ => -(nY j : ℤ)) (Y j)) := rfl
          _ = Laurent.monomial (fun _ => -(nY j : ℤ))
              (Ideal.Quotient.mk (Ideal.span {e j₀}) (Y j)) := coneRankLam_monomial e j₀ _ _
          _ = Laurent.monomial (fun _ => -((coneRankNb nE j₀ nY
                ((coneRankEY nE j₀ a).symm (Sum.inl j)) : ℕ) : ℤ))
              (coneRankYb e nE j₀ Y ((coneRankEY nE j₀ a).symm (Sum.inl j))) := by
            rw [coneRankYb_symm, coneRankNb_symm]
            rfl
          _ = _ := rfl
      · rw [coneRankPibar_phi_mk _ _ _ _ _ hρε hε0 _ (logVertexE x Y e N nY nE k.1.1)
          (coneRank_logConeMap_X x Y e N nY nE _)]
        congr 1
        apply Subtype.ext
        rw [hΛcoe]
        calc coneRankLam e j₀ ((logVertexE x Y e N nY nE k.1.1 : logVertexAlgebra x Y e N nY nE) :
              Laurent D 1)
            = coneRankLam e j₀ (Laurent.monomial (fun _ => -(nE k.1.1 : ℤ)) (e k.1.1)) := rfl
          _ = Laurent.monomial (fun _ => -(nE k.1.1 : ℤ))
              (Ideal.Quotient.mk (Ideal.span {e j₀}) (e k.1.1)) := coneRankLam_monomial e j₀ _ _
          _ = Laurent.monomial (fun _ => -((coneRankNb nE j₀ nY
                ((coneRankEY nE j₀ a).symm (Sum.inr k)) : ℕ) : ℤ))
              (coneRankYb e nE j₀ Y ((coneRankEY nE j₀ a).symm (Sum.inr k))) := by
            rw [coneRankYb_symm, coneRankNb_symm]
            rfl
          _ = _ := rfl
  have key := coneRank_main (logVertexT x Y e N nY nE) (logVertexE x Y e N nY nE j₀)
    Λ (logConeMap x Y e N nY nE) ε' hρε
    (coneRank_T_mem_nonZeroDivisors x Y e N nY nE)
    (coneRank_E_mem_nonZeroDivisors x Y e N nY nE j₀ (logBasicMu_mem_nonZeroDivisors hD j₀))
    hfin hne hΛs hε0 hΛk ψ₀
    (coneRankPhiIso x Y e N nY nE j₀ hN hnY hmem hker)
    (coneRankPhiIso_bijective x Y e N nY nE j₀ hN hnY hmem hker) hcomp
  have hgr : (letI := ψ₀.toModule; genericRank Cd.polyRing
      (Cd.rees ⧸ Ideal.span {Λ (logVertexT x Y e N nY nE)})) = Cd.rank := by
    letI := ψ₀.toModule
    letI : Module Cd.polyRing Cd.gr := Cd.grAlgebra.toModule
    refine (logBasicMu_genericRank_congr (RingHom.id _) Function.bijective_id
      (Ideal.quotEquivOfEq hspanT).symm.toAddEquiv ?_).trans rfl
    intro r m
    change (Ideal.quotEquivOfEq hspanT).symm (ψ₀ r * m) =
      Cd.grMap r * (Ideal.quotEquivOfEq hspanT).symm m
    rw [map_mul, hψ₀, RingEquiv.symm_apply_apply]
  rw [key, hgr]
  exact coneRankBarData_rank e nE j₀ hD x Y u N nY hN hnY hmem hspan hdim hred

end ConeRankTheorem

end Mixed

end LargeCharacteristic

end
