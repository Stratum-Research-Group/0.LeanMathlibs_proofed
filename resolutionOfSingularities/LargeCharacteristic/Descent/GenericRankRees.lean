import LargeCharacteristic.Descent.GenericProjection
import LargeCharacteristic.Foundations.WeightedReesRing
import LargeCharacteristic.Foundations.FiniteAlgebraDVR
import LargeCharacteristic.Descent.GenericRankFamily
import LargeCharacteristic.Descent.GenericRankVertex

noncomputable section

namespace LargeCharacteristic

namespace Descent

namespace GenericData

open IsLocalRing LaurentPolynomial
open scoped TensorProduct

def genericRankRees_degEquiv : ℤ ≃+ (Fin 1 → ℤ) where
  toFun k := fun _ => k
  invFun l := l 0
  left_inv _ := rfl
  right_inv l := funext fun i => by fin_cases i; rfl
  map_add' _ _ := rfl

universe u v w

variable {B : Type u} [CommRing B] (D : GenericData B)
  {O : Type v} [CommRing O] [Algebra B O]
  {κ : Type w} [Field κ] {f : ℕ} (ψ : MvPowerSeries (Fin D.e ⊕ Fin f) κ →+* O)

def genericRankRees_laurentMap : LaurentPolynomial (MvPowerSeries (Fin D.e ⊕ Fin f) κ) →+* Laurent O 1 :=
  (AddMonoidAlgebra.mapDomainRingEquiv O genericRankRees_degEquiv).toRingHom.comp
    (AddMonoidAlgebra.mapRingHom ℤ ψ)

theorem genericRankRees_laurentMap_coeff (p : LaurentPolynomial (MvPowerSeries (Fin D.e ⊕ Fin f) κ))
    (l : Fin 1 → ℤ) : (genericRankRees_laurentMap D ψ p).coeff l = ψ (p.coeff (l 0)) := by
  simp [genericRankRees_laurentMap, Finsupp.equivMapDomain_apply, genericRankRees_degEquiv]

theorem genericRankRees_laurentMap_single (k : ℤ) (a : MvPowerSeries (Fin D.e ⊕ Fin f) κ) :
    genericRankRees_laurentMap D ψ (AddMonoidAlgebra.single k a) =
      Laurent.monomial (fun _ => k) (ψ a) := by
  simp only [genericRankRees_laurentMap, RingHom.comp_apply, AddMonoidAlgebra.mapRingHom_single,
    RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, AddMonoidAlgebra.mapDomainRingEquiv_single]
  rfl

theorem genericRankRees_laurentMap_C (a : MvPowerSeries (Fin D.e ⊕ Fin f) κ) :
    genericRankRees_laurentMap D ψ (C a) = algebraMap O (Laurent O 1) (ψ a) := by
  rw [← single_eq_C, genericRankRees_laurentMap_single, genericRankVertex_algebraMap]
  rfl

theorem genericRankRees_laurentMap_T (k : ℤ) :
    genericRankRees_laurentMap D ψ (T k) = Laurent.monomial (fun _ => k) 1 := by
  rw [T, genericRankRees_laurentMap_single, map_one]

abbrev genericRankRees_E (O : Type v) [CommRing O] [Algebra B O] : Subalgebra O (Laurent O 1) :=
  vertexAlgebra (fun i => algebraMap B O (D.x i)) (fun j => algebraMap B O (D.Y j)) D.N D.n

structure FiniteProjection (D : GenericData B) (O : Type v) [CommRing O] [Algebra B O] (κ : Type w)
    [Field κ] (f : ℕ) where

  ψ : MvPowerSeries (Fin D.e ⊕ Fin f) κ →+* O
  injective : Function.Injective ψ
  finite : ψ.Finite
  map_X : ∀ j, ψ (MvPowerSeries.X (Sum.inl j)) = algebraMap B O (D.Y j)
  surjective : Function.Surjective (MvPolynomial.eval₂Hom ψ fun i => algebraMap B O (D.x i))

variable {D}

theorem genericRankRees_E_tau : (Laurent.tau 0 : Laurent O 1) ∈ genericRankRees_E D O :=
  Algebra.subset_adjoin (Set.mem_union_left _ (Set.mem_union_left _ rfl))

theorem genericRankRees_E_X (i : Fin D.m) :
    Laurent.monomial (fun _ => -(D.N : ℤ)) (algebraMap B O (D.x i)) ∈ genericRankRees_E D O :=
  Algebra.subset_adjoin (Set.mem_union_left _ (Set.mem_union_right _ ⟨i, rfl⟩))

theorem genericRankRees_E_Y (j : Fin D.e) :
    Laurent.monomial (fun _ => -(D.n j : ℤ)) (algebraMap B O (D.Y j)) ∈ genericRankRees_E D O :=
  Algebra.subset_adjoin (Set.mem_union_right _ ⟨j, rfl⟩)

namespace FiniteProjection

variable (Z : FiniteProjection D O κ f)

theorem laurentMap_mem' {r : LaurentPolynomial (MvPowerSeries (Fin D.e ⊕ Fin f) κ)}
    (hr : r ∈ weightedReesRing κ (Fin f) D.n) :
    genericRankRees_laurentMap D Z.ψ r ∈ genericRankRees_E D O := by
  induction hr using Algebra.adjoin_induction with
  | mem g hg =>
    rcases hg with hg | ⟨s, rfl⟩
    · rw [Set.mem_singleton_iff] at hg
      subst hg
      rw [genericRankRees_laurentMap_T]
      have : (Laurent.monomial (fun _ => ((1 : ℤ))) (1 : O)) = Laurent.tau 0 :=
        (genericRankVertex_tau_eq).symm
      rw [show ((1 : ℤ)) = 1 from rfl, this]
      exact genericRankRees_E_tau
    · rw [map_mul, genericRankRees_laurentMap_C, genericRankRees_laurentMap_T, Z.map_X,
        genericRankVertex_algebraMap, genericRankVertex_monomial_mul, zero_add, mul_one]
      exact genericRankRees_E_Y s
  | algebraMap w =>
    rw [← C_eq_algebraMap, genericRankRees_laurentMap_C]
    exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

theorem laurentMap_mem (r : weightedReesRing κ (Fin f) D.n) :
    genericRankRees_laurentMap D Z.ψ r ∈ genericRankRees_E D O :=
  Z.laurentMap_mem' r.2

def toE : weightedReesRing κ (Fin f) D.n →+* genericRankRees_E D O :=
  ((genericRankRees_laurentMap D Z.ψ).comp (weightedReesRing κ (Fin f) D.n).val.toRingHom).codRestrict
    _ Z.laurentMap_mem

theorem toE_coe (r : weightedReesRing κ (Fin f) D.n) :
    ((Z.toE r : genericRankRees_E D O) : Laurent O 1) = genericRankRees_laurentMap D Z.ψ r :=
  rfl

@[instance_reducible]
def algebraE : Algebra (weightedReesRing κ (Fin f) D.n) (genericRankRees_E D O) := Z.toE.toAlgebra

end FiniteProjection

def genericRankRees_mapB : Laurent B 1 →+* Laurent O 1 :=
  AddMonoidAlgebra.mapRingHom _ (algebraMap B O)

theorem genericRankRees_mapB_monomial (l : Fin 1 → ℤ) (b : B) :
    genericRankRees_mapB (O := O) (Laurent.monomial l b) = Laurent.monomial l (algebraMap B O b) :=
  AddMonoidAlgebra.mapRingHom_single _ _ _

theorem genericRankRees_mapB_mem' {r : Laurent B 1} (hr : r ∈ D.rees) :
    genericRankRees_mapB (O := O) r ∈ genericRankRees_E D O := by
  induction hr using Algebra.adjoin_induction with
  | mem g hg =>
    rcases hg with (hg | ⟨i, rfl⟩) | ⟨j, rfl⟩
    · rw [Set.mem_singleton_iff] at hg
      subst hg
      unfold Laurent.tau
      rw [genericRankRees_mapB_monomial, map_one]
      exact genericRankRees_E_tau
    · rw [genericRankRees_mapB_monomial]
      exact genericRankRees_E_X i
    · rw [genericRankRees_mapB_monomial]
      exact genericRankRees_E_Y j
  | algebraMap b =>
    rw [genericRankVertex_algebraMap, genericRankRees_mapB_monomial, ← genericRankVertex_algebraMap]
    exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

theorem genericRankRees_mapB_mem (r : D.rees) :
    genericRankRees_mapB (O := O) (r : Laurent B 1) ∈ genericRankRees_E D O :=
  genericRankRees_mapB_mem' r.2

variable (D O) in

def genericRankRees_reesMap : D.rees →+* genericRankRees_E D O :=
  (genericRankRees_mapB.comp D.rees.val.toRingHom).codRestrict _ genericRankRees_mapB_mem

namespace FiniteProjection

open scoped Pointwise

variable (Z : FiniteProjection D O κ f)

variable (D O) in

def tauE : genericRankRees_E D O := ⟨_, genericRankRees_E_tau⟩

variable (D O) in

def xE (i : Fin D.m) : genericRankRees_E D O := ⟨_, genericRankRees_E_X i⟩

variable (D O) in

def yE (j : Fin D.e) : genericRankRees_E D O := ⟨_, genericRankRees_E_Y j⟩

variable (D O) in

def xpow (β : Fin D.m → ℕ) : genericRankRees_E D O := ∏ i, xE D O i ^ β i

theorem toE_T : Z.toE (weightedReesT κ (Fin f) D.n) = tauE D O := by
  apply Subtype.ext
  rw [toE_coe]
  change genericRankRees_laurentMap D Z.ψ (T 1) = _
  rw [genericRankRees_laurentMap_T]
  exact (genericRankVertex_tau_eq).symm

theorem toE_Y (j : Fin D.e) : Z.toE (weightedReesY κ (Fin f) D.n j) = yE D O j := by
  apply Subtype.ext
  rw [toE_coe]
  change genericRankRees_laurentMap D Z.ψ (C (MvPowerSeries.X (Sum.inl j)) * T (-(D.n j : ℤ))) = _
  rw [map_mul, genericRankRees_laurentMap_C, genericRankRees_laurentMap_T, Z.map_X,
    genericRankVertex_algebraMap, genericRankVertex_monomial_mul, zero_add, mul_one]
  rfl

theorem toE_algebraMap (w : MvPowerSeries (Fin D.e ⊕ Fin f) κ) :
    Z.toE (algebraMap _ (weightedReesRing κ (Fin f) D.n) w) =
      algebraMap O (genericRankRees_E D O) (Z.ψ w) := by
  apply Subtype.ext
  rw [toE_coe]
  change genericRankRees_laurentMap D Z.ψ (algebraMap _ (LaurentPolynomial _) w) = _
  rw [← C_eq_algebraMap, genericRankRees_laurentMap_C]
  rfl

theorem algebraMap_x (i : Fin D.m) :
    algebraMap O (genericRankRees_E D O) (algebraMap B O (D.x i)) = tauE D O ^ D.N * xE D O i := by
  apply Subtype.ext
  change algebraMap O (Laurent O 1) _ = Laurent.tau 0 ^ D.N * Laurent.monomial _ _
  rw [genericRankVertex_tau_eq, genericRankVertex_monomial_pow, genericRankVertex_monomial_mul,
    genericRankVertex_algebraMap, one_pow, one_mul]
  congr 1
  funext _
  simp

theorem algebraMap_Y (j : Fin D.e) :
    algebraMap O (genericRankRees_E D O) (algebraMap B O (D.Y j)) =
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

theorem smul_eq (r : weightedReesRing κ (Fin f) D.n) (y : genericRankRees_E D O) :
    letI := Z.algebraE
    r • y = Z.toE r * y :=
  letI := Z.algebraE
  Algebra.smul_def r y

variable (D O) in

def spanSet : Set (genericRankRees_E D O) :=
  Set.range fun p : O × (Fin D.m → ℕ) => algebraMap O (genericRankRees_E D O) p.1 * xpow D O p.2

theorem spanSet_mul_le :
    spanSet D O * spanSet D O ⊆ spanSet D O := by
  rintro _ ⟨_, ⟨⟨a, β⟩, rfl⟩, _, ⟨⟨b, γ⟩, rfl⟩, rfl⟩
  refine ⟨⟨a * b, β + γ⟩, ?_⟩
  simp only [map_mul, xpow_add]
  ring

theorem mem_span_spanSet (y : genericRankRees_E D O) :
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
    have : algebraMap O (genericRankRees_E D O) d = algebraMap O _ d * xpow D O 0 := by
      rw [xpow_zero, mul_one]
    change algebraMap O (genericRankRees_E D O) d ∈ _
    rw [this]
    exact Submodule.subset_span ⟨⟨d, 0⟩, rfl⟩
  | add x y hx hy ihx ihy => exact add_mem ihx ihy
  | mul x y hx hy ihx ihy =>
    have h := Submodule.mul_mem_mul ihx ihy
    rw [Submodule.span_mul_span] at h
    exact Submodule.span_mono spanSet_mul_le h

theorem algebraMap_mul_xpow_mem (d : O) (β : Fin D.m → ℕ) :
    letI := Z.algebraE
    algebraMap O (genericRankRees_E D O) d * xpow D O β ∈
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
    have : algebraMap O (genericRankRees_E D O) ((MvPolynomial.eval₂Hom Z.ψ fun i =>
        algebraMap B O (D.x i)) p) * (tauE D O ^ D.N * xE D O i) * xpow D O β =
        (weightedReesT κ (Fin f) D.n ^ D.N) • (algebraMap O (genericRankRees_E D O)
          ((MvPolynomial.eval₂Hom Z.ψ fun i => algebraMap B O (D.x i)) p) *
            xpow D O (β + Pi.single i 1)) := by
      rw [Z.smul_eq, map_pow, toE_T, xpow_add, xpow_single]
      ring
    rw [this]
    exact Submodule.smul_mem _ _ (hp _)

theorem mem_span_xpow (y : genericRankRees_E D O) :
    letI := Z.algebraE
    y ∈ Submodule.span (weightedReesRing κ (Fin f) D.n) (Set.range (xpow D O)) := by
  let _ := Z.algebraE
  refine (Submodule.span_le.mpr ?_) (Z.mem_span_spanSet y)
  rintro _ ⟨⟨d, β⟩, rfl⟩
  exact Z.algebraMap_mul_xpow_mem d β

end FiniteProjection

theorem genericRankRees_weightedMonomialIdeal_map {S S' : Type*} [CommRing S] [CommRing S']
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

namespace FiniteProjection

variable (Z : FiniteProjection D O κ f)

theorem algebraMap_comp :
    letI := Z.algebraE
    (algebraMap (weightedReesRing κ (Fin f) D.n) (genericRankRees_E D O)).comp
      (algebraMap (MvPowerSeries (Fin D.e ⊕ Fin f) κ) (weightedReesRing κ (Fin f) D.n)) =
      (algebraMap O (genericRankRees_E D O)).comp Z.ψ := by
  let _ := Z.algebraE
  exact RingHom.ext fun w => Z.toE_algebraMap w

theorem isIntegral_algebraMap (d : O) :
    letI := Z.algebraE
    IsIntegral (weightedReesRing κ (Fin f) D.n) (algebraMap O (genericRankRees_E D O) d) := by
  let _ := Z.algebraE
  let _ : Algebra (MvPowerSeries (Fin D.e ⊕ Fin f) κ) O := Z.ψ.toAlgebra
  have : Module.Finite (MvPowerSeries (Fin D.e ⊕ Fin f) κ) O := Z.finite
  obtain ⟨p, hp, hpd⟩ := Algebra.IsIntegral.isIntegral (R := MvPowerSeries (Fin D.e ⊕ Fin f) κ) d
  refine ⟨p.map (algebraMap _ (weightedReesRing κ (Fin f) D.n)), hp.map _, ?_⟩
  rw [Polynomial.eval₂_map, Z.algebraMap_comp, ← Polynomial.hom_eval₂]
  change algebraMap O (genericRankRees_E D O) (Polynomial.eval₂ Z.ψ d p) = 0
  rw [show Polynomial.eval₂ Z.ψ d p = 0 from hpd, map_zero]

theorem base_le (y : Laurent O 1)
    (hy : y ∈ genericRankVertexBase (fun j => algebraMap B O (D.Y j)) D.n) :
    y ∈ genericRankRees_E D O :=
  genericRankVertexBase_le _ _ _ _ hy

theorem isIntegral_base (y : Laurent O 1)
    (hy : y ∈ genericRankVertexBase (fun j => algebraMap B O (D.Y j)) D.n) :
    letI := Z.algebraE
    ∀ z : genericRankRees_E D O, (z : Laurent O 1) = y →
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
    have : z = algebraMap O (genericRankRees_E D O) d :=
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

theorem coeffE_mem (i : Fin D.m) (l : ℕ) (hl : l ∈ Finset.Icc 1 D.μ) :
    Laurent.monomial (fun _ => -((D.N * l : ℕ) : ℤ)) (algebraMap B O (D.c i l)) ∈
      genericRankVertexBase (fun j => algebraMap B O (D.Y j)) D.n := by
  rw [Finset.mem_Icc] at hl
  exact genericRankVertex_monomial_mem_base D.N_pos D.n _ l
    (genericRankRees_weightedMonomialIdeal_map (algebraMap B O) D.Y _ _ (D.c_mem i l hl.1 hl.2))

theorem isIntegral_xE (i : Fin D.m) :
    letI := Z.algebraE
    IsIntegral (weightedReesRing κ (Fin f) D.n) (xE D O i) := by
  classical
  let _ := Z.algebraE
  let a : ℕ → genericRankRees_E D O := fun l => if hl : l ∈ Finset.Icc 1 D.μ then
    ⟨_, base_le _ (coeffE_mem i l hl)⟩ else 0
  refine genericRankFamily_isIntegral_of_relation (μ := D.μ) a (fun l hl => ?_) ?_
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
    Module.Finite (weightedReesRing κ (Fin f) D.n) (genericRankRees_E D O) := by
  let _ := Z.algebraE
  let _ : Algebra (MvPowerSeries (Fin D.e ⊕ Fin f) κ) O := Z.ψ.toAlgebra
  have : Module.Finite (MvPowerSeries (Fin D.e ⊕ Fin f) κ) O := Z.finite
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := MvPowerSeries (Fin D.e ⊕ Fin f) κ) (M := O)
  let t : Set (genericRankRees_E D O) :=
    Set.range (xE D O) ∪ (algebraMap O (genericRankRees_E D O) '' (s : Set O))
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
      exact Algebra.subset_adjoin (show algebraMap O (genericRankRees_E D O) a ∈ t from
        Or.inr (Set.mem_image_of_mem _ ha))
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul w a _ ha =>
      rw [Algebra.smul_def, map_mul]
      have : algebraMap O (genericRankRees_E D O) (algebraMap (MvPowerSeries (Fin D.e ⊕ Fin f) κ) O w) =
          algebraMap (weightedReesRing κ (Fin f) D.n) (genericRankRees_E D O)
            (algebraMap _ (weightedReesRing κ (Fin f) D.n) w) := (Z.toE_algebraMap w).symm
      rw [this]
      exact mul_mem (Subalgebra.algebraMap_mem _ _) ha
  have hfg := fg_adjoin_of_finite hfin hint
  rw [htop, Algebra.top_toSubmodule] at hfg
  exact ⟨hfg⟩

theorem tau_smul_eq_zero (y : genericRankRees_E D O)
    (hy : (letI := Z.algebraE; weightedReesT κ (Fin f) D.n • y) = 0) : y = 0 := by
  let _ := Z.algebraE
  rw [Z.smul_eq, toE_T] at hy
  have h := congrArg (fun z : genericRankRees_E D O => Laurent.monomial (fun _ => (-1 : ℤ)) (1 : O) * (z : Laurent O 1)) hy
  simp only [Subalgebra.coe_mul, Subalgebra.coe_zero, mul_zero] at h
  rw [← mul_assoc] at h
  have h1 : Laurent.monomial (fun _ => (-1 : ℤ)) (1 : O) * ((tauE D O : genericRankRees_E D O) : Laurent O 1) = 1 := by
    change Laurent.monomial _ _ * Laurent.tau 0 = 1
    rw [genericRankVertex_tau_eq, genericRankVertex_monomial_mul, mul_one]
    have : ((fun _ => (-1 : ℤ)) + fun _ => 1 : Fin 1 → ℤ) = 0 := by funext; simp
    rw [this]
    rfl
  rw [h1, one_mul] at h
  exact Subtype.ext h

end FiniteProjection

theorem genericRankRees_isDomain_W : IsDomain (MvPowerSeries (Fin D.e ⊕ Fin f) κ) :=
  NoZeroDivisors.to_isDomain _

theorem genericRankRees_isDomain_R : IsDomain (weightedReesRing κ (Fin f) D.n) := by
  have := genericRankRees_isDomain_W (D := D) (κ := κ) (f := f)
  have : IsDomain (LaurentPolynomial (MvPowerSeries (Fin D.e ⊕ Fin f) κ)) :=
    NoZeroDivisors.to_isDomain _
  infer_instance

theorem genericRankRees_algebraMap_ne_zero {w : MvPowerSeries (Fin D.e ⊕ Fin f) κ} (hw : w ≠ 0) :
    algebraMap _ (weightedReesRing κ (Fin f) D.n) w ≠ 0 := by
  intro h
  have h1 := congrArg (fun r : weightedReesRing κ (Fin f) D.n =>
    ((r : LaurentPolynomial (MvPowerSeries (Fin D.e ⊕ Fin f) κ))).coeff 0) h
  simp only [Subalgebra.coe_algebraMap, ZeroMemClass.coe_zero] at h1
  rw [← C_eq_algebraMap, C_apply, if_pos rfl] at h1
  exact hw (by simpa using h1)

theorem genericRankRees_T_ne_zero : weightedReesT κ (Fin f) D.n ≠ 0 := by
  intro h
  have h1 := congrArg (fun r : weightedReesRing κ (Fin f) D.n =>
    ((r : LaurentPolynomial (MvPowerSeries (Fin D.e ⊕ Fin f) κ))).coeff 1) h
  simp only [ZeroMemClass.coe_zero] at h1
  change (T 1 : LaurentPolynomial (MvPowerSeries (Fin D.e ⊕ Fin f) κ)).coeff 1 = _ at h1
  rw [T_apply, if_pos rfl] at h1
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h1
  exact one_ne_zero h1

namespace FiniteProjection

variable (Z : FiniteProjection D O κ f)

theorem coeff_toE_mul (r : weightedReesRing κ (Fin f) D.n) (d : O) (l : Fin 1 → ℤ) :
    ((Z.toE r * algebraMap O (genericRankRees_E D O) d : genericRankRees_E D O) :
      Laurent O 1).coeff l =
      Z.ψ ((r : LaurentPolynomial (MvPowerSeries (Fin D.e ⊕ Fin f) κ)).coeff (l 0)) * d := by
  rw [Subalgebra.coe_mul, Subalgebra.coe_algebraMap, toE_coe, genericRankVertex_algebraMap]
  unfold Laurent.monomial
  rw [AddMonoidAlgebra.coeff_mul_single_zero, genericRankRees_laurentMap_coeff]

theorem algebraMap_prod_x (β : Fin D.m → ℕ) :
    algebraMap O (genericRankRees_E D O) (∏ i, algebraMap B O (D.x i) ^ β i) =
      tauE D O ^ (D.N * ∑ i, β i) * xpow D O β := by
  rw [map_prod]
  simp only [map_pow, algebraMap_x, mul_pow, Finset.prod_mul_distrib, ← pow_mul,
    Finset.prod_pow_eq_pow_sum, xpow]
  rw [Finset.mul_sum]

theorem rank_eq :
    letI := Z.ψ.toAlgebra
    letI := Z.algebraE
    genericRank (MvPowerSeries (Fin D.e ⊕ Fin f) κ) O =
      genericRank (weightedReesRing κ (Fin f) D.n) (genericRankRees_E D O) := by
  let _ : Algebra (MvPowerSeries (Fin D.e ⊕ Fin f) κ) O := Z.ψ.toAlgebra
  let _ := Z.algebraE
  have : Module.Finite (MvPowerSeries (Fin D.e ⊕ Fin f) κ) O := Z.finite
  have := genericRankRees_isDomain_W (D := D) (κ := κ) (f := f)
  have := genericRankRees_isDomain_R (D := D) (κ := κ) (f := f)
  obtain ⟨d, hd, ht⟩ := genericRankFamily_exists
    (R := MvPowerSeries (Fin D.e ⊕ Fin f) κ) (M := O)
  have hsmulW : ∀ (w : MvPowerSeries (Fin D.e ⊕ Fin f) κ) (c : O), w • c = Z.ψ w * c :=
    fun w c => Algebra.smul_def w c
  have hspan : ∀ v ∈ Submodule.span (MvPowerSeries (Fin D.e ⊕ Fin f) κ) (Set.range d),
      algebraMap O (genericRankRees_E D O) v ∈ Submodule.span (weightedReesRing κ (Fin f) D.n)
        (Set.range fun i => algebraMap O (genericRankRees_E D O) (d i)) := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨i, rfl⟩ := ha
      exact Submodule.subset_span ⟨i, rfl⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul w a _ ha =>
      rw [hsmulW, map_mul, ← toE_algebraMap, ← Z.smul_eq]
      exact Submodule.smul_mem _ _ ha
  rw [genericRankFamily_eq_card
    (d := fun i => algebraMap O (genericRankRees_E D O) (d i)) ?_ ?_, Fintype.card_fin]
  · rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hk : ∀ k : ℤ, ∀ i, (g i : LaurentPolynomial (MvPowerSeries (Fin D.e ⊕ Fin f) κ)).coeff k = 0 := by
      intro k
      have hc := congrArg (fun z : genericRankRees_E D O => (z : Laurent O 1).coeff (fun _ => k)) hg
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
      mul_ne_zero (genericRankRees_algebraMap_ne_zero hw) (pow_ne_zero _ genericRankRees_T_ne_zero), ?_⟩
    have key : (algebraMap _ (weightedReesRing κ (Fin f) D.n) w *
        weightedReesT κ (Fin f) D.n ^ (D.N * ∑ i, β i)) •
        (algebraMap O (genericRankRees_E D O) c * xpow D O β) =
        algebraMap O (genericRankRees_E D O) (w • (c * ∏ i, algebraMap B O (D.x i) ^ β i)) := by
      rw [Z.smul_eq, map_mul, map_pow, toE_algebraMap, toE_T, hsmulW, map_mul, map_mul,
        algebraMap_prod_x]
      ring
    rw [key]
    exact hspan _ hwc

end FiniteProjection

section Tensor

variable (D O) in

def genericRankRees_j : D.rees ⊗[B] O →ₗ[B] Laurent O 1 :=
  ((AddMonoidAlgebra.coeffLinearEquiv B : Laurent O 1 ≃ₗ[B] ((Fin 1 → ℤ) →₀ O)).symm.toLinearMap ∘ₗ
    (TensorProduct.finsuppScalarLeft B O (Fin 1 → ℤ)).toLinearMap) ∘ₗ
    LinearMap.rTensor O ((AddMonoidAlgebra.coeffLinearEquiv B :
      Laurent B 1 ≃ₗ[B] ((Fin 1 → ℤ) →₀ B)).toLinearMap ∘ₗ D.rees.val.toLinearMap)

theorem genericRankRees_j_tmul (r : D.rees) (d : O) :
    genericRankRees_j D O (r ⊗ₜ d) =
      genericRankRees_mapB (r : Laurent B 1) * algebraMap O (Laurent O 1) d := by
  apply AddMonoidAlgebra.coeff_inj.mp
  ext l
  rw [genericRankVertex_algebraMap]
  unfold Laurent.monomial
  rw [AddMonoidAlgebra.coeff_mul_single_zero, genericRankRees_mapB,
    AddMonoidAlgebra.coeff_mapRingHom]
  simp [genericRankRees_j, Algebra.smul_def]

theorem genericRankRees_j_injective [Module.Flat B O] :
    Function.Injective (genericRankRees_j D O) := by
  unfold genericRankRees_j
  rw [LinearMap.coe_comp, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
    LinearEquiv.coe_toLinearMap]
  refine ((LinearEquiv.injective _).comp (LinearEquiv.injective _)).comp
    (Module.Flat.rTensor_preserves_injective_linearMap _ ?_)
  rw [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap]
  exact (LinearEquiv.injective _).comp Subtype.val_injective

theorem genericRankRees_j_mul (ξ η : D.rees ⊗[B] O) :
    genericRankRees_j D O (ξ * η) = genericRankRees_j D O ξ * genericRankRees_j D O η := by
  induction ξ using TensorProduct.induction_on with
  | zero => rw [zero_mul, map_zero, zero_mul]
  | add a b ha hb => rw [add_mul, map_add, map_add, ha, hb, add_mul]
  | tmul r d =>
    induction η using TensorProduct.induction_on with
    | zero => rw [mul_zero, map_zero, mul_zero]
    | add a b ha hb => rw [mul_add, map_add, map_add, ha, hb, mul_add]
    | tmul r' d' =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, genericRankRees_j_tmul, genericRankRees_j_tmul,
        genericRankRees_j_tmul, Subalgebra.coe_mul, map_mul, map_mul]
      ring

theorem genericRankRees_j_mem (ξ : D.rees ⊗[B] O) :
    genericRankRees_j D O ξ ∈ genericRankRees_E D O := by
  induction ξ using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact zero_mem _
  | add a b ha hb => rw [map_add]; exact add_mem ha hb
  | tmul r d =>
    rw [genericRankRees_j_tmul]
    exact mul_mem (genericRankRees_mapB_mem r) (Subalgebra.algebraMap_mem _ d)

theorem genericRankRees_j_surjective (y : Laurent O 1) (hy : y ∈ genericRankRees_E D O) :
    ∃ ξ : D.rees ⊗[B] O, genericRankRees_j D O ξ = y := by
  induction hy using Algebra.adjoin_induction with
  | mem g hg =>
    rcases hg with (hg | ⟨i, rfl⟩) | ⟨j, rfl⟩
    · rw [Set.mem_singleton_iff] at hg
      subst hg
      refine ⟨vertexT D.x D.Y D.N D.n ⊗ₜ 1, ?_⟩
      rw [genericRankRees_j_tmul, map_one, mul_one]
      change genericRankRees_mapB (Laurent.tau 0) = _
      unfold Laurent.tau
      rw [genericRankRees_mapB_monomial, map_one]
    · refine ⟨vertexX D.x D.Y D.N D.n i ⊗ₜ 1, ?_⟩
      rw [genericRankRees_j_tmul, map_one, mul_one]
      exact genericRankRees_mapB_monomial _ _
    · refine ⟨vertexY D.x D.Y D.N D.n j ⊗ₜ 1, ?_⟩
      rw [genericRankRees_j_tmul, map_one, mul_one]
      exact genericRankRees_mapB_monomial _ _
  | algebraMap d =>
    refine ⟨1 ⊗ₜ d, ?_⟩
    rw [genericRankRees_j_tmul, OneMemClass.coe_one, map_one, one_mul]
  | add x y _ _ hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, map_add _ _ _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a * b, genericRankRees_j_mul a b⟩

variable (D) in

def genericRankRees_mulT : D.rees →ₗ[B] D.rees := LinearMap.mulLeft B (vertexT D.x D.Y D.N D.n)

theorem genericRankRees_j_mulT (ξ : D.rees ⊗[B] O) :
    genericRankRees_j D O ((genericRankRees_mulT D).rTensor O ξ) =
      Laurent.tau 0 * genericRankRees_j D O ξ := by
  induction ξ using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, mul_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, mul_add]
  | tmul r d =>
    rw [LinearMap.rTensor_tmul, genericRankRees_j_tmul, genericRankRees_j_tmul, genericRankRees_mulT,
      LinearMap.mulLeft_apply, Subalgebra.coe_mul, map_mul, mul_assoc]
    congr 1
    change genericRankRees_mapB (Laurent.tau 0) = _
    unfold Laurent.tau
    rw [genericRankRees_mapB_monomial, map_one]

variable (D) in

def genericRankRees_mkG : D.rees →ₗ[B] D.gr :=
  (Ideal.Quotient.mkₐ B (Ideal.span {vertexT D.x D.Y D.N D.n})).toLinearMap

theorem genericRankRees_rTensor_mkG_eq_zero [Module.Flat B O] (ξ : D.rees ⊗[B] O)
    (y : Laurent O 1) (hy : y ∈ genericRankRees_E D O)
    (h : genericRankRees_j D O ξ = Laurent.tau 0 * y) :
    (genericRankRees_mkG D).rTensor O ξ = 0 := by
  obtain ⟨η, rfl⟩ := genericRankRees_j_surjective y hy
  rw [← genericRankRees_j_mulT] at h
  rw [genericRankRees_j_injective h, ← LinearMap.rTensor_comp_apply]
  have h0 : genericRankRees_mkG D ∘ₗ genericRankRees_mulT D = 0 := by
    ext r
    simp only [LinearMap.comp_apply, genericRankRees_mulT, LinearMap.mulLeft_apply,
      genericRankRees_mkG, AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk, LinearMap.zero_apply]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  rw [h0, LinearMap.rTensor_zero, LinearMap.zero_apply]

end Tensor

end GenericData

end Descent

end LargeCharacteristic

end
