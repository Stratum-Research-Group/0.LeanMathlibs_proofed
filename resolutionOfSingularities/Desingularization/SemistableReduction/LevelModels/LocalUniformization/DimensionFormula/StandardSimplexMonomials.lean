import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.MonomialTermNonunits
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.RegularityOfSemistablePoints
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolytopeMonoidSaturation.MonomialTerm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

namespace StandardSimplexMonoids
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem isUnitIn_mul {R : Subalgebra vk.integer K} {x y : K} (hx : IsUnitIn R x) (hy : IsUnitIn R y) : IsUnitIn R (x * y) :=
  ⟨R.mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact R.mul_mem hx.2.2 hy.2.2⟩

theorem isUnitIn_inv {R : Subalgebra vk.integer K} {x : K} (hx : IsUnitIn R x) : IsUnitIn R x⁻¹ :=
  ⟨hx.2.2, inv_ne_zero hx.2.1, by rw [inv_inv]; exact hx.1⟩

theorem laurentMonomial_neg {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : laurentMonomial e (-a) = (laurentMonomial e a)⁻¹ := by
  have h := MonomialNonunits.laurentMonomial_add e a (-a)
  rw [add_neg_cancel, MonomialNonunits.laurentMonomial_zero] at h
  exact eq_inv_of_mul_eq_one_right h.symm

theorem laurentMonomial_sub {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : laurentMonomial e (a - b) = laurentMonomial e a / laurentMonomial e b := by
  rw [sub_eq_add_neg, MonomialNonunits.laurentMonomial_add, laurentMonomial_neg, div_eq_mul_inv]

def logCoordOfRadicalEq {R : Subalgebra vk.integer K} {S T : Set K} (C : LogCoordinates R S) (h : radical R S = radical R T) : LogCoordinates R T where
  r := C.r
  c := C.c
  d := C.d
  m := C.m
  e := C.e
  t := C.t
  y := C.y
  W := C.W
  hor := C.hor
  sharp := C.sharp
  maxl := C.maxl
  res := C.res
  sep := C.sep
  dim := C.dim
  bdry := by
    obtain ⟨ϖ, h0, h1, hr⟩ := C.bdry
    exact ⟨ϖ, h0, h1, h.symm.trans hr⟩

def monomialUnit {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : Kˣ := ∏ i, e i ^ a i

theorem laurentMonomial_eq_monomialUnit {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : laurentMonomial e a = (monomialUnit e a : K) := rfl

theorem monomialUnit_add {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : monomialUnit e (a + b) = monomialUnit e a * monomialUnit e b := by
  unfold monomialUnit
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp [zpow_add]

theorem monomialUnit_single {r : ℕ} (e : Fin r → Kˣ) (j : Fin r) : monomialUnit e (Pi.single j 1) = e j := by
  classical
  unfold monomialUnit
  rw [Finset.prod_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
  simp

def monomialAddHom {r : ℕ} (e : Fin r → Kˣ) : (Fin r → ℤ) →+ Additive Kˣ where
  toFun a := Additive.ofMul (monomialUnit e a)
  map_zero' := by simp [monomialUnit]
  map_add' a b := by rw [monomialUnit_add]; rfl

def coordsAlong {r s : ℕ} (e : Fin r → Kˣ) (g : (Fin s → ℤ) →+ (Fin r → ℤ)) : Fin s → Kˣ :=
  fun j => monomialUnit e (g (Pi.single j 1))

theorem monomialUnit_coordsAlong {r s : ℕ} (e : Fin r → Kˣ) (g : (Fin s → ℤ) →+ (Fin r → ℤ)) (b : Fin s → ℤ) :
    monomialUnit (coordsAlong e g) b = monomialUnit e (g b) := by
  have h : monomialAddHom (coordsAlong e g) = (monomialAddHom e).comp g := by
    refine AddMonoidHom.functions_ext _ _ _ fun j x => ?_
    have hx : (Pi.single j x : Fin s → ℤ) = x • Pi.single j 1 := by
      rw [← Pi.single_smul]; simp
    rw [hx, map_zsmul, AddMonoidHom.comp_apply, map_zsmul, map_zsmul]
    congr 1
    show Additive.ofMul (monomialUnit (coordsAlong e g) (Pi.single j 1)) = Additive.ofMul (monomialUnit e (g (Pi.single j 1)))
    rw [monomialUnit_single]; rfl
  exact congrArg Additive.toMul (DFunLike.congr_fun h b)

theorem monomialUnit_neg {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : monomialUnit e (-a) = (monomialUnit e a)⁻¹ := by
  simp only [monomialUnit, Pi.neg_apply, zpow_neg, Finset.prod_inv_distrib]

def constUnits : kˣ →* Kˣ := Units.map (algebraMap k K : k →* K)

theorem constUnits_coe (x : kˣ) : ((constUnits x : Kˣ) : K) = algebraMap k K x := rfl

theorem monomialUnit_constUnits {r : ℕ} (γ : Fin r → kˣ) (a : Fin r → ℤ) :
    monomialUnit (fun j => (constUnits (γ j) : Kˣ)) a = constUnits (monomialUnit γ a) := by
  simp only [monomialUnit, map_prod, map_zpow]

theorem monomialTerm_eq {r : ℕ} (e : Fin r → Kˣ) (q : k × (Fin r → ℤ)) : monomialTerm e q = algebraMap k K q.1 * (monomialUnit e q.2 : K) := rfl

def standardSimplexVertices (r : ℕ) (ϖ : kˣ) : Fin (r + 1) → Fin r → kˣ := Fin.cons (fun _ => 1) (fun i l => if l = i then ϖ else 1)

theorem mem_polytopeMonoid_standardSimplexVertices_iff {r : ℕ} (ϖ : kˣ) (q : k × (Fin r → ℤ)) :
    q ∈ polytopeMonoid vk (standardSimplexVertices r ϖ) ↔ vk q.1 ≤ 1 ∧ ∀ i, vk (q.1 * (ϖ : k) ^ q.2 i) ≤ 1 := by
  have h1 : ∀ i : Fin r, (∏ l, (standardSimplexVertices r ϖ i.succ l) ^ q.2 l) = ϖ ^ q.2 i := fun i => by
    rw [Finset.prod_eq_single i (fun l _ hl => by simp [standardSimplexVertices, hl]) (by simp)]
    simp [standardSimplexVertices]
  have h0 : (∏ l, (standardSimplexVertices r ϖ 0 l) ^ q.2 l) = 1 := by simp [standardSimplexVertices]
  show (∀ s, vk (q.1 * ((∏ i, standardSimplexVertices r ϖ s i ^ q.2 i : kˣ) : k)) ≤ 1) ↔ _
  rw [Fin.forall_fin_succ, h0]
  simp only [h1, Units.val_one, mul_one, Units.val_zpow_eq_zpow_val]

theorem exists_isSemistable_of_monoid_eq_standardSimplex {R : Subalgebra vk.integer K} {S : Set K} (C : LogCoordinates R S) (f : (Fin C.r → ℤ) ≃+ (Fin C.r → ℤ))
    (χ : Fin C.r → kˣ) (ϖ : k) (h0 : ϖ ≠ 0) (h1 : vk ϖ < 1)
    (hf : ∀ q : k × (Fin C.r → ℤ), q ∈ C.monoid ↔ vk (q.1 * ((∏ i, χ i ^ f q.2 i : kˣ) : k)) ≤ 1 ∧
      ∀ i, vk (q.1 * ((∏ l, χ l ^ f q.2 l : kˣ) : k) * ϖ ^ f q.2 i) ≤ 1) : ∃ C' : LogCoordinates R S, C'.IsSemistable := by
  let t' := standardSimplexVertices C.r (Units.mk0 ϖ h0)
  let e' : Fin C.r → Kˣ := fun j => (constUnits (χ j))⁻¹ * coordsAlong C.e f.symm.toAddMonoidHom j
  let Φ : k × (Fin C.r → ℤ) → k × (Fin C.r → ℤ) := fun q => (q.1 * (((monomialUnit χ q.2)⁻¹ : kˣ) : k), f.symm q.2)
  let Ψ : k × (Fin C.r → ℤ) → k × (Fin C.r → ℤ) := fun q => (q.1 * ((monomialUnit χ (f q.2) : kˣ) : k), f q.2)
  have hΦΨ : ∀ q, Φ (Ψ q) = q := fun q => by
    refine Prod.ext ?_ (f.symm_apply_apply _)
    show q.1 * ((monomialUnit χ (f q.2) : kˣ) : k) * (((monomialUnit χ (f q.2))⁻¹ : kˣ) : k) = q.1
    rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
  have hΦQ : ∀ q, q ∈ polytopeMonoid vk t' ↔ Φ q ∈ C.monoid := by
    intro q
    rw [mem_polytopeMonoid_standardSimplexVertices_iff, hf]
    have e1 : (Φ q).1 * ((∏ i, χ i ^ f (Φ q).2 i : kˣ) : k) = q.1 := by
      show q.1 * (((monomialUnit χ q.2)⁻¹ : kˣ) : k) * ((monomialUnit χ (f (f.symm q.2)) : kˣ) : k) = q.1
      rw [AddEquiv.apply_symm_apply, mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
    have e2 : f (Φ q).2 = q.2 := f.apply_symm_apply _
    rw [e1, e2]; rfl
  have hΦt : ∀ q, monomialTerm e' q = monomialTerm C.e (Φ q) := by
    intro q
    have hp : monomialUnit e' q.2 = (constUnits (monomialUnit χ q.2))⁻¹ * monomialUnit C.e (f.symm q.2) := by
      rw [← monomialUnit_constUnits, ← show monomialUnit (coordsAlong C.e f.symm.toAddMonoidHom) q.2 = monomialUnit C.e (f.symm q.2) from monomialUnit_coordsAlong _ _ _]
      simp only [monomialUnit, e', mul_zpow, inv_zpow, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
    rw [monomialTerm_eq, monomialTerm_eq, hp]
    show algebraMap k K q.1 * (((constUnits (monomialUnit χ q.2))⁻¹ * monomialUnit C.e (f.symm q.2) : Kˣ) : K) =
      algebraMap k K (q.1 * (((monomialUnit χ q.2)⁻¹ : kˣ) : k)) * (monomialUnit C.e (f.symm q.2) : K)
    rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, constUnits_coe, map_mul, map_inv₀, mul_assoc]
  have hΦi : ∀ q : k × (Fin C.r → ℤ), Φ (q.1⁻¹, -q.2) = ((Φ q).1⁻¹, -(Φ q).2) := fun q => by
    refine Prod.ext ?_ (map_neg f.symm _)
    show q.1⁻¹ * (((monomialUnit χ (-q.2))⁻¹ : kˣ) : k) = (q.1 * (((monomialUnit χ q.2)⁻¹ : kˣ) : k))⁻¹
    rw [monomialUnit_neg, mul_inv, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val]
  have hΦ0 : ∀ q : k × (Fin C.r → ℤ), q.1 ≠ 0 → (Φ q).1 ≠ 0 := fun q hq => mul_ne_zero hq (Units.ne_zero _)
  have hΨ0 : ∀ q : k × (Fin C.r → ℤ), q.1 ≠ 0 → (Ψ q).1 ≠ 0 := fun q hq => mul_ne_zero hq (Units.ne_zero _)
  have hset : {x | ∃ q ∈ polytopeMonoid vk C.t, q.1 ≠ 0 ∧ (q.1⁻¹, -q.2) ∉ polytopeMonoid vk C.t ∧ x = monomialTerm C.e q} =
      {x | ∃ q ∈ polytopeMonoid vk t', q.1 ≠ 0 ∧ (q.1⁻¹, -q.2) ∉ polytopeMonoid vk t' ∧ x = monomialTerm e' q} := by
    ext x; constructor
    · rintro ⟨q, hq, hq0, hqi, rfl⟩
      refine ⟨Ψ q, (hΦQ _).2 (by rw [hΦΨ]; exact hq), hΨ0 q hq0, fun h => hqi ?_, by rw [hΦt, hΦΨ]⟩
      have h2 := (hΦQ _).1 h
      rw [hΦi, hΦΨ] at h2; exact h2
    · rintro ⟨q, hq, hq0, hqi, rfl⟩
      refine ⟨Φ q, (hΦQ q).1 hq, hΦ0 q hq0, fun h => hqi ?_, hΦt q⟩
      rw [hΦQ, hΦi]; exact h
  exact ⟨{ r := C.r, c := C.c, d := C.d, m := C.r + 1, e := e', t := t', y := C.y, W := C.W
           hor := fun h => absurd h (Nat.succ_ne_zero _)
           sharp := fun q hq hq0 hqi => by
             have h2 := C.sharp (Φ q) ((hΦQ q).1 hq) (hΦ0 q hq0) (by rw [← hΦi]; exact (hΦQ _).1 hqi)
             exact f.symm.map_eq_zero_iff.1 h2
           maxl := by rw [C.maxl, hset]
           res := C.res, sep := C.sep, dim := C.dim, bdry := C.bdry },
    Or.inr ⟨ϖ, h0, h1, fun q => mem_polytopeMonoid_standardSimplexVertices_iff _ q⟩⟩

end StandardSimplexMonoids
end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts
