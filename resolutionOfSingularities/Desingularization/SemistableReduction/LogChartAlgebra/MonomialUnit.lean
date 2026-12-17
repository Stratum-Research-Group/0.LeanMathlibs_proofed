import Desingularization.SemistableReduction.LogChartAlgebra.MonoidMonomials
open scoped BigOperators
namespace Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

namespace MonomialUnits
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isUnit_mul {R : Subalgebra k K} {x y : K} (hx : Desingularization.LogRegularModels.IsUnitIn R x) (hy : Desingularization.LogRegularModels.IsUnitIn R y) : Desingularization.LogRegularModels.IsUnitIn R (x * y) :=
  ⟨R.mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact R.mul_mem hx.2.2 hy.2.2⟩

theorem isUnit_inv {R : Subalgebra k K} {x : K} (hx : Desingularization.LogRegularModels.IsUnitIn R x) : Desingularization.LogRegularModels.IsUnitIn R x⁻¹ :=
  ⟨hx.2.2, inv_ne_zero hx.2.1, by rw [inv_inv]; exact hx.1⟩

theorem laurentMonomial_neg {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : laurentMonomial e (-a) = (laurentMonomial e a)⁻¹ := by
  have h := ConeMonomials.laurentMonomial_add e a (-a)
  rw [add_neg_cancel, ConeMonomials.laurentMonomial_zero] at h
  exact eq_inv_of_mul_eq_one_right h.symm

theorem laurentMonomial_sub {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : laurentMonomial e (a - b) = laurentMonomial e a / laurentMonomial e b := by
  rw [sub_eq_add_neg, ConeMonomials.laurentMonomial_add, laurentMonomial_neg, div_eq_mul_inv]

theorem isUnit_mul_div_mul {R : Subalgebra k K} {x y z w : K} (h1 : Desingularization.LogRegularModels.IsUnitIn R (x / y)) (h2 : Desingularization.LogRegularModels.IsUnitIn R (z / w)) :
    Desingularization.LogRegularModels.IsUnitIn R ((x * z) / (y * w)) := by
  have := isUnit_mul h1 h2
  rwa [div_mul_div_comm] at this

theorem isUnit_div_swap {R : Subalgebra k K} {x y : K} (h : Desingularization.LogRegularModels.IsUnitIn R (x / y)) : Desingularization.LogRegularModels.IsUnitIn R (y / x) := by
  have := isUnit_inv h
  rwa [inv_div] at this

theorem isUnit_div_trans {R : Subalgebra k K} {x y z : K} (hy : y ≠ 0) (h1 : Desingularization.LogRegularModels.IsUnitIn R (x / y)) (h2 : Desingularization.LogRegularModels.IsUnitIn R (y / z)) :
    Desingularization.LogRegularModels.IsUnitIn R (x / z) := by
  have := isUnit_mul h1 h2
  rwa [div_mul_div_cancel₀ hy] at this

def changeBoundary {R : Subalgebra k K} {S T : Set K} (C : Desingularization.LogRegularModels.LogCoordinates R S) (h : Desingularization.LogRegularModels.radical R S = Desingularization.LogRegularModels.radical R T) : Desingularization.LogRegularModels.LogCoordinates R T where
  r := C.r
  c := C.c
  d := C.d
  e := C.e
  Q := C.Q
  y := C.y
  W := C.W
  fg := C.fg
  sat := C.sat
  gen := C.gen
  maxl := C.maxl
  res := C.res
  sep := C.sep
  dim := C.dim
  bdry := by
    obtain ⟨a₀, ha, hn, hr⟩ := C.bdry
    exact ⟨a₀, ha, hn, h.symm.trans hr⟩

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

def pullbackCoords {r s : ℕ} (e : Fin r → Kˣ) (g : (Fin s → ℤ) →+ (Fin r → ℤ)) : Fin s → Kˣ :=
  fun j => monomialUnit e (g (Pi.single j 1))

theorem monomialUnit_pullbackCoords {r s : ℕ} (e : Fin r → Kˣ) (g : (Fin s → ℤ) →+ (Fin r → ℤ)) (b : Fin s → ℤ) :
    monomialUnit (pullbackCoords e g) b = monomialUnit e (g b) := by
  have h : monomialAddHom (pullbackCoords e g) = (monomialAddHom e).comp g := by
    refine AddMonoidHom.functions_ext _ _ _ fun j x => ?_
    have hx : (Pi.single j x : Fin s → ℤ) = x • Pi.single j 1 := by
      rw [← Pi.single_smul]; simp
    rw [hx, map_zsmul, AddMonoidHom.comp_apply, map_zsmul, map_zsmul]
    congr 1
    show Additive.ofMul (monomialUnit (pullbackCoords e g) (Pi.single j 1)) = Additive.ofMul (monomialUnit e (g (Pi.single j 1)))
    rw [monomialUnit_single]; rfl
  exact congrArg Additive.toMul (DFunLike.congr_fun h b)

theorem exists_logCoord_monoid_eq_orthant_of_addEquiv {R : Subalgebra k K} {S : Set K} (C : Desingularization.LogRegularModels.LogCoordinates R S) (f : (Fin C.r → ℤ) ≃+ (Fin C.r → ℤ))
    (hf : ∀ a, a ∈ C.Q ↔ ∀ i, 0 ≤ f a i) : ∃ C' : Desingularization.LogRegularModels.LogCoordinates R S, ∀ a, a ∈ C'.Q ↔ ∀ i, 0 ≤ a i := by
  have hmem : ∀ b, b ∈ C.Q.map f.toAddMonoidHom ↔ f.symm b ∈ C.Q := fun b => AddSubmonoid.mem_map_equiv
  have hmu : ∀ b, monomialUnit (pullbackCoords C.e f.symm.toAddMonoidHom) b = monomialUnit C.e (f.symm b) :=
    fun b => monomialUnit_pullbackCoords _ _ b
  obtain ⟨a₀, ha₀, hn, hr⟩ := C.bdry
  refine ⟨{ r := C.r
            c := C.c
            d := C.d
            e := pullbackCoords C.e f.symm.toAddMonoidHom
            Q := C.Q.map f.toAddMonoidHom
            y := C.y
            W := C.W
            fg := C.fg.map _
            sat := ?_
            gen := ?_
            maxl := ?_
            res := C.res
            sep := C.sep
            dim := C.dim
            bdry := ?_ }, ?_⟩
  · intro b n hn0 hb
    rw [hmem] at hb ⊢
    rw [map_nsmul] at hb
    exact C.sat _ n hn0 hb
  · rw [AddSubmonoid.coe_map, ← AddMonoidHom.map_closure, C.gen]
    exact AddSubgroup.map_top_of_surjective _ f.surjective
  · rw [C.maxl]
    congr 1
    refine congrArg (· ∪ Set.range C.y) ?_
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨a, ha, h0, rfl⟩
      refine ⟨f a, (hmem _).2 (by simpa using ha), fun h => h0 (by simpa using congrArg f.symm h), ?_⟩
      show (monomialUnit C.e a : K) = (monomialUnit (pullbackCoords C.e f.symm.toAddMonoidHom) (f a) : K)
      rw [hmu]; simp
    · rintro ⟨b, hb, h0, rfl⟩
      refine ⟨f.symm b, (hmem _).1 hb, fun h => h0 (by simpa using congrArg f h), ?_⟩
      show (monomialUnit (pullbackCoords C.e f.symm.toAddMonoidHom) b : K) = (monomialUnit C.e (f.symm b) : K)
      rw [hmu]
  · refine ⟨f a₀, (hmem _).2 (by simpa using ha₀), fun b hb => ?_, ?_⟩
    · obtain ⟨n, hn'⟩ := hn _ ((hmem b).1 hb)
      refine ⟨n, (hmem _).2 ?_⟩
      rw [map_sub, map_nsmul, AddEquiv.symm_apply_apply]; exact hn'
    · rw [hr]
      show Desingularization.LogRegularModels.radical R {(monomialUnit C.e a₀ : K)} = Desingularization.LogRegularModels.radical R {(monomialUnit (pullbackCoords C.e f.symm.toAddMonoidHom) (f a₀) : K)}
      rw [hmu]; simp
  · intro b
    show b ∈ C.Q.map f.toAddMonoidHom ↔ _
    rw [hmem, hf]; simp

end MonomialUnits
end Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
