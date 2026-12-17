import Foliation.AllRanks.Local.GoodLocus.FlatBaseChangeStatements
import Foliation.AllRanks.Local.IndEtale.FlatBaseChangeAndFreeness

set_option maxHeartbeats 800000

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing TensorProduct

section Abs

variable {k O B : Type*} [Field k] [CommRing O] [CommRing B] [Algebra k O] [Algebra k B] [Algebra O B]
  [IsScalarTower k O B]

def evalMatrix (TT : Submodule O (Derivation k O O)) {s : ℕ} (X : Fin s → TT) (f : Fin s → O) :
    Matrix (Fin s) (Fin s) O :=
  Matrix.of fun i j => (X i : Derivation k O O) (f j)

def HasNondegenerateEvaluation (TT : Submodule O (Derivation k O O)) (s : ℕ) : Prop :=
  ∃ (X : Fin s → TT) (f : Fin s → O), (evalMatrix TT X f).det ≠ 0

theorem hasNondegenerateEvaluation_zero [Nontrivial O] (TT : Submodule O (Derivation k O O)) : HasNondegenerateEvaluation TT 0 :=
  ⟨Fin.elim0, Fin.elim0, by simp [Matrix.det_fin_zero]⟩

theorem linearIndependent_ext_of_det_ne_zero [IsDomain B] (hinj : Function.Injective (algebraMap O B)) {TT : Submodule O (Derivation k O O)}
    {ext : Derivation k O O → Derivation k B B} (hext : GoodLocus.IsDerivationExtension TT ext) {s : ℕ} {X : Fin s → TT} {f : Fin s → O}
    (hdet : (evalMatrix TT X f).det ≠ 0) : LinearIndependent B (fun i => ext (X i : Derivation k O O)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let A : Matrix (Fin s) (Fin s) B := (evalMatrix TT X f).map (algebraMap O B)
  have hA : A.det ≠ 0 := by
    rw [show A.det = algebraMap O B (evalMatrix TT X f).det from (RingHom.map_det _ _).symm]
    intro h; exact hdet (hinj (by rw [h, map_zero]))
  have hv : Matrix.vecMul g A = 0 := by
    funext j
    have := congrArg (fun D : Derivation k B B => D (algebraMap O B (f j))) hg
    have hs : (∑ i, g i • ext (X i : Derivation k O O)) (algebraMap O B (f j)) =
        ∑ i, g i * ext (X i : Derivation k O O) (algebraMap O B (f j)) := by
      have h0 : ((∑ i, g i • ext (X i : Derivation k O O) : Derivation k B B) : B → B) =
          ∑ i, ((g i • ext (X i : Derivation k O O) : Derivation k B B) : B → B) :=
        map_sum (Derivation.coeFnAddMonoidHom (R := k) (A := B) (M := B)) _ _
      rw [h0, Finset.sum_apply]
      simp
    simp only [hs, Derivation.zero_apply] at this
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, A, Matrix.map_apply, evalMatrix, Matrix.of_apply]
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hext.apply_algebraMap _ (X i).2]
  have := Matrix.eq_zero_of_vecMul_eq_zero hA hv
  intro i; exact congrFun this i

theorem le_finrank_of_hasNondegenerateEvaluation [IsDomain B] (hinj : Function.Injective (algebraMap O B)) {TT : Submodule O (Derivation k O O)}
    {ext : Derivation k O O → Derivation k B B} (hext : GoodLocus.IsDerivationExtension TT ext) [Module.Finite B (GoodLocus.extendedDerivations TT ext)]
    {s : ℕ} (hs : HasNondegenerateEvaluation TT s) : s ≤ Module.finrank B (GoodLocus.extendedDerivations TT ext) := by
  obtain ⟨X, f, hdet⟩ := hs
  have hli := linearIndependent_ext_of_det_ne_zero hinj hext hdet
  let v : Fin s → GoodLocus.extendedDerivations TT ext := fun i =>
    ⟨ext (X i : Derivation k O O), Submodule.subset_span ⟨(X i : Derivation k O O), (X i).2, rfl⟩⟩
  have hv : LinearIndependent B v := LinearIndependent.of_comp (GoodLocus.extendedDerivations TT ext).subtype hli
  simpa using hv.fintype_card_le_finrank

theorem eq_zero_of_not_hasNondegenerateEvaluation_succ [IsDomain O] {TT : Submodule O (Derivation k O O)} {s : ℕ} (hmax : ¬ HasNondegenerateEvaluation TT (s + 1))
    {X : Fin s → TT} {f : Fin s → O} (hdet : (evalMatrix TT X f).det ≠ 0) (Y : TT)
    (hY : ∀ j, (Y : Derivation k O O) (f j) = 0) : Y = 0 := by
  apply Subtype.ext
  ext g
  by_contra hg
  apply hmax
  refine ⟨Fin.snoc X Y, Fin.snoc f g, ?_⟩
  rw [Matrix.det_succ_row _ (Fin.last s), Fin.sum_univ_castSucc]
  have h1 : ∀ i : Fin s, evalMatrix TT (Fin.snoc X Y) (Fin.snoc f g) (Fin.last s) (Fin.castSucc i) = 0 := by
    intro i; simp [evalMatrix, hY]
  simp only [h1, mul_zero, zero_mul, Finset.sum_const_zero, zero_add, Fin.succAbove_last]
  have h2 : (evalMatrix TT (Fin.snoc X Y) (Fin.snoc f g)).submatrix Fin.castSucc Fin.castSucc = evalMatrix TT X f := by
    ext i j; simp [evalMatrix]
  have h3 : evalMatrix TT (Fin.snoc X Y) (Fin.snoc f g) (Fin.last s) (Fin.last s) = (Y : Derivation k O O) g := by
    simp [evalMatrix]
  rw [h2, h3]
  have h4 : ((-1 : O) ^ ((Fin.last s : ℕ) + (Fin.last s : ℕ))) = 1 := by
    rw [← two_mul, pow_mul]; simp
  rw [h4, one_mul]
  exact mul_ne_zero hg hdet

end Abs

section Main

variable {k : Type*} [Field k] {O B : Type*} [CommRing O] [CommRing B] [Algebra k O] [Algebra k B] [Algebra O B]
  [IsScalarTower k O B]

def extensionLinearMap {TT : Submodule O (Derivation k O O)} {ext : Derivation k O O → Derivation k B B} (hext : GoodLocus.IsDerivationExtension TT ext) :
    TT →ₗ[O] Derivation k B B where
  toFun X := ext X
  map_add' X Y := hext.map_add _ X.2 _ Y.2
  map_smul' a X := by
    show ext (a • (X : Derivation k O O)) = a • ext X
    rw [hext.map_smul a _ X.2]
    ext y
    simp [_root_.Algebra.smul_def]

def evaluationMap (TT : Submodule O (Derivation k O O)) {s : ℕ} (f : Fin s → O) : TT →ₗ[O] (Fin s → O) where
  toFun X j := (X : Derivation k O O) (f j)
  map_add' X Y := by funext j; simp
  map_smul' a X := by funext j; simp

def evaluationMapExtension {s : ℕ} (f : Fin s → O) : Derivation k B B →ₗ[B] (Fin s → B) where
  toFun D j := D (algebraMap O B (f j))
  map_add' D E := by funext j; simp
  map_smul' a D := by funext j; simp

theorem free_and_finite_of_extendedDerivations [IsLocalRing O] [IsNoetherianRing O] [IsDomain O] [IsLocalRing B] [IsDomain B]
    [IsLocalHom (algebraMap O B)] [Module.FaithfullyFlat O B]
    (TT : Submodule O (Derivation k O O)) (ext : Derivation k O O → Derivation k B B) (hext : GoodLocus.IsDerivationExtension TT ext)
    [Module.Free B (GoodLocus.extendedDerivations TT ext)] [Module.Finite B (GoodLocus.extendedDerivations TT ext)] :
    Module.Free O TT ∧ Module.Finite O TT := by
  classical
  have hinj : Function.Injective (algebraMap O B) := FaithfulSMul.algebraMap_injective O B
  set r := Module.finrank B (GoodLocus.extendedDerivations TT ext)
  set s := Nat.findGreatest (HasNondegenerateEvaluation TT) r
  have hgood : HasNondegenerateEvaluation TT s := Nat.findGreatest_spec (P := HasNondegenerateEvaluation TT) (Nat.zero_le r) (hasNondegenerateEvaluation_zero TT)
  have hmax : ¬ HasNondegenerateEvaluation TT (s + 1) := by
    intro h
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self s) (le_finrank_of_hasNondegenerateEvaluation hinj hext h) h
  obtain ⟨X, f, hdet⟩ := hgood
  have hev : Function.Injective (evaluationMap TT f) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro Y hY
    exact eq_zero_of_not_hasNondegenerateEvaluation_succ hmax hdet Y (fun j => congrFun hY j)
  have hfin : Module.Finite O TT := Module.Finite.of_injective (evaluationMap TT f) hev

  let Φ : B ⊗[O] TT →ₗ[B] Derivation k B B := (extensionLinearMap hext).liftBaseChange B
  have hcomp : ∀ x, evaluationMapExtension f (Φ x) = piScalarRight O B B (Fin s) ((evaluationMap TT f).baseChange B x) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul b Y =>
      funext j
      simp [Φ, evaluationMapExtension, evaluationMap, extensionLinearMap, hext.apply_algebraMap _ Y.2]
      rw [_root_.Algebra.smul_def, mul_comm]
    | add x y hx hy => simp only [map_add, hx, hy]
  have hbc : Function.Injective ((evaluationMap TT f).baseChange B) := by
    rw [LinearMap.baseChange_eq_ltensor]
    exact Module.Flat.lTensor_preserves_injective_linearMap _ hev
  have hΦ : Function.Injective Φ := by
    intro x y hxy
    apply hbc
    apply (piScalarRight O B B (Fin s)).injective
    rw [← hcomp, ← hcomp, hxy]
  have hrange : LinearMap.range Φ = GoodLocus.extendedDerivations TT ext := by
    simp only [Φ, LinearMap.range_liftBaseChange, GoodLocus.extendedDerivations]
    congr 1
    ext D
    simp only [SetLike.mem_coe, LinearMap.mem_range, Set.mem_image, extensionLinearMap, LinearMap.coe_mk, AddHom.coe_mk,
      Subtype.exists]
    constructor
    · rintro ⟨Y, hY, rfl⟩; exact ⟨Y, hY, rfl⟩
    · rintro ⟨Y, hY, rfl⟩; exact ⟨Y, hY, rfl⟩
  let e : B ⊗[O] TT ≃ₗ[B] GoodLocus.extendedDerivations TT ext :=
    (LinearEquiv.ofInjective Φ hΦ).trans (LinearEquiv.ofEq _ _ hrange)
  haveI : Module.Free B (B ⊗[O] TT) := Module.Free.of_equiv e.symm
  exact ⟨Foliation.AllRanks.Local.IndEtale.freeOfFaithfullyFlatFree O B TT this, hfin⟩

end Main

end Foliation.AllRanks.Local.Slicing
