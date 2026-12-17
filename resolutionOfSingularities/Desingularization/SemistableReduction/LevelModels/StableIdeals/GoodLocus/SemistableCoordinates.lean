import Desingularization.SemistableReduction.LevelModels.ChartPresentations.ChainFamilies.SncCutLogCoordinates
import Desingularization.SemistableReduction.LevelModels.RationalCones.MonomialUnit
open scoped BigOperators
namespace Desingularization.SemistableReduction.LevelSubrings
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.SingularLocusIdeals
universe u
variable {kk K : Type u} [Field kk] [Field K] [Algebra kk K]

def shearAddEquiv {r : ℕ} (j₀ : Fin r) : (Fin r → ℤ) ≃+ (Fin r → ℤ) where
  toFun b := fun i => if i = j₀ then b j₀ else b i + b j₀
  invFun b := fun i => if i = j₀ then b j₀ else b i - b j₀
  left_inv b := by
    ext i
    by_cases h : i = j₀ <;> simp [h]
  right_inv b := by
    ext i
    by_cases h : i = j₀ <;> simp [h]
  map_add' b b' := by
    ext i
    by_cases h : i = j₀
    · simp [h]
    · simp only [Pi.add_apply, if_neg h]; ring

theorem exists_logCoord_with_uniformizer_of_semistable {ϖ : K} {S : Subalgebra kk K} (h : IsSemistableAt ϖ S) (hv : ϖ ∈ Desingularization.LogRegularModels.nonUnits S) :
    ∃ (c : Desingularization.LogRegularModels.LogCoordinates S (Desingularization.LogRegularModels.spanIn S {ϖ})) (j₀ : Fin c.r), (c.e j₀ : K) = ϖ := by
  obtain ⟨C, -, hu⟩ := h
  have hr : 0 < C.r := by
    by_contra hn
    have h0 : C.r = 0 := by omega
    haveI : IsEmpty (Fin C.r) := by rw [h0]; infer_instance
    rw [Finset.univ_eq_empty, Finset.prod_empty, inv_one, mul_one] at hu
    exact hv.2 hu
  set u : K := ϖ * (∏ i, (C.e i : K))⁻¹ with hudef
  let uU : Kˣ := Units.mk0 u hu.2.1
  let i₁ : Fin C.r := ⟨0, hr⟩
  let m : Fin C.r → Kˣ := Pi.mulSingle i₁ uU
  let e' : Fin C.r → Kˣ := fun i => m i * C.e i
  have hzU : ∀ z : ℤ, ((uU ^ z : Kˣ) : K) ∈ S := fun z => by
    rw [Units.val_zpow_eq_zpow_val]; exact zpow_mem_of_isUnitIn hu z
  have hmono : ∀ a : Fin C.r → ℤ, ((∏ i, e' i ^ a i : Kˣ) : K) = ((uU ^ a i₁ : Kˣ) : K) * ((∏ i, C.e i ^ a i : Kˣ) : K) := by
    intro a
    rw [← Units.val_mul]
    congr 1
    have h1 : (∏ i, e' i ^ a i) = (∏ i, m i ^ a i) * ∏ i, C.e i ^ a i := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => mul_zpow _ _ _
    rw [h1]
    congr 1
    rw [Finset.prod_eq_single i₁]
    · simp [m]
    · intro j _ hj; simp [m, Pi.mulSingle_eq_of_ne hj]
    · intro hh; exact absurd (Finset.mem_univ _) hh
  have hmono' : ∀ a : Fin C.r → ℤ, ((∏ i, C.e i ^ a i : Kˣ) : K) = ((uU ^ (-a i₁) : Kˣ) : K) * ((∏ i, e' i ^ a i : Kˣ) : K) := by
    intro a
    rw [hmono, ← mul_assoc, ← Units.val_mul, ← zpow_add]
    simp
  have hmaxl : Desingularization.LogRegularModels.nonUnits S = Desingularization.LogRegularModels.spanIn S ({f | ∃ a ∈ C.Q, a ≠ 0 ∧ f = ((∏ i, e' i ^ a i : Kˣ) : K)} ∪ Set.range C.y) := by
    rw [C.maxl]
    apply Set.Subset.antisymm
    · apply spanIn_subset_spanIn_of_forall_mul
      rintro x (⟨a, ha, ha0, rfl⟩ | ⟨l, rfl⟩)
      · exact ⟨_, hzU (-a i₁), _, Or.inl ⟨a, ha, ha0, rfl⟩, hmono' a⟩
      · exact ⟨1, S.one_mem, _, Or.inr ⟨l, rfl⟩, (one_mul _).symm⟩
    · apply spanIn_subset_spanIn_of_forall_mul
      rintro x (⟨a, ha, ha0, rfl⟩ | ⟨l, rfl⟩)
      · exact ⟨_, hzU (a i₁), _, Or.inl ⟨a, ha, ha0, rfl⟩, hmono a⟩
      · exact ⟨1, S.one_mem, _, Or.inr ⟨l, rfl⟩, (one_mul _).symm⟩
  have hbdry : ∃ a₀ ∈ C.Q, (∀ a ∈ C.Q, ∃ n : ℕ, n • a₀ - a ∈ C.Q) ∧
      Desingularization.LogRegularModels.radical S (Desingularization.LogRegularModels.spanIn S {ϖ}) = Desingularization.LogRegularModels.radical S {((∏ i, e' i ^ a₀ i : Kˣ) : K)} := by
    obtain ⟨a₀, ha₀, hn, hrad⟩ := C.bdry
    refine ⟨a₀, ha₀, hn, ?_⟩
    rw [hrad]
    apply radical_congr_of_spanIn_eq
    apply Set.Subset.antisymm
    · apply spanIn_subset_spanIn_of_forall_mul
      rintro x rfl
      exact ⟨_, hzU (-a₀ i₁), _, rfl, hmono' a₀⟩
    · apply spanIn_subset_spanIn_of_forall_mul
      rintro x rfl
      exact ⟨_, hzU (a₀ i₁), _, rfl, hmono a₀⟩
  let Cc : Desingularization.LogRegularModels.LogCoordinates S (Desingularization.LogRegularModels.spanIn S {ϖ}) := { C with e := e', maxl := hmaxl, bdry := hbdry }
  refine ⟨reindexLogCoord Cc (shearAddEquiv i₁).symm, i₁, ?_⟩
  show ((monomialUnit e' ((shearAddEquiv i₁) (Pi.single i₁ 1)) : Kˣ) : K) = ϖ
  have h1 : (shearAddEquiv i₁) (Pi.single i₁ 1) = fun _ => (1 : ℤ) := by
    ext i
    show (if i = i₁ then (Pi.single i₁ (1 : ℤ) : Fin C.r → ℤ) i₁ else (Pi.single i₁ (1 : ℤ) : Fin C.r → ℤ) i + (Pi.single i₁ (1 : ℤ) : Fin C.r → ℤ) i₁) = 1
    by_cases h : i = i₁ <;> simp [h]
  rw [h1]
  show ((∏ i, e' i ^ (1 : ℤ) : Kˣ) : K) = ϖ
  rw [hmono (fun _ => 1)]
  simp only [zpow_one, Units.coe_prod]
  show u * ∏ i, (C.e i : K) = ϖ
  rw [hudef, mul_assoc, inv_mul_cancel₀, mul_one]
  exact Finset.prod_ne_zero_iff.2 fun i _ => (C.e i).ne_zero

end Desingularization.SemistableReduction.LevelSubrings
