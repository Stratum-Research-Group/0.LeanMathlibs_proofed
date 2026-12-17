import Desingularization.SemistableReduction.LogChartAlgebra.LogCharts
import Desingularization.SemistableReduction.LogChartAlgebra.UnitMonomialsAndSaturation
import Desingularization.SemistableReduction.LevelModels.SemistableReductionCriteria.LevelSemistableReduction
open scoped BigOperators
namespace Desingularization.SemistableReduction.LevelSubrings
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
universe u

noncomputable def monomialUnit {K : Type u} [Field K] {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : Kˣ := ∏ i, e i ^ a i

theorem monomialUnit_add {K : Type u} [Field K] {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) :
    monomialUnit e (a + b) = monomialUnit e a * monomialUnit e b := by
  unfold monomialUnit; rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ => by simp [zpow_add]

theorem monomialUnit_zero {K : Type u} [Field K] {r : ℕ} (e : Fin r → Kˣ) : monomialUnit e 0 = 1 := by
  simp [monomialUnit]

theorem monomialUnit_zsmul {K : Type u} [Field K] {r : ℕ} (e : Fin r → Kˣ) (n : ℤ) (a : Fin r → ℤ) :
    monomialUnit e (n • a) = monomialUnit e a ^ n := by
  unfold monomialUnit; rw [← Finset.prod_zpow]; exact Finset.prod_congr rfl fun i _ => by
    rw [← zpow_mul, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem monomialUnit_comp_addMonoidHom {K : Type u} [Field K] {r n : ℕ} (e : Fin r → Kˣ) (g : (Fin n → ℤ) →+ (Fin r → ℤ))
    (b : Fin n → ℤ) : monomialUnit (fun i => monomialUnit e (g (Pi.single i 1))) b = monomialUnit e (g b) := by
  conv_rhs => rw [← Finset.univ_sum_single b]
  rw [map_sum]
  have key : ∀ s : Finset (Fin n), monomialUnit e (∑ i ∈ s, g (Pi.single i (b i))) = ∏ i ∈ s, monomialUnit e (g (Pi.single i 1)) ^ b i := by
    intro s; induction s using Finset.induction_on with
    | empty => simp [monomialUnit_zero]
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.prod_insert hj, monomialUnit_add, ih]
      congr 1
      have : Pi.single j (b j) = b j • (Pi.single j 1 : Fin n → ℤ) := by
        ext l; by_cases h : l = j <;> simp [h]
      rw [this, map_zsmul, monomialUnit_zsmul]
  rw [key]; rfl

theorem prod_zpow_monomialUnit_symm_single {K : Type u} [Field K] {r : ℕ} (e : Fin r → Kˣ) (g : (Fin r → ℤ) ≃+ (Fin r → ℤ)) (b : Fin r → ℤ) :
    (∏ i, (fun i => monomialUnit e (g.symm (Pi.single i 1))) i ^ b i : Kˣ) = monomialUnit e (g.symm b) :=
  monomialUnit_comp_addMonoidHom e g.symm.toAddMonoidHom b

noncomputable def reindexLogCoord {k K : Type u} [Field k] [Field K] [Algebra k K] {R : Subalgebra k K} {πR : Set K}
    (C : Desingularization.LogRegularModels.LogCoordinates R πR) (g : (Fin C.r → ℤ) ≃+ (Fin C.r → ℤ)) : Desingularization.LogRegularModels.LogCoordinates R πR where
  r := C.r
  c := C.c
  d := C.d
  e := fun i => monomialUnit C.e (g.symm (Pi.single i 1))
  Q := C.Q.map g.toAddMonoidHom
  y := C.y
  W := C.W
  fg := C.fg.map _
  sat := by
    intro a n hn h
    rw [AddSubmonoid.mem_map_equiv] at h ⊢
    rw [map_nsmul] at h
    exact C.sat _ n hn h
  gen := by
    rw [AddSubmonoid.coe_map, ← AddMonoidHom.map_closure, C.gen]
    exact AddSubgroup.map_top_of_surjective _ g.surjective
  maxl := by
    rw [C.maxl]; congr 2; ext f; simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨a, ha, ha0, rfl⟩
      refine ⟨g a, (AddSubmonoid.mem_map_equiv).2 (by simpa using ha), fun h => ha0 (g.injective (by simpa using h)), ?_⟩
      rw [prod_zpow_monomialUnit_symm_single]; simp [monomialUnit]
    · rintro ⟨b, hb, hb0, rfl⟩
      refine ⟨g.symm b, (AddSubmonoid.mem_map_equiv).1 hb, fun h => hb0 (g.symm.injective (by simpa using h)), ?_⟩
      rw [prod_zpow_monomialUnit_symm_single]; rfl
  res := C.res
  sep := C.sep
  dim := C.dim
  bdry := by
    obtain ⟨a₀, h0, h1, h2⟩ := C.bdry
    refine ⟨g a₀, (AddSubmonoid.mem_map_equiv).2 (by simpa using h0), fun a ha => ?_, ?_⟩
    · obtain ⟨n, hn⟩ := h1 _ ((AddSubmonoid.mem_map_equiv).1 ha)
      exact ⟨n, (AddSubmonoid.mem_map_equiv).2 (by rw [map_sub, map_nsmul, AddEquiv.symm_apply_apply]; exact hn)⟩
    · rw [h2, prod_zpow_monomialUnit_symm_single]; simp [monomialUnit]

theorem mem_reindexLogCoord_monoid_iff {k K : Type u} [Field k] [Field K] [Algebra k K] {R : Subalgebra k K} {πR : Set K}
    (C : Desingularization.LogRegularModels.LogCoordinates R πR) (g : (Fin C.r → ℤ) ≃+ (Fin C.r → ℤ)) (a : Fin C.r → ℤ) :
    a ∈ (reindexLogCoord C g).Q ↔ g.symm a ∈ C.Q := AddSubmonoid.mem_map_equiv

theorem laurentMonomial_reindexLogCoord_monomialBase {k K : Type u} [Field k] [Field K] [Algebra k K] {R : Subalgebra k K} {πR : Set K}
    (C : Desingularization.LogRegularModels.LogCoordinates R πR) (g : (Fin C.r → ℤ) ≃+ (Fin C.r → ℤ)) (b : Fin C.r → ℤ) :
    laurentMonomial (reindexLogCoord C g).e b = laurentMonomial C.e (g.symm b) := by
  show ((∏ i, (fun i => monomialUnit C.e (g.symm (Pi.single i 1))) i ^ b i : Kˣ) : K) = _
  rw [prod_zpow_monomialUnit_symm_single]; rfl

theorem addMonoidHom_apply_eq_sum_smul_single {r r' : ℕ} (ψ : (Fin r → ℤ) →+ (Fin r' → ℤ)) (b : Fin r → ℤ) :
    ψ b = ∑ j, b j • ψ (Pi.single j 1) := by
  conv_lhs => rw [← Finset.univ_sum_single b]
  rw [map_sum]; refine Finset.sum_congr rfl fun j _ => ?_
  have : Pi.single j (b j) = b j • (Pi.single j 1 : Fin r → ℤ) := by
    ext l; by_cases h : l = j <;> simp [h]
  rw [this, map_zsmul]

theorem map_single_eq_zero_of_nonneg_map_eq_zero {r r' : ℕ} (ψ : (Fin r → ℤ) →+ (Fin r' → ℤ))
    (hsh : ∀ b b', (∀ i, 0 ≤ b i) → (∀ i, 0 ≤ b' i) → ψ b + ψ b' = 0 → ψ b = 0)
    (b : Fin r → ℤ) (hb : ∀ i, 0 ≤ b i) (h0 : ψ b = 0) (i : Fin r) (hi : b i ≠ 0) : ψ (Pi.single i 1) = 0 := by
  have hsplit : b = b i • (Pi.single i 1 : Fin r → ℤ) + (b - b i • Pi.single i 1) := by abel
  have hp : ∀ l, 0 ≤ (b i • (Pi.single i 1 : Fin r → ℤ)) l := fun l => by
    by_cases h : l = i <;> simp [h, hb i]
  have hq : ∀ l, 0 ≤ (b - b i • (Pi.single i 1 : Fin r → ℤ)) l := fun l => by
    by_cases h : l = i <;> simp [h, hb l]
  have := hsh _ _ hp hq (by rw [← map_add, ← hsplit, h0])
  rw [map_zsmul] at this
  exact (smul_eq_zero.mp this).resolve_left hi

theorem addMonoidHom_apply_eq_sum_support_smul_single {r r' : ℕ} (ψ : (Fin r → ℤ) →+ (Fin r' → ℤ)) (b : Fin r → ℤ) :
    ψ b = ∑ i : {j : Fin r // ψ (Pi.single j 1) ≠ 0}, b i • ψ (Pi.single i.1 1) := by
  rw [addMonoidHom_apply_eq_sum_smul_single, ← Finset.sum_filter_of_ne (p := fun j => ψ (Pi.single j 1) ≠ 0)]
  · exact Finset.sum_subtype _ (by simp) (fun j => b j • ψ (Pi.single j 1))
  · intro j _ h hz; apply h; rw [hz, smul_zero]

theorem eq_zero_of_map_eq_zero_of_map_single_ne_zero {r r' : ℕ} (ψ : (Fin r → ℤ) →+ (Fin r' → ℤ))
    (hk : ∀ b, ψ b = 0 → b ∈ AddSubgroup.closure {b' | (∀ i, 0 ≤ b' i) ∧ ψ b' = 0})
    (hsh : ∀ b b', (∀ i, 0 ≤ b i) → (∀ i, 0 ≤ b' i) → ψ b + ψ b' = 0 → ψ b = 0)
    (b : Fin r → ℤ) (h0 : ψ b = 0) (j : Fin r) (hj : ψ (Pi.single j 1) ≠ 0) : b j = 0 := by
  have hm := hk b h0
  clear h0
  induction hm using AddSubgroup.closure_induction with
  | mem x hx =>
    by_contra hne; exact hj (map_single_eq_zero_of_nonneg_map_eq_zero ψ hsh x hx.1 hx.2 j hne)
  | zero => rfl
  | add x y _ _ ihx ihy => simp [ihx, ihy]
  | neg x _ ih => simp [ih]

theorem exists_addEquiv_range_nonneg_iff_nonneg {r r' : ℕ} (ψ : (Fin r → ℤ) →+ (Fin r' → ℤ)) (hs : Function.Surjective ψ)
    (hk : ∀ b, ψ b = 0 → b ∈ AddSubgroup.closure {b' | (∀ i, 0 ≤ b' i) ∧ ψ b' = 0})
    (hsh : ∀ b b', (∀ i, 0 ≤ b i) → (∀ i, 0 ≤ b' i) → ψ b + ψ b' = 0 → ψ b = 0) :
    ∃ g : (Fin r' → ℤ) ≃+ (Fin r' → ℤ), (∀ x, (∃ b, (∀ i, 0 ≤ b i) ∧ ψ b = x) ↔ ∀ i, 0 ≤ g x i) ∧
      g (ψ (fun _ => 1)) = fun _ => 1 := by
  classical
  set ι := {j : Fin r // ψ (Pi.single j 1) ≠ 0}
  let w : ι → (Fin r' → ℤ) := fun i => ψ (Pi.single i.1 1)
  have hli : LinearIndependent ℤ w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    let b : Fin r → ℤ := fun j => if h : ψ (Pi.single j 1) ≠ 0 then c ⟨j, h⟩ else 0
    have hb : ψ b = 0 := by
      calc ψ b = ∑ i, c i • w i := by
            rw [addMonoidHom_apply_eq_sum_support_smul_single]; refine Finset.sum_congr rfl fun l _ => ?_
            simp [b, l.2, w]
        _ = 0 := hc
    have := eq_zero_of_map_eq_zero_of_map_single_ne_zero ψ hk hsh b hb i.1 i.2
    simpa [b, i.2] using this
  have hsp : ⊤ ≤ Submodule.span ℤ (Set.range w) := by
    intro x _
    obtain ⟨b, rfl⟩ := hs x
    rw [addMonoidHom_apply_eq_sum_support_smul_single]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let bs := Module.Basis.mk hli hsp
  have hbs : ∀ i, bs i = w i := fun i => by simp [bs]
  let ε : ι ≃ Fin r' := bs.indexEquiv (Pi.basisFun ℤ (Fin r'))
  let g : (Fin r' → ℤ) ≃+ (Fin r' → ℤ) :=
    (bs.equivFun.trans (LinearEquiv.funCongrLeft ℤ ℤ ε.symm)).toAddEquiv
  have hg : ∀ x k, g x k = bs.repr x (ε.symm k) := fun x k => rfl
  have hrep : ∀ b : Fin r → ℤ, bs.repr (ψ b) = fun i : ι => b i.1 := by
    intro b
    have : ψ b = ∑ i, (fun i : ι => b i.1) i • bs i := by
      rw [addMonoidHom_apply_eq_sum_support_smul_single]; refine Finset.sum_congr rfl fun l _ => ?_; rw [hbs]
    rw [this, Module.Basis.repr_sum_self]
  refine ⟨g, fun x => ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨b, hb, rfl⟩ k
    rw [hg, hrep]; exact hb _
  · intro hx
    refine ⟨fun j => if h : ψ (Pi.single j 1) ≠ 0 then bs.repr x ⟨j, h⟩ else 0, ?_, ?_⟩
    · intro j; dsimp only; split_ifs with h
      · have := hx (ε ⟨j, h⟩); rw [hg] at this; simpa using this
      · exact le_rfl
    · rw [addMonoidHom_apply_eq_sum_support_smul_single]
      conv_rhs => rw [← bs.sum_repr x]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp [l.2, hbs, w]
  · funext k; rw [hg, hrep]

end Desingularization.SemistableReduction.LevelSubrings
