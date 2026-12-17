import Desingularization.FunctorialResolution.FormalTubes.RowMinors
universe u

open TensorProduct

namespace Desingularization.FunctorialResolution.FormalTubes

section
variable {S : Type*} [CommRing S]

theorem rowMinorsIdeal_mono {N p : ℕ} {P Q : (Fin N → S) → Prop} (h : ∀ t, P t → Q t) :
    rowMinorsIdeal P p ≤ rowMinorsIdeal Q p := by
  classical
  apply Ideal.span_mono
  rintro x ⟨r, c, hr, rfl⟩
  exact ⟨r, c, fun a => h _ (hr a), rfl⟩

private theorem multilinear_mem_of_mem_span {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup V] [Module S V] (f : MultilinearMap (RingHom.id S) (fun _ : ι => V) S) (I : Ideal S) (G : Set V)
    (hG : ∀ r : ι → V, (∀ i, r i ∈ G) → f r ∈ I) (r : ι → V) (hr : ∀ i, r i ∈ Submodule.span S G) :
    f r ∈ I := by
  suffices key : ∀ T : Finset ι, ∀ r : ι → V, (∀ i ∈ T, r i ∈ Submodule.span S G) →
      (∀ i ∉ T, r i ∈ G) → f r ∈ I from
    key Finset.univ r (fun i _ => hr i) (fun i hi => absurd (Finset.mem_univ i) hi)
  intro T
  induction T using Finset.induction_on with
  | empty => exact fun r _ h => hG r fun i => h i (Finset.notMem_empty i)
  | @insert a T ha ih =>
    intro r hspan hrest
    have hra : r a ∈ Submodule.span S G := hspan a (Finset.mem_insert_self a T)
    have hupd : ∀ v ∈ Submodule.span S G, f (Function.update r a v) ∈ I := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem v hv =>
        apply ih
        · intro i hi
          have hne : i ≠ a := fun h => ha (h ▸ hi)
          rw [Function.update_of_ne hne]
          exact hspan i (Finset.mem_insert_of_mem hi)
        · intro i hi
          by_cases hia : i = a
          · subst hia; rw [Function.update_self]; exact hv
          · rw [Function.update_of_ne hia]
            exact hrest i (by simp [hia, hi])
      | zero => rw [f.map_update_zero]; exact I.zero_mem
      | add x y _ _ hx hy => rw [f.map_update_add]; exact I.add_mem hx hy
      | smul t x _ hx => rw [f.map_update_smul, smul_eq_mul]; exact I.mul_mem_left t hx
    have := hupd (r a) hra
    rwa [Function.update_eq_self] at this

theorem rowMinorsIdeal_span_le {N p : ℕ} (G : Set (Fin N → S)) :
    rowMinorsIdeal (fun t => t ∈ Submodule.span S G) p ≤ rowMinorsIdeal (fun t => t ∈ G) p := by
  classical
  rw [rowMinorsIdeal, Ideal.span_le]
  rintro x ⟨r, c, hr, rfl⟩
  let f : MultilinearMap (RingHom.id S) (fun _ : Fin p => Fin N → S) S :=
    (Matrix.detRowAlternating (n := Fin p) (R := S)).toMultilinearMap.compLinearMap
      (fun _ => LinearMap.funLeft S S c)
  have hf : ∀ r' : Fin p → Fin N → S, f r' = (Matrix.of fun a b => r' a (c b)).det := fun _ => rfl
  rw [← hf]
  exact multilinear_mem_of_mem_span f _ G
    (fun r' hr' => by rw [hf]; exact det_submatrix_mem_rowMinorsIdeal r' c hr') r hr

end

section
variable {R R' M : Type*} [CommRing R] [CommRing R'] [Algebra R R'] [AddCommGroup M] [Module R M]

theorem algebraMap_smul_one_tmul (t : R) (x : M) :
    algebraMap R R' t • ((1 : R') ⊗ₜ[R] x) = (1 : R') ⊗ₜ[R] (t • x) := by
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, Algebra.algebraMap_eq_smul_one,
    TensorProduct.smul_tmul]

def baseChangeRelations (R R' : Type*) {M : Type*} [CommRing R] [CommRing R'] [Algebra R R'] [AddCommGroup M]
    [Module R M] {n : ℕ} (m : Fin n → M) : Set (Fin n → R') :=
  {g | ∃ k : Fin n → R, ∑ i, k i • m i = 0 ∧ g = fun i => algebraMap R R' (k i)}

private def coeffMap (R R' : Type*) [CommRing R] [CommRing R'] [Algebra R R'] (n : ℕ) :
    R' ⊗[R] (Fin n → R) →ₗ[R] (Fin n → R') :=
  TensorProduct.lift (LinearMap.mk₂ R (fun (a : R') (t : Fin n → R) i => a * algebraMap R R' (t i))
    (fun a b t => by funext i; simp [add_mul])
    (fun c a t => by funext i; simp [Algebra.smul_def, mul_assoc])
    (fun a t u => by funext i; simp [mul_add])
    (fun c a t => by funext i; simp [Algebra.smul_def]; ring))

private theorem coeffMap_tmul (R R' : Type*) [CommRing R] [CommRing R'] [Algebra R R'] (n : ℕ)
    (a : R') (t : Fin n → R) : coeffMap R R' n (a ⊗ₜ t) = fun i => a * algebraMap R R' (t i) := rfl

theorem relation_mem_span_baseChangeRelations {n : ℕ} (m : Fin n → M) (hm : Submodule.span R (Set.range m) = ⊤)
    (s : Fin n → R') (hs : ∑ i, s i • ((1 : R') ⊗ₜ[R] m i) = 0) :
    s ∈ Submodule.span R' (baseChangeRelations R R' m) := by
  classical
  let g : (Fin n → R) →ₗ[R] M := Fintype.linearCombination R m
  have hg : Function.Surjective g := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hm]
  have hex := lTensor_exact R' (LinearMap.exact_subtype_ker_map g) hg
  let z : R' ⊗[R] (Fin n → R) := ∑ i, s i ⊗ₜ[R] (Pi.single i (1 : R))
  have hz : (g.lTensor R') z = 0 := by
    simp only [z, map_sum, LinearMap.lTensor_tmul, g, Fintype.linearCombination_apply_single, one_smul]
    rw [← hs]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  obtain ⟨w, hw⟩ := (hex z).1 hz
  have hs' : coeffMap R R' n z = s := by
    funext j
    simp only [z, map_sum, coeffMap_tmul, Finset.sum_apply, Pi.single_apply]
    simp
  rw [← hs', ← hw]
  clear hw
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul a k =>
    rw [LinearMap.lTensor_tmul, coeffMap_tmul]
    have hk : (fun i => algebraMap R R' ((k : Fin n → R) i)) ∈ baseChangeRelations R R' m := by
      refine ⟨k, ?_, rfl⟩
      have h0 : Fintype.linearCombination R m (k : Fin n → R) = 0 := LinearMap.mem_ker.1 k.2
      rwa [Fintype.linearCombination_apply] at h0
    have : (fun i => a * algebraMap R R' ((LinearMap.ker g).subtype k i)) =
        a • (fun i => algebraMap R R' ((k : Fin n → R) i)) := by
      funext i; simp
    rw [this]
    exact Submodule.smul_mem _ a (Submodule.subset_span hk)
  | add x y hx hy => rw [map_add, map_add]; exact Submodule.add_mem _ hx hy

theorem rowMinorsIdeal_baseChangeRelations_le {n p : ℕ} (m : Fin n → M) :
    rowMinorsIdeal (fun t => t ∈ baseChangeRelations R R' m) p ≤
      (rowMinorsIdeal (fun t : Fin n → R => ∑ i, t i • m i = 0) p).map (algebraMap R R') := by
  classical
  rw [rowMinorsIdeal, Ideal.span_le]
  rintro x ⟨r, c, hr, rfl⟩
  choose K hK0 hKeq using hr
  have : (Matrix.of fun a b => r a (c b)) =
      (algebraMap R R').mapMatrix (Matrix.of fun a b => K a (c b)) := by
    ext a b; simp [hKeq]
  rw [SetLike.mem_coe, this, ← RingHom.map_det]
  exact Ideal.mem_map_of_mem _ (det_submatrix_mem_rowMinorsIdeal _ c hK0)

theorem map_rowMinorsIdeal_le {n p : ℕ} (m : Fin n → M) :
    (rowMinorsIdeal (fun t : Fin n → R => ∑ i, t i • m i = 0) p).map (algebraMap R R') ≤
      rowMinorsIdeal (fun t : Fin n → R' => ∑ i, t i • ((1 : R') ⊗ₜ[R] m i) = 0) p := by
  classical
  rw [rowMinorsIdeal, Ideal.map_span, Ideal.span_le]
  rintro _ ⟨x, ⟨k, c, hk, rfl⟩, rfl⟩
  rw [SetLike.mem_coe, RingHom.map_det]
  have : (algebraMap R R').mapMatrix (Matrix.of fun a b => k a (c b)) =
      Matrix.of fun a b => (fun i => algebraMap R R' (k a i)) (c b) := by
    ext a b; simp
  rw [this]
  refine det_submatrix_mem_rowMinorsIdeal (fun a i => algebraMap R R' (k a i)) c fun a => ?_
  simp only [algebraMap_smul_one_tmul]
  rw [← TensorProduct.tmul_sum, hk a, TensorProduct.tmul_zero]

end

theorem fittingIdeal_baseChange : FittingIdealBaseChange.{u} := by
  intro R R' M _ _ _ _ _ j hM
  obtain ⟨n, m, hm⟩ := (Submodule.fg_iff_exists_fin_generating_family).1 hM.fg_top
  have hone : ∀ x : M, (1 : R') ⊗ₜ[R] x ∈
      Submodule.span R' (Set.range fun i => (1 : R') ⊗ₜ[R] m i) := by
    intro x
    have hx : x ∈ Submodule.span R (Set.range m) := hm ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact Submodule.subset_span ⟨i, rfl⟩
    | zero => rw [TensorProduct.tmul_zero]; exact Submodule.zero_mem _
    | add y z _ _ hy hz => rw [TensorProduct.tmul_add]; exact Submodule.add_mem _ hy hz
    | smul t y _ hy => rw [← algebraMap_smul_one_tmul]; exact Submodule.smul_mem _ _ hy
  have hspan : Submodule.span R' (Set.range fun i => (1 : R') ⊗ₜ[R] m i) = ⊤ := by
    rw [eq_top_iff]
    rintro z -
    induction z using TensorProduct.induction_on with
    | zero => exact Submodule.zero_mem _
    | tmul a x =>
      have : a ⊗ₜ[R] x = a • ((1 : R') ⊗ₜ[R] x) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [this]; exact Submodule.smul_mem _ _ (hone x)
    | add x y hx hy => exact Submodule.add_mem _ hx hy
  rw [fittingIdeal_eq_minorsIdeal_of_span_eq_top R' (R' ⊗[R] M) j n _ hspan,
    fittingIdeal_eq_minorsIdeal_of_span_eq_top R M j n m hm,
    minorsIdeal_eq_rowMinorsIdeal, minorsIdeal_eq_rowMinorsIdeal]
  refine le_antisymm ?_ (map_rowMinorsIdeal_le m)
  calc _ ≤ rowMinorsIdeal (fun t => t ∈ Submodule.span R' (baseChangeRelations R R' m)) (n - j) :=
        rowMinorsIdeal_mono fun t ht => relation_mem_span_baseChangeRelations m hm t ht
    _ ≤ rowMinorsIdeal (fun t => t ∈ baseChangeRelations R R' m) (n - j) := rowMinorsIdeal_span_le _
    _ ≤ _ := rowMinorsIdeal_baseChangeRelations_le m

end Desingularization.FunctorialResolution.FormalTubes
