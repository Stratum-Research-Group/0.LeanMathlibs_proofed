import Desingularization.WeakFactorization.GoodToricPoint.ExtendedMonoidSplitting
import Desingularization.Statements
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.ToricPointMonoids
open Desingularization.SemistableReduction.BallFamilies Desingularization.WeakFactorization.GoodToricPoint

variable {n f : ℕ} {jj : Fin f → Fin n} {uu : Fin f → (Fin n → ℤ)}

theorem extendedMonoid_saturated (hu : ∀ i i', uu i (jj i') = if i = i' then 1 else 0) {Q0 : AddSubmonoid (Fin n → ℤ)}
    (hfree : ∀ q ∈ Q0, ∀ i, q (jj i) = 0) (hsat : ∀ a, ∀ m : ℕ, 0 < m → m • a ∈ Q0 → a ∈ Q0)
    (a : Fin n → ℤ) (m : ℕ) (hm : 0 < m) (h : m • a ∈ extendedMonoid Q0 uu) : a ∈ extendedMonoid Q0 uu := by
  rw [mem_extendedMonoid_iff hu hfree] at h ⊢
  obtain ⟨h1, h2⟩ := h
  refine ⟨hsat _ m hm (by rw [← map_nsmul]; exact h1), fun i => ?_⟩
  have hi := h2 i
  rw [Pi.smul_apply, nsmul_eq_mul] at hi
  by_contra hc
  replace hc := not_le.mp hc
  have : (m : ℤ) * a (jj i) < 0 := mul_neg_of_pos_of_neg (by exact_mod_cast hm) hc
  linarith

theorem extendedMonoid_fg {Q0 : AddSubmonoid (Fin n → ℤ)} (hfg : Q0.FG) : (extendedMonoid Q0 uu).FG := by
  obtain ⟨s, hs, hfin⟩ := (AddSubmonoid.fg_iff Q0).1 hfg
  refine (AddSubmonoid.fg_iff _).2 ⟨s ∪ Set.range uu, ?_, hfin.union (Set.finite_range _)⟩
  rw [AddSubmonoid.closure_union, hs]
  rfl

theorem le_extendedMonoid (Q0 : AddSubmonoid (Fin n → ℤ)) : Q0 ≤ extendedMonoid Q0 uu := by
  show Q0 ≤ Q0 ⊔ AddSubmonoid.closure (Set.range uu)
  exact le_sup_left

theorem unitVector_mem_extendedMonoid (Q0 : AddSubmonoid (Fin n → ℤ)) (i : Fin f) : uu i ∈ extendedMonoid Q0 uu := by
  exact AddSubmonoid.mem_sup_right (AddSubmonoid.subset_closure ⟨i, rfl⟩)

theorem extendedMonoid_order_unit (hu : ∀ i i', uu i (jj i') = if i = i' then 1 else 0) {Q0 : AddSubmonoid (Fin n → ℤ)}
    (hfree : ∀ q ∈ Q0, ∀ i, q (jj i) = 0) {a₀ : Fin n → ℤ} (ha₀ : a₀ ∈ Q0)
    (hunit : ∀ a ∈ Q0, ∃ N : ℕ, N • a₀ - a ∈ Q0) :
    a₀ + ∑ i, uu i ∈ extendedMonoid Q0 uu ∧ ∀ a ∈ extendedMonoid Q0 uu, ∃ N : ℕ, N • (a₀ + ∑ i, uu i) - a ∈ extendedMonoid Q0 uu := by
  have hsum : (∑ i, uu i) ∈ extendedMonoid Q0 uu :=
    AddSubmonoid.sum_mem _ (fun i _ => unitVector_mem_extendedMonoid Q0 i)
  have ha₀' : a₀ ∈ extendedMonoid Q0 uu := le_extendedMonoid Q0 ha₀
  refine ⟨AddSubmonoid.add_mem _ ha₀' hsum, fun a ha => ?_⟩
  have hfa₀ : freeProjection jj uu a₀ = a₀ := freeProjection_of_free (hfree a₀ ha₀)
  rw [mem_extendedMonoid_iff hu hfree] at ha
  obtain ⟨hp, hnn⟩ := ha
  obtain ⟨N, hN⟩ := hunit _ hp
  refine ⟨N + ∑ i, (a (jj i)).toNat, ?_⟩
  rw [mem_extendedMonoid_iff hu hfree]
  refine ⟨?_, fun i' => ?_⟩
  · have hproj : freeProjection jj uu ((N + ∑ i, (a (jj i)).toNat) • (a₀ + ∑ i, uu i) - a)
        = (∑ i, (a (jj i)).toNat) • a₀ + (N • a₀ - freeProjection jj uu a) := by
      rw [map_sub, map_nsmul, map_add, map_sum, hfa₀]
      simp only [freeProjection_unitVector hu, Finset.sum_const_zero, add_zero]
      rw [add_nsmul]
      abel
    rw [hproj]
    exact AddSubmonoid.add_mem _ (AddSubmonoid.nsmul_mem _ ha₀ _) hN
  · have h0 : a₀ (jj i') = 0 := hfree a₀ ha₀ i'
    have h1 : (∑ i, uu i) (jj i') = 1 := by
      rw [Finset.sum_apply]
      simp [hu]
    have hle : a (jj i') ≤ ((∑ i, (a (jj i)).toNat : ℕ) : ℤ) := by
      calc a (jj i') ≤ ((a (jj i')).toNat : ℤ) := Int.self_le_toNat _
        _ ≤ ((∑ i, (a (jj i)).toNat : ℕ) : ℤ) := by
          exact_mod_cast Finset.single_le_sum (f := fun i => (a (jj i)).toNat)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i')
    rw [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, h0, h1, zero_add, nsmul_eq_mul, mul_one,
      Nat.cast_add]
    push_cast at hle ⊢
    have : (0 : ℤ) ≤ N := Int.natCast_nonneg N
    linarith

theorem split_of_no_free_part (M : AddSubmonoid (Fin n → ℤ)) (hfg : M.FG) (hsat : ∀ a, ∀ m : ℕ, 0 < m → m • a ∈ M → a ∈ M) :
    ∃ (r : ℕ) (ψ : AddSubgroup.closure (M : Set (Fin n → ℤ)) ≃+ (Fin r → ℤ) × (Fin 0 → ℤ))
      (Q'' : AddSubmonoid (Fin r → ℤ)), Q''.FG ∧ Desingularization.SemistableReduction.BallFamilies.IsSaturated Q'' ∧ AddSubgroup.closure (Q'' : Set (Fin r → ℤ)) = ⊤ ∧
      ∀ x : AddSubgroup.closure (M : Set (Fin n → ℤ)), (x : Fin n → ℤ) ∈ M ↔ (ψ x).1 ∈ Q'' := by
  set H := AddSubgroup.closure (M : Set (Fin n → ℤ)) with hH
  let B := Submodule.basisOfPid (Pi.basisFun ℤ (Fin n)) (AddSubgroup.toIntSubmodule H)
  let ψ₀ : H ≃+ (Fin B.1 → ℤ) := B.2.equivFun.toAddEquiv
  let MH : AddSubmonoid H := M.comap H.subtype
  have hMHfg : MH.FG := by
    rw [← AddMonoid.fg_iff_addSubmonoid_fg] at hfg ⊢
    let g : M →+ MH :=
      { toFun := fun x => ⟨⟨x.1, AddSubgroup.subset_closure x.2⟩, x.2⟩
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    exact AddMonoid.fg_of_surjective g (fun y => ⟨⟨y.1.1, y.2⟩, rfl⟩)
  have hmem : ∀ x : H, ψ₀ x ∈ MH.map ψ₀.toAddMonoidHom ↔ (x : Fin n → ℤ) ∈ M := by
    intro x
    rw [AddSubmonoid.mem_map_equiv]
    simp [MH]
  refine ⟨B.1, ψ₀.trans AddEquiv.prodUnique.symm, MH.map ψ₀.toAddMonoidHom, hMHfg.map _, ?_, ?_, ?_⟩
  · intro a m hm ha
    rw [← ψ₀.apply_symm_apply a, hmem] at ⊢
    rw [← ψ₀.apply_symm_apply a, ← map_nsmul, hmem] at ha
    exact hsat _ m hm (by simpa using ha)
  · have hcl : AddSubgroup.closure (MH : Set H) = ⊤ := AddSubgroup.closure_closure_coe_preimage
    rw [AddSubmonoid.coe_map, ← AddMonoidHom.map_closure, hcl]
    exact AddSubgroup.map_top_of_surjective _ ψ₀.surjective
  · intro x
    simp only [AddEquiv.trans_apply, AddEquiv.prodUnique_symm_apply]
    exact (hmem x).symm

end Desingularization.WeakFactorization.ToricPointMonoids
