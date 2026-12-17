import Desingularization.SemistableReduction.SeriesFamilies.TorificChartMonoid
import Desingularization.Statements
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.GoodToricPoint
open Desingularization.SemistableReduction.BallFamilies

variable {n f : ℕ} (jj : Fin f → Fin n) (uu : Fin f → (Fin n → ℤ))

def freeProjection : (Fin n → ℤ) →+ (Fin n → ℤ) where
  toFun x := x - ∑ i, x (jj i) • uu i
  map_zero' := by simp
  map_add' x y := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]; abel

theorem freeProjection_apply (x : Fin n → ℤ) : freeProjection jj uu x = x - ∑ i, x (jj i) • uu i := rfl

def extendedMonoid (Q0 : AddSubmonoid (Fin n → ℤ)) (uu : Fin f → (Fin n → ℤ)) : AddSubmonoid (Fin n → ℤ) :=
  Q0 ⊔ AddSubmonoid.closure (Set.range uu)

variable {jj uu}

theorem freeProjection_of_free {x : Fin n → ℤ} (hx : ∀ i, x (jj i) = 0) : freeProjection jj uu x = x := by
  rw [freeProjection_apply]
  simp [hx]

theorem sum_smul_unitVector_apply (hu : ∀ i i', uu i (jj i') = if i = i' then 1 else 0) (c : Fin f → ℤ) (i' : Fin f) :
    (∑ i, c i • uu i) (jj i') = c i' := by
  rw [Finset.sum_apply]
  simp [hu]

theorem freeProjection_unitVector (hu : ∀ i i', uu i (jj i') = if i = i' then 1 else 0) (i : Fin f) : freeProjection jj uu (uu i) = 0 := by
  rw [freeProjection_apply]
  simp [hu, ite_smul]

theorem freeProjection_eq_zero_of_mem_closure_unitVectors (hu : ∀ i i', uu i (jj i') = if i = i' then 1 else 0) {z : Fin n → ℤ}
    (hz : z ∈ AddSubmonoid.closure (Set.range uu)) : freeProjection jj uu z = 0 ∧ ∀ i, 0 ≤ z (jj i) := by
  induction hz using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    refine ⟨freeProjection_unitVector hu k, fun i => ?_⟩
    rw [hu]
    split_ifs <;> norm_num
  | zero => exact ⟨map_zero _, fun i => le_rfl⟩
  | add x y _ _ ihx ihy =>
    refine ⟨by rw [map_add, ihx.1, ihy.1, add_zero], fun i => ?_⟩
    simp only [Pi.add_apply]
    exact add_nonneg (ihx.2 i) (ihy.2 i)

theorem mem_extendedMonoid_iff (hu : ∀ i i', uu i (jj i') = if i = i' then 1 else 0) {Q0 : AddSubmonoid (Fin n → ℤ)}
    (hfree : ∀ q ∈ Q0, ∀ i, q (jj i) = 0) (x : Fin n → ℤ) :
    x ∈ extendedMonoid Q0 uu ↔ freeProjection jj uu x ∈ Q0 ∧ ∀ i, 0 ≤ x (jj i) := by
  constructor
  · intro hx
    obtain ⟨y, hy, z, hz, rfl⟩ := AddSubmonoid.mem_sup.1 hx
    obtain ⟨hz0, hzpos⟩ := freeProjection_eq_zero_of_mem_closure_unitVectors hu hz
    refine ⟨?_, fun i => ?_⟩
    · rw [map_add, hz0, add_zero, freeProjection_of_free (hfree y hy)]
      exact hy
    · simp only [Pi.add_apply, hfree y hy i, zero_add]
      exact hzpos i
  · rintro ⟨hp, hpos⟩
    refine AddSubmonoid.mem_sup.2 ⟨freeProjection jj uu x, hp, ∑ i, x (jj i) • uu i, ?_, ?_⟩
    · refine AddSubmonoid.sum_mem _ fun i _ => ?_
      have h0 : x (jj i) = ((x (jj i)).toNat : ℤ) := (Int.toNat_of_nonneg (hpos i)).symm
      rw [h0, natCast_zsmul]
      exact AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (Set.mem_range_self (f := uu) i)) _
    · rw [freeProjection_apply, sub_add_cancel]

theorem split_extendedMonoid (Q0 : AddSubmonoid (Fin n → ℤ)) (hu : ∀ i i', uu i (jj i') = if i = i' then 1 else 0)
    (hfg : Q0.FG) (hsat : ∀ a, ∀ m : ℕ, 0 < m → m • a ∈ Q0 → a ∈ Q0)
    (hfree : ∀ q ∈ Q0, ∀ i, q (jj i) = 0) {a₀ : Fin n → ℤ} (ha₀ : a₀ ∈ Q0)
    (hunit : ∀ a ∈ Q0, ∃ N : ℕ, N • a₀ - a ∈ Q0) :
    Desingularization.SemistableReduction.BallFamilies.IsSplitWithOrderUnit {x : AddSubgroup.closure (extendedMonoid Q0 uu : Set (Fin n → ℤ)) | (x : Fin n → ℤ) ∈ extendedMonoid Q0 uu}
      (⟨a₀, AddSubgroup.subset_closure (AddSubmonoid.mem_sup_left ha₀)⟩ :
        AddSubgroup.closure (extendedMonoid Q0 uu : Set (Fin n → ℤ))) := by
  classical
  set E : AddSubmonoid (Fin n → ℤ) := extendedMonoid Q0 uu with hE
  set Λ : AddSubgroup (Fin n → ℤ) := AddSubgroup.closure (E : Set (Fin n → ℤ)) with hΛ
  set N : Submodule ℤ (Fin n → ℤ) := Submodule.span ℤ (Q0 : Set (Fin n → ℤ)) with hN
  have hEΛ : ∀ x ∈ E, x ∈ Λ := fun x hx => AddSubgroup.subset_closure hx
  have hQΛ : ∀ q ∈ Q0, q ∈ Λ := fun q hq => hEΛ q (AddSubmonoid.mem_sup_left hq)
  have hNΛ : ∀ g ∈ N, g ∈ Λ := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem x hx => exact hQΛ x hx
    | zero => exact Λ.zero_mem
    | add x y _ _ hx hy => exact Λ.add_mem hx hy
    | smul a x _ hx => exact Λ.zsmul_mem hx a
  have hNcl : ∀ g ∈ N, g ∈ AddSubgroup.closure (Q0 : Set (Fin n → ℤ)) := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem x hx => exact AddSubgroup.subset_closure hx
    | zero => exact AddSubgroup.zero_mem _
    | add x y _ _ hx hy => exact AddSubgroup.add_mem _ hx hy
    | smul a x _ hx => exact AddSubgroup.zsmul_mem _ hx a
  have hNfree : ∀ g ∈ N, ∀ i, g (jj i) = 0 := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem x hx => exact hfree x hx
    | zero => intro i; rfl
    | add x y _ _ hx hy => intro i; simp [hx i, hy i]
    | smul a x _ hx => intro i; simp [hx i]
  have hfpN : ∀ x ∈ Λ, freeProjection jj uu x ∈ N := by
    intro x hx
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      exact Submodule.subset_span ((mem_extendedMonoid_iff hu hfree x).1 hx).1
    | zero => rw [map_zero]; exact N.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact N.add_mem hx hy
    | neg x _ hx => rw [map_neg]; exact N.neg_mem hx
  have hsumΛ : ∀ c : Fin f → ℤ, ∑ i, c i • uu i ∈ Λ := fun c =>
    AddSubgroup.sum_mem _ fun i _ => AddSubgroup.zsmul_mem _
      (hEΛ _ (AddSubmonoid.mem_sup_right (AddSubmonoid.subset_closure (Set.mem_range_self (f := uu) i)))) _
  have hfpsum : ∀ c : Fin f → ℤ, freeProjection jj uu (∑ i, c i • uu i) = 0 := by
    intro c
    rw [map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_zsmul, freeProjection_unitVector hu i, smul_zero]
  let φ : Λ ≃+ N × (Fin f → ℤ) :=
    { toFun := fun x => (⟨freeProjection jj uu x, hfpN x x.2⟩, fun i => (x : Fin n → ℤ) (jj i))
      invFun := fun p => ⟨(p.1 : Fin n → ℤ) + ∑ i, p.2 i • uu i, Λ.add_mem (hNΛ _ p.1.2) (hsumΛ _)⟩
      left_inv := fun x => by
        apply Subtype.ext
        simp only
        rw [freeProjection_apply, sub_add_cancel]
      right_inv := fun p => by
        refine Prod.ext (Subtype.ext ?_) (funext fun i => ?_)
        · simp only
          rw [map_add, hfpsum, add_zero, freeProjection_of_free (hNfree _ p.1.2)]
        · simp only [Pi.add_apply]
          rw [hNfree _ p.1.2 i, zero_add, sum_smul_unitVector_apply hu]
      map_add' := fun x y => by
        refine Prod.ext (Subtype.ext ?_) (funext fun i => ?_)
        · simp only [AddSubgroup.coe_add, map_add, Prod.fst_add, Submodule.coe_add]
        · simp only [AddSubgroup.coe_add, Pi.add_apply, Prod.snd_add] }
  obtain ⟨r, b⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin n)) N
  let e : N ≃+ (Fin r → ℤ) := b.equivFun.toAddEquiv
  let ψ : Λ ≃+ (Fin r → ℤ) × (Fin f → ℤ) := φ.trans (AddEquiv.prodCongr e (AddEquiv.refl _))
  let h : (Fin r → ℤ) →+ (Fin n → ℤ) := N.subtype.toAddMonoidHom.comp e.symm.toAddMonoidHom
  have hinj : Function.Injective h := fun a a' haa => e.symm.injective (Subtype.ext haa)
  have hψ1 : ∀ x : Λ, h (ψ x).1 = freeProjection jj uu x := by
    intro x
    show ((e.symm (e (φ x).1) : N) : Fin n → ℤ) = _
    rw [AddEquiv.symm_apply_apply]
    rfl
  have hψ2 : ∀ x : Λ, (ψ x).2 = fun i => (x : Fin n → ℤ) (jj i) := fun x => rfl
  have hrange : ∀ q ∈ Q0, ∃ a, h a = q := fun q hq =>
    ⟨e ⟨q, Submodule.subset_span hq⟩, by
      show ((e.symm (e _) : N) : Fin n → ℤ) = q
      rw [AddEquiv.symm_apply_apply]⟩
  have himg : h '' (AddSubmonoid.comap h Q0 : Set (Fin r → ℤ)) = (Q0 : Set (Fin n → ℤ)) := by
    ext q
    constructor
    · rintro ⟨a, ha, rfl⟩; exact ha
    · intro hq
      obtain ⟨a, rfl⟩ := hrange q hq
      exact ⟨a, hq, rfl⟩
  refine ⟨r, f, ψ, AddSubmonoid.comap h Q0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨S, hS, -⟩ := AddSubmonoid.FG.exists_minimal_closure_eq hfg
    have hSsub : ∀ s ∈ (S : Set (Fin n → ℤ)), ∃ a, h a = s := fun s hs =>
      hrange s (hS ▸ AddSubmonoid.subset_closure hs)
    let T := S.preimage h hinj.injOn
    refine (AddSubmonoid.fg_iff _).2 ⟨(T : Set (Fin r → ℤ)), ?_, T.finite_toSet⟩
    change AddSubmonoid.closure (↑(S.preimage h hinj.injOn)) = AddSubmonoid.comap h Q0
    apply AddSubmonoid.map_injective_of_injective hinj
    rw [AddMonoidHom.map_mclosure, Finset.coe_preimage, Set.image_preimage_eq_of_subset, hS]
    · ext q
      constructor
      · intro hq
        obtain ⟨a, rfl⟩ := hrange q hq
        exact ⟨a, hq, rfl⟩
      · rintro ⟨a, ha, rfl⟩; exact ha
    · intro s hs
      obtain ⟨a, ha⟩ := hSsub s hs
      exact ⟨a, ha⟩
  · intro a m hm hma
    show h a ∈ Q0
    have : m • h a ∈ Q0 := by rw [← map_nsmul]; exact hma
    exact hsat _ m hm this
  · rw [eq_top_iff]
    intro a _
    rw [← AddSubgroup.mem_map_iff_mem hinj, AddMonoidHom.map_closure, himg]
    exact hNcl _ (e.symm a).2
  · intro x
    rw [Set.mem_ofPred_eq, mem_extendedMonoid_iff hu hfree, hψ2]
    show _ ↔ h (ψ x).1 ∈ Q0 ∧ _
    rw [hψ1]
  · funext i
    rw [hψ2]
    exact hfree a₀ ha₀ i
  · show h _ ∈ Q0
    rw [hψ1]
    show freeProjection jj uu a₀ ∈ Q0
    rw [freeProjection_of_free (hfree a₀ ha₀)]
    exact ha₀
  · intro a ha
    have ha' : h a ∈ Q0 := ha
    obtain ⟨N', hN'⟩ := hunit (h a) ha'
    refine ⟨N', ?_⟩
    show h _ ∈ Q0
    rw [map_sub, map_nsmul, hψ1]
    show N' • freeProjection jj uu a₀ - h a ∈ Q0
    rw [freeProjection_of_free (hfree a₀ ha₀)]
    exact hN'

end Desingularization.WeakFactorization.GoodToricPoint
