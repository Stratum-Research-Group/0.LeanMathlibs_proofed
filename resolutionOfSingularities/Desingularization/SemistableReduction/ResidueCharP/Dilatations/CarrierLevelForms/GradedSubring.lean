import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.SupportedInIntegrallyClosed

noncomputable section
namespace Desingularization.SemistableReduction.LevelIdeals.GradedSubring
open AddMonoidAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.PolytopeSubalgebraNormality

structure GradedSubringData (k G : Type*) [Field k] [AddCommGroup G] where
  H : G → AddSubgroup k
  one : (1 : k) ∈ H 0
  mul : ∀ {a b : G} {x y : k}, x ∈ H a → y ∈ H b → x * y ∈ H (a + b)
  div : ∀ {a b : G} {x y : k}, x ∈ H a → y ∈ H b → y ≠ 0 → x / y ∈ H (a - b)
  M : AddSubmonoid G
  bdd : ∀ (F : Finset G) (g : G), (∀ j : ℕ, ∃ m ∈ M, ∃ f ∈ F, j • g = m + f) → g ∈ M

variable {k G : Type*} [Field k] [AddCommGroup G] (D : GradedSubringData k G)

def GradedSubringData.CoeffMemPiece (x : AddMonoidAlgebra k G) : Prop := ∀ a, x.coeff a ∈ D.H a

theorem coeffMemPiece_mul {x y : AddMonoidAlgebra k G} (hx : D.CoeffMemPiece x) (hy : D.CoeffMemPiece y) : D.CoeffMemPiece (x * y) := by
  classical
  intro a
  simp_rw [coeff_mul, Finsupp.sum]
  refine AddSubgroup.sum_mem _ fun a1 _ => AddSubgroup.sum_mem _ fun a2 _ => ?_
  split_ifs with h
  · subst h; exact D.mul (hx a1) (hy a2)
  · exact (D.H a).zero_mem

theorem coeffMemPiece_add {x y : AddMonoidAlgebra k G} (hx : D.CoeffMemPiece x) (hy : D.CoeffMemPiece y) : D.CoeffMemPiece (x + y) := fun a =>
  (D.H a).add_mem (hx a) (hy a)

theorem coeffMemPiece_neg {x : AddMonoidAlgebra k G} (hx : D.CoeffMemPiece x) : D.CoeffMemPiece (-x) := fun a => by
  have : (-x).coeff a = -(x.coeff a) := by simp
  rw [this]; exact (D.H a).neg_mem (hx a)

theorem coeffMemPiece_sub {x y : AddMonoidAlgebra k G} (hx : D.CoeffMemPiece x) (hy : D.CoeffMemPiece y) : D.CoeffMemPiece (x - y) := by
  rw [sub_eq_add_neg]; exact coeffMemPiece_add D hx (coeffMemPiece_neg D hy)

theorem coeffMemPiece_single {g : G} {c : k} (h : c ∈ D.H g) : D.CoeffMemPiece (single g c) := by
  classical
  intro a
  rw [coeff_single, Finsupp.single_apply]
  split_ifs with h'
  · subst h'; exact h
  · exact (D.H a).zero_mem

def GradedSubringData.toSubring : Subring (AddMonoidAlgebra k G) where
  carrier := {x | D.CoeffMemPiece x ∧ ∀ a ∈ x.coeff.support, a ∈ D.M}
  mul_mem' := by
    classical
    intro x y hx hy
    refine ⟨coeffMemPiece_mul D hx.1 hy.1, fun a ha => ?_⟩
    obtain ⟨a1, h1, a2, h2, rfl⟩ := Finset.mem_add.1 (support_coeff_mul_subset x y ha)
    exact D.M.add_mem (hx.2 a1 h1) (hy.2 a2 h2)
  one_mem' := by
    refine ⟨by rw [one_def]; exact coeffMemPiece_single D D.one, fun a ha => ?_⟩
    rw [one_def, coeff_single] at ha
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset ha)]
    exact D.M.zero_mem
  add_mem' := by
    classical
    intro x y hx hy
    refine ⟨coeffMemPiece_add D hx.1 hy.1, fun a ha => ?_⟩
    rcases Finset.mem_union.1 (Finsupp.support_add ha) with h | h
    exacts [hx.2 a h, hy.2 a h]
  zero_mem' := ⟨fun a => (D.H a).zero_mem, fun a ha => by simp at ha⟩
  neg_mem' := by
    intro x hx
    refine ⟨coeffMemPiece_neg D hx.1, fun a ha => hx.2 a ?_⟩
    rw [Finsupp.mem_support_iff] at ha ⊢
    intro h; apply ha; simp [h]

theorem single_mem_toSubring {g : G} {c : k} (h : c ∈ D.H g) (hg : g ∈ D.M) : single g c ∈ D.toSubring := by
  refine ⟨coeffMemPiece_single D h, fun a ha => ?_⟩
  rw [coeff_single] at ha
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset ha)]
  exact hg

theorem exists_add_of_mem_support_of_mem_span (S : Set (AddMonoidAlgebra k G)) (F : Finset G)
    (hS : ∀ z ∈ S, ∀ a ∈ z.coeff.support, a ∈ F) (y : AddMonoidAlgebra k G) (hy : y ∈ Submodule.span D.toSubring S) :
    ∀ a ∈ y.coeff.support, ∃ m ∈ D.M, ∃ f ∈ F, a = m + f := by
  classical
  induction hy using Submodule.span_induction with
  | mem z hz => exact fun a ha => ⟨0, D.M.zero_mem, a, hS z hz a ha, (zero_add a).symm⟩
  | zero => intro a ha; simp at ha
  | add z w _ _ hz hw =>
    intro a ha
    rcases Finset.mem_union.1 (Finsupp.support_add ha) with h | h
    exacts [hz a h, hw a h]
  | smul s z _ hz =>
    intro a ha
    rw [Subring.smul_def, smul_eq_mul] at ha
    obtain ⟨a1, h1, a2, h2, rfl⟩ := Finset.mem_add.1 (support_coeff_mul_subset _ _ ha)
    obtain ⟨m, hm, f, hf, rfl⟩ := hz a2 h2
    exact ⟨a1 + m, D.M.add_mem (s.2.2 a1 h1) hm, f, hf, by abel⟩

section
variable {L : Type*} [AddCommMonoid L] [LinearOrder L] [IsOrderedCancelAddMonoid L]

theorem coeffMemPiece_of_coeffMemPiece_mul (o : G → L) (ho : Function.Injective o) (hadd : ∀ a b, o (a + b) = o a + o b)
    (h : AddMonoidAlgebra k G) (hh : D.CoeffMemPiece h) (h0 : h ≠ 0) :
    ∀ x : AddMonoidAlgebra k G, D.CoeffMemPiece (x * h) → D.CoeffMemPiece x := by
  classical
  have hs0 : h.coeff.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    exact h0 (coeff_injective (by rw [Finsupp.support_eq_empty.1 he]; rfl))
  obtain ⟨g', hg', hmax'⟩ := Finset.exists_max_image h.coeff.support o hs0
  suffices H : ∀ N, ∀ x : AddMonoidAlgebra k G, x.coeff.support.card = N → D.CoeffMemPiece (x * h) → D.CoeffMemPiece x from fun x => H _ x rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro x hN hx
  by_cases hx0 : x.coeff.support = ∅
  · intro a
    rw [Finsupp.notMem_support_iff.1 (by rw [hx0]; simp : a ∉ x.coeff.support)]
    exact (D.H a).zero_mem
  obtain ⟨g, hg, hmax⟩ := Finset.exists_max_image x.coeff.support o (Finset.nonempty_iff_ne_empty.2 hx0)
  have hl := (coeff_mul_of_max_support o ho hadd x h g g' hmax hmax').1
  have hne : h.coeff g' ≠ 0 := Finsupp.mem_support_iff.1 hg'
  have hxg : x.coeff g ∈ D.H g := by
    have h1 := D.div (hx (g + g')) (hh g') hne
    rwa [hl, mul_div_cancel_right₀ _ hne, add_sub_cancel_right] at h1
  have hs := coeffMemPiece_single D hxg
  have hx' : x.erase g = x - single g (x.coeff g) := by
    rw [eq_sub_iff_add_eq, add_comm, single_add_erase]
  have hmem : D.CoeffMemPiece (x.erase g) := by
    refine ih _ ?_ (x.erase g) rfl ?_
    · rw [← hN, coeff_erase, Finsupp.support_erase]
      exact Finset.card_erase_lt_of_mem hg
    · rw [hx', sub_mul]
      exact coeffMemPiece_sub D hx (coeffMemPiece_mul D hs hh)
  rw [← single_add_erase g x]
  exact coeffMemPiece_add D hs hmem

theorem leadingExponent_mem_supportMonoid_of_isIntegral (o : G → L) (ho : Function.Injective o) (hadd : ∀ a b, o (a + b) = o a + o b)
    (x : AddMonoidAlgebra k G) (hx : IsIntegral D.toSubring x) (g : G) (hg : g ∈ x.coeff.support)
    (hmax : ∀ a ∈ x.coeff.support, o a ≤ o g) : g ∈ D.M := by
  classical
  obtain ⟨S, hS⟩ := hx.fg_adjoin_singleton
  have hSF : ∀ z ∈ (S : Set (AddMonoidAlgebra k G)), ∀ a ∈ z.coeff.support,
      a ∈ S.biUnion fun z => z.coeff.support := fun z hz a ha => Finset.mem_biUnion.2 ⟨z, hz, ha⟩
  refine D.bdd (S.biUnion fun z => z.coeff.support) g fun j => ?_
  have hxj : x ^ j ∈ Submodule.span D.toSubring (S : Set _) := by
    rw [hS, Subalgebra.mem_toSubmodule]
    exact Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton _ x) j
  have hne : j • g ∈ (x ^ j).coeff.support := by
    rw [Finsupp.mem_support_iff, (coeff_pow_nsmul_of_max_support o ho hadd x g hmax j).1]
    exact pow_ne_zero _ (Finsupp.mem_support_iff.1 hg)
  exact exists_add_of_mem_support_of_mem_span D (S : Set (AddMonoidAlgebra k G)) _ hSF _ hxj _ hne

theorem mem_toSubring_of_isIntegral (o : G → L) (ho : Function.Injective o) (hadd : ∀ a b, o (a + b) = o a + o b) :
    ∀ x : AddMonoidAlgebra k G, D.CoeffMemPiece x → IsIntegral D.toSubring x → x ∈ D.toSubring := by
  classical
  suffices H : ∀ N, ∀ x : AddMonoidAlgebra k G, x.coeff.support.card = N → D.CoeffMemPiece x → IsIntegral D.toSubring x → x ∈ D.toSubring from
    fun x => H _ x rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro x hN hxH hx
  by_cases h0 : x.coeff.support = ∅
  · exact ⟨hxH, fun a ha => by rw [h0] at ha; simp at ha⟩
  obtain ⟨g, hg, hmax⟩ := Finset.exists_max_image x.coeff.support o (Finset.nonempty_iff_ne_empty.2 h0)
  have hs : single g (x.coeff g) ∈ D.toSubring := single_mem_toSubring D (hxH g) (leadingExponent_mem_supportMonoid_of_isIntegral D o ho hadd x hx g hg hmax)
  have hsi : IsIntegral D.toSubring (single g (x.coeff g)) := isIntegral_algebraMap (x := (⟨_, hs⟩ : D.toSubring))
  have hx' : x.erase g = x - single g (x.coeff g) := by
    rw [eq_sub_iff_add_eq, add_comm, single_add_erase]
  have hmem : x.erase g ∈ D.toSubring := by
    refine ih _ ?_ (x.erase g) rfl (hx' ▸ coeffMemPiece_sub D hxH hs.1) (hx' ▸ hx.sub hsi)
    rw [← hN, coeff_erase, Finsupp.support_erase]
    exact Finset.card_erase_lt_of_mem hg
  rw [← single_add_erase g x]
  exact add_mem hs hmem
end

set_option maxHeartbeats 1600000 in
theorem isDomain_and_isIntegrallyClosed_toSubring (n : ℕ) (e : G ≃+ (Fin n → ℤ)) : IsDomain D.toSubring ∧ IsIntegrallyClosed D.toSubring := by
  have : IsDomain (AddMonoidAlgebra k G) := (domCongr k k e).toMulEquiv.isDomain
  have : IsIntegrallyClosed (AddMonoidAlgebra k G) :=
    have := isIntegrallyClosed_addMonoidAlgebra_pi_int k n
    IsIntegrallyClosed.of_equiv (domCongr k k e).symm.toRingEquiv
  have ho : Function.Injective (fun a => toLex (e a)) := toLex.injective.comp e.injective
  have hadd : ∀ a b, (fun a => toLex (e a)) (a + b) = (fun a => toLex (e a)) a + (fun a => toLex (e a)) b := by
    intro a b; simp
  refine ⟨inferInstance, (isIntegrallyClosed_iff (FractionRing D.toSubring)).2 fun {x} hx => ?_⟩
  obtain ⟨f, h, hh, rfl⟩ := IsFractionRing.div_surjective (A := D.toSubring) x
  have hh0 : h ≠ 0 := nonZeroDivisors.ne_zero hh
  have hinjR : Function.Injective (algebraMap (AddMonoidAlgebra k G) (FractionRing (AddMonoidAlgebra k G))) :=
    IsFractionRing.injective _ _
  have hinj : Function.Injective (algebraMap D.toSubring (FractionRing (AddMonoidAlgebra k G))) := by
    rw [IsScalarTower.algebraMap_eq D.toSubring (AddMonoidAlgebra k G) (FractionRing (AddMonoidAlgebra k G))]
    exact hinjR.comp Subtype.val_injective
  let φ : FractionRing D.toSubring →ₐ[D.toSubring] FractionRing (AddMonoidAlgebra k G) := IsFractionRing.liftAlgHom (g := Algebra.ofId D.toSubring _) hinj
  have h1 : IsIntegral D.toSubring (φ (algebraMap D.toSubring _ f / algebraMap D.toSubring _ h)) := hx.map φ
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 (h1.tower_top (A := AddMonoidAlgebra k G))
  have hyI : IsIntegral D.toSubring y := by
    rw [← hy] at h1
    exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom _ _ _) hinjR).1 h1
  have hyh : y * (h : AddMonoidAlgebra k G) = f := by
    apply hinjR
    have hφh : φ (algebraMap D.toSubring _ h) ≠ 0 := by
      rw [AlgHom.commutes]; exact fun h' => hh0 (hinj (by rw [h', map_zero]))
    have e1 : ∀ w : D.toSubring, algebraMap (AddMonoidAlgebra k G) (FractionRing (AddMonoidAlgebra k G)) (w : AddMonoidAlgebra k G) =
        φ (algebraMap D.toSubring _ w) := fun w => by
      rw [AlgHom.commutes]; exact (IsScalarTower.algebraMap_apply D.toSubring (AddMonoidAlgebra k G) _ w).symm
    rw [map_mul, hy, map_div₀, e1 h, div_mul_cancel₀ _ hφh, e1 f]
  have hyH : D.CoeffMemPiece y := coeffMemPiece_of_coeffMemPiece_mul D _ ho hadd h h.2.1 (fun h' => hh0 (Subtype.ext h')) y (hyh ▸ f.2.1)
  have hyT := mem_toSubring_of_isIntegral D _ ho hadd y hyH hyI
  refine ⟨⟨y, hyT⟩, ?_⟩
  have hne : algebraMap D.toSubring (FractionRing D.toSubring) h ≠ 0 := fun h' =>
    hh0 (IsFractionRing.injective D.toSubring (FractionRing D.toSubring) (by rw [h', map_zero]))
  rw [eq_div_iff hne, ← map_mul]
  exact congrArg _ (Subtype.ext hyh)

end Desingularization.SemistableReduction.LevelIdeals.GradedSubring
