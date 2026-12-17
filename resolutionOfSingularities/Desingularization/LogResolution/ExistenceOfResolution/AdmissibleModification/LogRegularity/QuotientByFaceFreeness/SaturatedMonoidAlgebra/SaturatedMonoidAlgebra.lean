import Desingularization.CommutativeAlgebra.AddSubmonoidClosureEqTop
import Desingularization.SemistableReduction.LogChartAlgebra.IntegrallyClosedLaurentPolynomial
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.QuotientByFaceFreeness.SaturatedMonoidAlgebra.SaturatedMonoidAlgebra
section
open AddMonoidAlgebra
variable {k : Type*} [CommRing k] [IsDomain k] {G : Type*} [AddCommGroup G]

section
variable {L : Type*} [AddCommMonoid L] [LinearOrder L] [IsOrderedCancelAddMonoid L]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.QuotientByFaceFreeness.SaturatedMonoidAlgebra.leadingCoeff_mul (D : G → L) (hD : Function.Injective D) (hadd : ∀ a b, D (a + b) = D a + D b)
    (x y : AddMonoidAlgebra k G) (g h : G) (hx : ∀ a ∈ x.coeff.support, D a ≤ D g)
    (hy : ∀ a ∈ y.coeff.support, D a ≤ D h) :
    (x * y).coeff (g + h) = x.coeff g * y.coeff h ∧ ∀ a ∈ (x * y).coeff.support, D a ≤ D (g + h) := by
  classical
  refine ⟨?_, fun a ha => ?_⟩
  · simp_rw [coeff_mul, Finsupp.sum]
    rw [Finset.sum_eq_single g, Finset.sum_eq_single h, if_pos rfl]
    · exact fun b _ hne => if_neg fun he => hne (add_left_cancel he)
    · intro hh; rw [if_pos rfl, Finsupp.notMem_support_iff.1 hh, mul_zero]
    · refine fun a ha hne => Finset.sum_eq_zero fun b hb => if_neg fun he => ?_
      have h1 : D a < D g := lt_of_le_of_ne (hx a ha) (hD.ne hne)
      have h2 := add_lt_add_of_lt_of_le h1 (hy b hb)
      rw [← hadd, ← hadd, he] at h2
      exact lt_irrefl _ h2
    · intro hg
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [Finsupp.notMem_support_iff.1 hg, zero_mul, ite_self]
  · obtain ⟨a1, h1, a2, h2, rfl⟩ := Finset.mem_add.1 (support_coeff_mul_subset x y ha)
    rw [hadd, hadd]
    exact add_le_add (hx a1 h1) (hy a2 h2)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.QuotientByFaceFreeness.SaturatedMonoidAlgebra.leadingCoeff_pow (D : G → L) (hD : Function.Injective D) (hadd : ∀ a b, D (a + b) = D a + D b)
    (x : AddMonoidAlgebra k G) (g : G) (hx : ∀ a ∈ x.coeff.support, D a ≤ D g) (j : ℕ) :
    (x ^ j).coeff (j • g) = x.coeff g ^ j ∧ ∀ a ∈ (x ^ j).coeff.support, D a ≤ D (j • g) := by
  induction j with
  | zero =>
    refine ⟨by simp [one_def], fun a ha => ?_⟩
    rw [pow_zero, one_def, coeff_single, Finsupp.support_single _ one_ne_zero,
      Finset.mem_singleton] at ha
    subst ha; simp
  | succ j ih =>
    rw [pow_succ, succ_nsmul, pow_succ]
    obtain ⟨h1, h2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.QuotientByFaceFreeness.SaturatedMonoidAlgebra.leadingCoeff_mul D hD hadd (x ^ j) x (j • g) g ih.2 hx
    exact ⟨by rw [h1, ih.1], h2⟩

end

def _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.QuotientByFaceFreeness.SaturatedMonoidAlgebra.monoidSubalgebra (M : AddSubmonoid G) : Subalgebra k (AddMonoidAlgebra k G) where
  carrier := {x | ∀ a ∈ x.coeff.support, a ∈ M}
  mul_mem' := by
    classical
    intro x y hx hy a ha
    obtain ⟨a1, h1, a2, h2, rfl⟩ := Finset.mem_add.1 (support_coeff_mul_subset x y ha)
    exact M.add_mem (hx a1 h1) (hy a2 h2)
  add_mem' := by
    classical
    intro x y hx hy a ha
    rcases Finset.mem_union.1 (Finsupp.support_add ha) with h | h
    exacts [hx a h, hy a h]
  algebraMap_mem' r := by
    intro a ha
    have : (algebraMap k (AddMonoidAlgebra k G) r).coeff = Finsupp.single 0 r := by
      simp [Algebra.algebraMap_eq_smul_one, one_def]
    rw [this] at ha
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset ha)]
    exact M.zero_mem

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.QuotientByFaceFreeness.SaturatedMonoidAlgebra.support_subset_of_mem_span (M : AddSubmonoid G) (T : Set (AddMonoidAlgebra k G)) (F : Finset G)
    (hT : ∀ z ∈ T, ∀ a ∈ z.coeff.support, a ∈ F) (y : AddMonoidAlgebra k G)
    (hy : y ∈ Submodule.span (_root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.QuotientByFaceFreeness.SaturatedMonoidAlgebra.monoidSubalgebra (k := k) M) T) :
    ∀ a ∈ y.coeff.support, ∃ m ∈ M, ∃ f ∈ F, a = m + f := by
  classical
  induction hy using Submodule.span_induction with
  | mem z hz => exact fun a ha => ⟨0, M.zero_mem, a, hT z hz a ha, (zero_add a).symm⟩
  | zero => intro a ha; simp at ha
  | add z w _ _ hz hw =>
    intro a ha
    rcases Finset.mem_union.1 (Finsupp.support_add ha) with h | h
    exacts [hz a h, hw a h]
  | smul s z _ hz =>
    intro a ha
    rw [Subalgebra.smul_def] at ha
    obtain ⟨a1, h1, a2, h2, rfl⟩ := Finset.mem_add.1 (support_coeff_mul_subset _ _ ha)
    obtain ⟨m, hm, f, hf, rfl⟩ := hz a2 h2
    exact ⟨a1 + m, M.add_mem (s.2 a1 h1) hm, f, hf, by abel⟩

section
variable {L : Type*} [AddCommMonoid L] [LinearOrder L] [IsOrderedCancelAddMonoid L]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.QuotientByFaceFreeness.SaturatedMonoidAlgebra.leadingExponent_mem_of_isIntegral (M : AddSubmonoid G) (hfg : M.FG) (hsat : ∀ a, ∀ n : ℕ, 0 < n → n • a ∈ M → a ∈ M)
    (hgen : ∀ g, ∃ c ∈ M, c + g ∈ M) (D : G → L) (hD : Function.Injective D)
    (hadd : ∀ a b, D (a + b) = D a + D b)
    (x : AddMonoidAlgebra k G) (hx : IsIntegral (_root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.QuotientByFaceFreeness.SaturatedMonoidAlgebra.monoidSubalgebra (k := k) M) x) (g : G) (hg : g ∈ x.coeff.support)
    (hmax : ∀ a ∈ x.coeff.support, D a ≤ D g) : g ∈ M := by
  classical
  obtain ⟨T, hT⟩ := hx.fg_adjoin_singleton
  obtain ⟨b, hb, hbF⟩ := _root_.Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.NormalAffineMonoid.exists_forall_add_mem_finset M hgen (T.biUnion fun z => z.coeff.support)
  have hTF : ∀ z ∈ (T : Set (AddMonoidAlgebra k G)), ∀ a ∈ z.coeff.support,
      a ∈ T.biUnion fun z => z.coeff.support := fun z hz a ha => Finset.mem_biUnion.2 ⟨z, hz, ha⟩
  refine _root_.Desingularization.CommutativeAlgebraAndCones.CommutativeAlgebra.NormalAffineMonoid.mem_of_forall_add_nsmul_mem M hfg hsat b g fun j => ?_
  have hxj : x ^ j ∈ Submodule.span (_root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.QuotientByFaceFreeness.SaturatedMonoidAlgebra.monoidSubalgebra (k := k) M) (T : Set _) := by
    rw [hT, Subalgebra.mem_toSubmodule]
    exact Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton _ x) j
  have hne : j • g ∈ (x ^ j).coeff.support := by
    rw [Finsupp.mem_support_iff, (_root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.QuotientByFaceFreeness.SaturatedMonoidAlgebra.leadingCoeff_pow D hD hadd x g hmax j).1]
    exact pow_ne_zero _ (Finsupp.mem_support_iff.1 hg)
  obtain ⟨m, hm, f, hf, he⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.QuotientByFaceFreeness.SaturatedMonoidAlgebra.support_subset_of_mem_span (k := k) M (T : Set (AddMonoidAlgebra k G)) _ hTF _ hxj _ hne
  have h3 : b + j • g = m + (b + f) := by rw [he]; abel
  rw [h3]
  exact M.add_mem hm (hbF f hf)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.QuotientByFaceFreeness.SaturatedMonoidAlgebra.mem_monoidSubalgebra_of_isIntegral (M : AddSubmonoid G) (hfg : M.FG)
    (hsat : ∀ a, ∀ n : ℕ, 0 < n → n • a ∈ M → a ∈ M)
    (hgen : ∀ g, ∃ c ∈ M, c + g ∈ M) (D : G → L) (hD : Function.Injective D)
    (hadd : ∀ a b, D (a + b) = D a + D b) :
    ∀ x : AddMonoidAlgebra k G, IsIntegral (_root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.QuotientByFaceFreeness.SaturatedMonoidAlgebra.monoidSubalgebra (k := k) M) x → x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.QuotientByFaceFreeness.SaturatedMonoidAlgebra.monoidSubalgebra (k := k) M := by
  classical
  suffices H : ∀ N, ∀ x : AddMonoidAlgebra k G, x.coeff.support.card = N →
      IsIntegral (_root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.QuotientByFaceFreeness.SaturatedMonoidAlgebra.monoidSubalgebra (k := k) M) x → x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.QuotientByFaceFreeness.SaturatedMonoidAlgebra.monoidSubalgebra (k := k) M from fun x => H _ x rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro x hN hx
  by_cases h0 : x.coeff.support = ∅
  · intro a ha; rw [h0] at ha; simp at ha
  obtain ⟨g, hg, hmax⟩ :=
    Finset.exists_max_image x.coeff.support D (Finset.nonempty_iff_ne_empty.2 h0)
  have hgM := _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.QuotientByFaceFreeness.SaturatedMonoidAlgebra.leadingExponent_mem_of_isIntegral M hfg hsat hgen D hD hadd x hx g hg hmax
  have hs : single g (x.coeff g) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.QuotientByFaceFreeness.SaturatedMonoidAlgebra.monoidSubalgebra (k := k) M := by
    intro a ha
    rw [coeff_single] at ha
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset ha)]
    exact hgM
  have hsi : IsIntegral (_root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.QuotientByFaceFreeness.SaturatedMonoidAlgebra.monoidSubalgebra (k := k) M) (single g (x.coeff g)) :=
    isIntegral_algebraMap (x := (⟨_, hs⟩ : _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.QuotientByFaceFreeness.SaturatedMonoidAlgebra.monoidSubalgebra (k := k) M))
  have hx' : x.erase g = x - single g (x.coeff g) := by
    rw [eq_sub_iff_add_eq, add_comm, single_add_erase]
  have hmem : x.erase g ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.QuotientByFaceFreeness.SaturatedMonoidAlgebra.monoidSubalgebra (k := k) M := by
    refine ih _ ?_ (x.erase g) rfl (hx' ▸ hx.sub hsi)
    rw [← hN, coeff_erase, Finsupp.support_erase]
    exact Finset.card_erase_lt_of_mem hg
  rw [← single_add_erase g x]
  exact add_mem hs hmem

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.QuotientByFaceFreeness.SaturatedMonoidAlgebra.isIntegrallyClosed_monoidSubalgebra_of_saturated [IsIntegrallyClosed k] (n : ℕ) (e : G ≃+ (Fin n → ℤ)) (M : AddSubmonoid G) (hfg : M.FG)
    (hsat : ∀ a, ∀ n : ℕ, 0 < n → n • a ∈ M → a ∈ M) (hgen : ∀ g, ∃ c ∈ M, c + g ∈ M) :
    IsIntegrallyClosed (_root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.QuotientByFaceFreeness.SaturatedMonoidAlgebra.monoidSubalgebra (k := k) M) := by
  have : IsDomain (AddMonoidAlgebra k G) := (domCongr k k e).toMulEquiv.isDomain
  have : IsIntegrallyClosed (AddMonoidAlgebra k G) :=
    have := _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.NormalMonoidAlgebras.isIntegrallyClosed_addMonoidAlgebra_pi_int k n
    IsIntegrallyClosed.of_equiv (domCongr k k e).symm.toRingEquiv
  have : IsIntegrallyClosedIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.QuotientByFaceFreeness.SaturatedMonoidAlgebra.monoidSubalgebra (k := k) M) (AddMonoidAlgebra k G) := by
    refine isIntegrallyClosedIn_iff.2 ⟨Subtype.val_injective, fun {x} hx =>
      ⟨⟨x, _root_.Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.QuotientByFaceFreeness.SaturatedMonoidAlgebra.mem_monoidSubalgebra_of_isIntegral M hfg hsat hgen (fun a => toLex (e a)) ?_ ?_ x hx⟩, rfl⟩⟩
    · exact toLex.injective.comp e.injective
    · intro a b; simp
  exact IsIntegrallyClosed.of_isIntegrallyClosed_of_isIntegrallyClosedIn _ (AddMonoidAlgebra k G)

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.QuotientByFaceFreeness.SaturatedMonoidAlgebra.SaturatedMonoidAlgebra
