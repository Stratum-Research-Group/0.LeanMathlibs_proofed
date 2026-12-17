import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.SupportedIn
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.PolytopeSubalgebraNormality
open AddMonoidAlgebra

variable {k : Type*} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {G : Type*} [AddCommGroup G]

section
variable {L : Type*} [AddCommMonoid L] [LinearOrder L] [IsOrderedCancelAddMonoid L]

theorem mem_of_isIntegral_of_max_support (M : AddSubmonoid G) (hfg : M.FG) (hsat : ∀ a, ∀ n : ℕ, 0 < n → n • a ∈ M → a ∈ M)
    (hgen : ∀ g, ∃ c ∈ M, c + g ∈ M) (D : G → L) (hD : Function.Injective D)
    (hadd : ∀ a b, D (a + b) = D a + D b)
    (x : AddMonoidAlgebra k G) (hx : IsIntegral (supportedIn (vk := vk) M) x) (g : G) (hg : g ∈ x.coeff.support)
    (hmax : ∀ a ∈ x.coeff.support, D a ≤ D g) : g ∈ M := by
  classical
  obtain ⟨T, hT⟩ := hx.fg_adjoin_singleton
  obtain ⟨b, hb, hbF⟩ := exists_add_mem_finset M hgen (T.biUnion fun z => z.coeff.support)
  have hCoeffSupportMem : ∀ z ∈ (T : Set (AddMonoidAlgebra k G)), ∀ a ∈ z.coeff.support,
      a ∈ T.biUnion fun z => z.coeff.support := fun z hz a ha => Finset.mem_biUnion.2 ⟨z, hz, ha⟩
  refine mem_of_forall_add_nsmul_mem M hfg hsat b g fun j => ?_
  have hxj : x ^ j ∈ Submodule.span (supportedIn (vk := vk) M) (T : Set _) := by
    rw [hT, Subalgebra.mem_toSubmodule]
    exact Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton _ x) j
  have hne : j • g ∈ (x ^ j).coeff.support := by
    rw [Finsupp.mem_support_iff, (coeff_pow_nsmul_of_max_support D hD hadd x g hmax j).1]
    exact pow_ne_zero _ (Finsupp.mem_support_iff.1 hg)
  obtain ⟨m, hm, f, hf, he⟩ :=
    exists_add_of_mem_span_supportedIn (vk := vk) M (T : Set (AddMonoidAlgebra k G)) _ hCoeffSupportMem _ hxj _ hne
  have h3 : b + j • g = m + (b + f) := by rw [he]; abel
  rw [h3]
  exact M.add_mem hm (hbF f hf)

theorem mem_supportedIn_of_isIntegral (M : AddSubmonoid G) (hfg : M.FG)
    (hsat : ∀ a, ∀ n : ℕ, 0 < n → n • a ∈ M → a ∈ M)
    (hgen : ∀ g, ∃ c ∈ M, c + g ∈ M) (D : G → L) (hD : Function.Injective D)
    (hadd : ∀ a b, D (a + b) = D a + D b) :
    ∀ x : AddMonoidAlgebra k G, IsIntegral (supportedIn (vk := vk) M) x → x ∈ supportedIn (vk := vk) M := by
  classical
  suffices H : ∀ N, ∀ x : AddMonoidAlgebra k G, x.coeff.support.card = N →
      IsIntegral (supportedIn (vk := vk) M) x → x ∈ supportedIn (vk := vk) M from fun x => H _ x rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro x hN hx
  by_cases h0 : x.coeff.support = ∅
  · intro a ha; rw [h0] at ha; simp at ha
  obtain ⟨g, hg, hmax⟩ :=
    Finset.exists_max_image x.coeff.support D (Finset.nonempty_iff_ne_empty.2 h0)
  have hgM := mem_of_isIntegral_of_max_support M hfg hsat hgen D hD hadd x hx g hg hmax
  have hs : single g (x.coeff g) ∈ supportedIn (vk := vk) M := by
    intro a ha
    rw [coeff_single] at ha
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset ha)]
    exact hgM
  have hsi : IsIntegral (supportedIn (vk := vk) M) (single g (x.coeff g)) :=
    isIntegral_algebraMap (x := (⟨_, hs⟩ : supportedIn (vk := vk) M))
  have hx' : x.erase g = x - single g (x.coeff g) := by
    rw [eq_sub_iff_add_eq, add_comm, single_add_erase]
  have hmem : x.erase g ∈ supportedIn (vk := vk) M := by
    refine ih _ ?_ (x.erase g) rfl (hx' ▸ hx.sub hsi)
    rw [← hN, coeff_erase, Finsupp.support_erase]
    exact Finset.card_erase_lt_of_mem hg
  rw [← single_add_erase g x]
  exact add_mem hs hmem

end

theorem isIntegrallyClosed_supportedIn (n : ℕ) (e : G ≃+ (Fin n → ℤ)) (M : AddSubmonoid G) (hfg : M.FG)
    (hsat : ∀ a, ∀ n : ℕ, 0 < n → n • a ∈ M → a ∈ M) (hgen : ∀ g, ∃ c ∈ M, c + g ∈ M) :
    IsIntegrallyClosed (supportedIn (vk := vk) M) := by
  have : IsDomain (AddMonoidAlgebra k G) := (domCongr k k e).toMulEquiv.isDomain
  have : IsIntegrallyClosed (AddMonoidAlgebra k G) :=
    have := isIntegrallyClosed_addMonoidAlgebra_pi_int k n
    IsIntegrallyClosed.of_equiv (domCongr k k e).symm.toRingEquiv
  have : IsIntegrallyClosedIn (supportedIn (vk := vk) M) (AddMonoidAlgebra k G) := by
    refine isIntegrallyClosedIn_iff.2 ⟨Subtype.val_injective, fun {x} hx =>
      ⟨⟨x, mem_supportedIn_of_isIntegral M hfg hsat hgen (fun a => toLex (e a)) ?_ ?_ x hx⟩, rfl⟩⟩
    · exact toLex.injective.comp e.injective
    · intro a b; simp
  exact IsIntegrallyClosed.of_isIntegrallyClosed_of_isIntegrallyClosedIn _ (AddMonoidAlgebra k G)

end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.PolytopeSubalgebraNormality
