import Foliation.AllRanks.Global.InvariantIdeals.FreeLatticeDirectSummand
import Foliation.Curves.GlobalStep.PhiUnderFiniteExtension
import Foliation.Curves.GlobalStep.PhiMinimumFormula
import Foliation.Curves.GlobalStep.DivisorialValuationTranscendenceData

universe u

set_option synthInstance.maxHeartbeats 400000

namespace Foliation.AllRanks.Global.InvariantIdeals

open Statement.RationalCharts
open Statement.CompleteModels

section Ext

variable {k E : Type u} [Field k] [CharZero k] [Field E] [Algebra k E]

theorem fg_of_isDivisorial (K' : IntermediateField k E) (μ : AddValuation K' (WithTop ℤ)) (hdiv : IsDivisorial k μ) :
    (⊤ : IntermediateField k K').FG := by
  obtain ⟨A, ⟨t, ht⟩, _, hfr, -⟩ := hdiv.2.2
  refine ⟨t, eq_top_iff.2 (fun x _ => ?_)⟩
  obtain ⟨a, ha, b, hb, _, rfl⟩ := hfr x
  have hle : A ≤ (IntermediateField.adjoin k (t : Set K')).toSubalgebra := by
    rw [← ht]
    exact IntermediateField.algebra_adjoin_le_adjoin k _
  exact (IntermediateField.adjoin k (t : Set K')).div_mem (hle ha) (hle hb)

end Ext

theorem lmu_subset_extension (k E : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Field E] [Algebra k E] [IsAlgClosed E]
    (K : IntermediateField k E) (hK : Algebra.IsAlgebraic K E) (F : Submodule K (Derivation k K K))
    (K' K'' : IntermediateField k E) (hKK' : K ≤ K') (h' : K' ≤ K'')
    (μ : AddValuation K' (WithTop ℤ)) (μ'' : AddValuation K'' (WithTop ℤ)) (hdiv : IsDivisorial k μ)
    (hdiv'' : IsDivisorial k μ'') (e : ℕ) (he : 0 < e)
    (hext : ∀ x : K', μ'' (IntermediateField.inclusion h' x) = e • μ x) :
    foliationValuationLattice K F K' μ ⊆ foliationValuationLattice K F K'' μ'' := by
  classical
  intro θ hθ
  refine ⟨hθ.1, ?_⟩
  have hθ'' : θ ∈ derivationsPreserving K'' := derivationsPreserving_mono K K' K'' hK hKK' h' θ hθ.2.1
  rw [mem_valuationLogDerivations_iff_dlog k E K'' μ'' hdiv'' θ hθ'']
  by_cases h0 : restrictDerivationSubfield K' θ hθ.2.1 = 0
  · have hz : θ = 0 := derivation_ext_of_algebraic K hK θ 0 (fun a => by
      have := congrArg (fun D : Derivation k K' K' => ((D ⟨(a : E), hKK' a.2⟩ : K') : E)) h0
      simpa [restrictDerivationSubfield_apply] using this)
    intro f hf _
    rw [hz, Derivation.zero_apply, zero_div]
    exact valuationRingIn_zero K'' μ''

  obtain ⟨n, b, hb, s, hs, y, hy⟩ := Curves.GlobalStep.divisorialValuationHasCoordinates k K' μ hdiv
  have hfg := fg_of_isDivisorial K' μ hdiv
  obtain ⟨a, -, -, hphi⟩ := Curves.GlobalStep.derivationOrderEqMinCoefficientValuation k K' hfg n b hb μ hdiv.1 s hs y hy _ h0

  have hL := (mem_valuationLogDerivations_iff_dlog k E K' μ hdiv θ hθ.2.1).1 hθ.2
  have ha : 0 ≤ a := by
    obtain ⟨f, hf0, hfeq⟩ := hphi.2
    have hf0' : (f : E) ≠ 0 := fun h => hf0 (Subtype.ext h)
    obtain ⟨_, hv⟩ := hL (f : E) f.2 hf0'
    have hv' : 0 ≤ μ (restrictDerivationSubfield K' θ hθ.2.1 f / f) := hv
    rw [AddValuation.map_div] at hv'
    simp only [one_smul] at hfeq
    rw [hfeq] at hv'
    have hne : μ f ≠ ⊤ := by
      rw [Ne, AddValuation.top_iff]
      exact hf0
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 hne
    rw [← hm, ← WithTop.coe_add, ← WithTop.LinearOrderedAddCommGroup.coe_sub] at hv'
    have : (0 : ℤ) ≤ m + a - m := by exact_mod_cast hv'
    omega

  letI : Algebra K' K'' := (IntermediateField.inclusion h').toRingHom.toAlgebra
  haveI : IsScalarTower k K' K'' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : FiniteDimensional K' K'' := by
    obtain ⟨A'', ⟨t'', ht''⟩, _, hfr'', -⟩ := hdiv''.2.2
    let ι : K'' →ₐ[K'] E :=
      { toRingHom := (K''.val : K'' →+* E)
        commutes' := fun _ => rfl }
    have hint : ∀ x ∈ (t'' : Set K''), IsIntegral K' x := by
      intro x _
      have h1 : IsIntegral K' (ι x) := isIntegral_of_le K K' hK hKK' (x : E)
      exact (isIntegral_algHom_iff ι (fun u v huv => Subtype.ext huv)).1 h1
    haveI : FiniteDimensional K' (IntermediateField.adjoin K' (t'' : Set K'')) :=
      IntermediateField.finiteDimensional_adjoin hint
    have htop : IntermediateField.adjoin K' (t'' : Set K'') = ⊤ := by
      refine eq_top_iff.2 (fun x _ => ?_)
      obtain ⟨p, hp, q, hq, _, rfl⟩ := hfr'' x
      have hle : A'' ≤ (IntermediateField.adjoin K' (t'' : Set K'')).toSubalgebra.restrictScalars k := by
        rw [← ht'', Algebra.adjoin_le_iff]
        intro z hz
        exact IntermediateField.subset_adjoin K' _ hz
      exact (IntermediateField.adjoin K' (t'' : Set K'')).div_mem (hle hp) (hle hq)
    rw [htop] at this
    exact (IntermediateField.topEquiv (F := K') (E := K'')).toLinearEquiv.finiteDimensional
  obtain ⟨s'', hs''⟩ := hdiv''.2.1 1
  have hphi'' := Curves.GlobalStep.derivationOrderMulRamificationIndex k K' K'' hfg n b hb μ hdiv.1 s hs y hy μ'' e he hext s'' (by rw [hs'']; rfl)
    (restrictDerivationSubfield K' θ hθ.2.1) (restrictDerivationSubfield K'' θ hθ'') (fun f => rfl) a hphi
  intro f hf hf0
  have hf0' : (⟨f, hf⟩ : K'') ≠ 0 := fun h => hf0 (congrArg Subtype.val h)
  have h1 := hphi''.1 ⟨f, hf⟩ hf0'
  simp only [one_smul] at h1
  refine ⟨K''.div_mem (hθ'' f hf) hf, ?_⟩
  have : (⟨θ f / f, K''.div_mem (hθ'' f hf) hf⟩ : K'') = restrictDerivationSubfield K'' θ hθ'' ⟨f, hf⟩ / ⟨f, hf⟩ := rfl
  rw [this, AddValuation.map_div]
  have hne : μ'' ⟨f, hf⟩ ≠ ⊤ := by
    rw [Ne, AddValuation.top_iff]
    exact hf0'
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 hne
  rw [← hm] at h1 ⊢
  cases hc : μ'' (restrictDerivationSubfield K'' θ hθ'' ⟨f, hf⟩) with
  | top => simp
  | coe r =>
    rw [hc, ← WithTop.coe_add] at h1
    have h2 : m + (e : ℤ) * a ≤ r := by exact_mod_cast h1
    have h3 : (0 : ℤ) ≤ (e : ℤ) * a := mul_nonneg (by exact_mod_cast Nat.zero_le e) ha
    rw [← WithTop.LinearOrderedAddCommGroup.coe_sub]
    exact_mod_cast (by omega : (0 : ℤ) ≤ r - m)

theorem lmu_extension_eq_span (k E : Type u) [Field k] [CharZero k] [IsAlgClosed k] [Field E] [Algebra k E] [IsAlgClosed E]
    (K : IntermediateField k E) (hK : Algebra.IsAlgebraic K E) (F : Submodule K (Derivation k K K))
    (K' K'' : IntermediateField k E) (hKK' : K ≤ K') (h' : K' ≤ K'')
    (μ : AddValuation K' (WithTop ℤ)) (μ'' : AddValuation K'' (WithTop ℤ)) (hdiv : IsDivisorial k μ)
    (hdiv'' : IsDivisorial k μ'')
    (hext : ∃ e : ℕ, 0 < e ∧ ∀ x : K', μ'' (IntermediateField.inclusion h' x) = e • μ x) :
    foliationValuationLattice K F K'' μ'' = derivationSpan (valuationRingIn K'' μ'') (foliationValuationLattice K F K' μ) := by
  classical
  obtain ⟨e, he, hμ⟩ := hext
  apply Set.Subset.antisymm
  · obtain ⟨n', δ, hind, _, _, hδL, hLsp⟩ := lmu_free_directSummand k E K hK F K' hKK' μ hdiv
    have hind' : LinearIndependent E (δ ∘ Sum.inl) := hind.comp Sum.inl Sum.inl_injective
    have hM := (lmuDualDescription k E K hK F K' hKK' μ hdiv).2 (δ ∘ Sum.inl) hδL hind' hLsp
    have hM'' : ∀ j, DualVectorMemLogFormSpan K'' μ'' (δ ∘ Sum.inl) j := by
      intro j
      obtain ⟨n, c, f, hc, hf, hsum⟩ := hM j
      refine ⟨n, c, f, fun l => ?_, fun l => ⟨h' (hf l).1, (hf l).2⟩, hsum⟩
      obtain ⟨hcK, hv⟩ := hc l
      refine ⟨h' hcK, ?_⟩
      have : (⟨c l, h' hcK⟩ : K'') = IntermediateField.inclusion h' ⟨c l, hcK⟩ := rfl
      rw [this, hμ]
      exact nsmul_nonneg hv e
    have hsub := lmu_le_span_of_dual_mem_general k E K hK F K'' (le_trans hKK' h') μ'' hdiv'' (δ ∘ Sum.inl)
      (fun i => ⟨(hδL i).1, derivationsPreserving_mono K K' K'' hK hKK' h' _ (hδL i).2.1⟩) hind' hM''
    intro θ hθ
    obtain ⟨n, c, δ', hc, hδ', hθe⟩ := hsub hθ
    refine ⟨n, c, δ', hc, fun l => ?_, hθe⟩
    obtain ⟨i, hi⟩ := hδ' l
    rw [← hi]
    exact hδL i
  · rintro θ ⟨n, c, δ', hc, hδ', rfl⟩
    have hsub := lmu_subset_extension k E K hK F K' K'' hKK' h' μ μ'' hdiv hdiv'' e he hμ
    refine ⟨Submodule.sum_mem _ (fun l _ => Submodule.smul_mem _ _ (hsub (hδ' l)).1), ?_⟩
    refine Finset.sum_induction _ (fun θ => θ ∈ valuationLogDerivations K'' μ'') (fun _ _ ha hb => valuationLogDerivations_add K'' μ'' ha hb) ?_ ?_
    · refine ⟨fun a ha => ?_, fun x hx => ?_, fun x hx => ?_⟩
      · rw [Derivation.zero_apply]
        exact K''.zero_mem
      · rw [Derivation.zero_apply]
        exact valuationRingIn_zero K'' μ''
      · rw [Derivation.zero_apply]
        refine ⟨K''.zero_mem, ?_⟩
        have h0 : (⟨0, K''.zero_mem⟩ : K'') = 0 := rfl
        rw [h0, AddValuation.map_zero]
        exact WithTop.coe_lt_top 0
    · intro l _
      obtain ⟨hcK, hv⟩ := hc l
      exact valuationLogDerivations_smul K'' μ'' ⟨c l, hcK⟩ hv (hsub (hδ' l)).2

theorem lmu_finiteExtension : LatticeFiniteExtension.{u} := lmu_extension_of_span_eq lmu_extension_eq_span

end Foliation.AllRanks.Global.InvariantIdeals
