import Desingularization.LogResolution.ThickLocalUniformization.BoundedSeriesSubstitution
import Desingularization.LogResolution.ThickLocalUniformization.SharpClosurePBasis
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisTheorems
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
universe u
namespace Desingularization.LogResolution.ThickLocalUniformization.SharpClosureRepresentation
open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions

theorem exists_isPBasis_subset_of_closure_frobenius_union (p : ℕ) [hp : Fact p.Prime] {K : Type u} [Field K] [CharP K p] (hf : IsFrobeniusFinite p K) (S : Set K)
    (hS : ∀ f, f ∈ Subring.closure ({x | ∃ g, x = g ^ p} ∪ S)) :
    ∃ (D : ℕ) (t : Fin D → K), Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p t ∧ ∀ i, t i ∈ S := by
  classical
  have hf' := (isFrobeniusFinite_iff_moduleFinite p).1 hf
  have hbound : ∀ m (t : Fin m → K), Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPIndependent p t → m ≤ Module.finrank (frobeniusFieldRange p K) K := by
    intro m t ht
    have h1 := (linearIndependent_pMonomial_of_isPIndependent p ht).fintype_card_le_finrank
    simp only [Fintype.card_fun, Fintype.card_fin] at h1
    exact (Nat.lt_pow_self hp.out.one_lt).le.trans h1
  let Q : ℕ → Prop := fun m => ∃ t : Fin m → K, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPIndependent p t ∧ ∀ i, t i ∈ S
  have hP0 : Q 0 := by
    refine ⟨Fin.elim0, fun a ha I => ?_, fun i => i.elim0⟩
    rw [Fintype.sum_unique] at ha
    simp only [pMonomial, Finset.univ_eq_empty, Finset.prod_empty, one_mul] at ha
    convert (pow_eq_zero_iff hp.out.ne_zero).mp ha
  obtain ⟨t, ht, htS⟩ : Q (Nat.findGreatest Q (Module.finrank (frobeniusFieldRange p K) K)) :=
    Nat.findGreatest_spec (Nat.zero_le _) hP0
  refine ⟨_, t, isPBasis_of_forall_eq_sum_of_isPIndependent p (fun f => (mem_span_pMonomial_iff_exists_sum p f).1 ?_) ht, htS⟩
  have : Subring.closure ({x | ∃ g, x = g ^ p} ∪ S) ≤ (pMonomialSubfield p t).toSubring := by
    rw [Subring.closure_le]
    rintro s (⟨g, rfl⟩ | hs)
    · exact mem_span_pMonomial_of_mem_frobeniusFieldRange p t (pow_mem_frobeniusFieldRange p g)
    · by_contra hfs
      have h1 := isPIndependent_cons p ht hfs
      exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (hbound _ _ h1)
        ⟨_, h1, fun i => Fin.cases hs (fun j => htS j) i⟩
  exact this (hS f)

theorem exists_nonempty_taylorDatum (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (hf : IsFrobeniusFinite p κ) :
    ∃ e, Nonempty (TaylorDatum κ p e) := by
  classical
  obtain ⟨e, s, hs⟩ := (PBasisProperties.hasUniquePDegreeOfFrobeniusFinite p κ hf).1
  obtain ⟨T, ⟨h1, h2⟩, -⟩ := PBasisProperties.existsUniqueTaylorMap p κ s hs
  refine ⟨e, ⟨⟨s, fun c => (hs c).exists, T, fun c => h2 c, fun b n => ?_⟩⟩⟩
  show MvPowerSeries.coeff n (T (s b)) = _
  rw [h1, map_add, MvPowerSeries.coeff_X, MvPowerSeries.algebraMap_apply, MvPowerSeries.coeff_C]
  by_cases h0 : n = 0
  · subst h0
    rw [if_pos rfl, if_pos rfl, if_neg (Finsupp.single_ne_zero.2 one_ne_zero).symm]; simp
  · rw [if_neg h0, if_neg h0, zero_add]

variable {k K Ω : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] [Field K] [Algebra k K] [NormedField Ω] [IsUltrametricDist Ω]
  [CompleteSpace Ω] [Algebra k Ω]

theorem image_sharpClosure_subset [Algebra.EssFiniteType k K] (P : K →ₐ[k] Ω) (htr : ∀ c : k, ‖algebraMap k Ω c‖ ≤ 1) (L' : Subfield Ω)
    (A : Set Ω) (hL : L' = Subfield.closure (Set.range P ∪ A)) (g : Ω ≃+* Ω) (hg : ∀ z, ‖g z‖ = ‖z‖)
    (hA : ∀ x ∈ A, g x = x) (hl : ∃ ρ : ℝ, ρ < 1 ∧ ∀ c : k, ‖g (algebraMap k Ω c) - algebraMap k Ω c‖ ≤ ρ)
    (hcl : ∀ f, g (P f) ∈ closure (L' : Set Ω)) (S : Set K)
    (hS : ∀ f, f ∈ Subring.closure ({x | ∃ g, x = g ^ ringExpChar K} ∪ S)) (hgS : ∀ f ∈ S, g (P f) ∈ L') :
    g '' sharpClosure (algebraMap k Ω).fieldRange L' ⊆ sharpClosure (algebraMap k Ω).fieldRange L' := by
  obtain ⟨hp, hc⟩ := Desingularization.LogResolution.ringExpChar_prime_and_charP_of_one_lt k Desingularization.LogResolution.FFiniteCharPos.pos
  rw [Desingularization.LogResolution.ringExpChar_eq_of_algebra k K] at hS
  generalize ringExpChar k = p at hp hc hS
  haveI : Fact p.Prime := ⟨hp⟩
  set κ := (algebraMap k Ω).fieldRange with hκ
  let e : k ≃+* κ := (algebraMap k Ω).rangeRestrictFieldEquiv
  have he : ∀ c, ((e c : κ) : Ω) = algebraMap k Ω c := fun _ => rfl
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  haveI : CharP κ p := charP_of_injective_ringHom e.toRingHom.injective p
  letI : Algebra k κ := e.toRingHom.toAlgebra
  letI : Algebra κ K := ((algebraMap k K).comp e.symm.toRingHom).toAlgebra
  haveI : IsScalarTower k κ K := IsScalarTower.of_algebraMap_eq fun c => by
    show _ = algebraMap k K (e.symm (e c)); rw [RingEquiv.symm_apply_apply]
  haveI : Algebra.EssFiniteType κ K := Algebra.EssFiniteType.of_comp k κ K
  haveI : Module.Finite k κ := Module.Finite.of_surjective (Algebra.linearMap k κ) e.surjective
  haveI : Desingularization.LogResolution.FrobeniusFinite κ := Desingularization.LogResolution.FrobeniusFinite.of_moduleFinite k κ p
  have hFκ : IsFrobeniusFinite p κ := (Desingularization.LogResolution.FrobeniusFinite.iff_finite_frobenius κ p).1 inferInstance
  have hFk : IsFrobeniusFinite p k := (Desingularization.LogResolution.FrobeniusFinite.iff_finite_frobenius k p).1 inferInstance
  obtain ⟨e₀, he₀⟩ := (PBasisProperties.hasUniquePDegreeOfFrobeniusFinite p k hFk).1
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.1 (trdeg_lt_aleph0 k K)
  have hFK : IsFrobeniusFinite p K := PBasisProperties.frobeniusFiniteOfHasPDegree p K _ (PBasisProperties.pDegreeAddTrdeg p k K e₀ n he₀ hn)
  obtain ⟨D, t, ht, htS⟩ := exists_isPBasis_subset_of_closure_frobenius_union p hFK S hS
  obtain ⟨e₁, ⟨t₀⟩⟩ := exists_nonempty_taylorDatum p κ hFκ
  have hPL : ∀ f, P f ∈ L' := fun f => by rw [hL]; exact Subfield.subset_closure (Or.inl ⟨f, rfl⟩)
  have hκL : κ ≤ L' := by rintro _ ⟨c, rfl⟩; rw [← P.commutes]; exact hPL _
  have htr' : ∀ c : κ, c ≠ 0 → ‖(c : Ω)‖ = 1 := fun c hc0 => by
    obtain ⟨c, rfl⟩ := e.surjective c
    have h0 : c ≠ 0 := fun h => hc0 (by rw [h, map_zero])
    have h1 := htr c⁻¹
    have h2 : 0 < ‖algebraMap k Ω c‖ := norm_pos_iff.2 ((_root_.map_ne_zero _).2 h0)
    rw [map_inv₀, norm_inv, inv_le_one₀ h2] at h1
    rw [he]; exact le_antisymm (htr c) h1
  obtain ⟨ρ, hρ, hlk⟩ := hl
  have hlk' : ∀ c : κ, ‖g c - c‖ ≤ ρ := fun c => by obtain ⟨c, rfl⟩ := e.surjective c; exact hlk c
  have halg : ∀ c : κ, P (algebraMap κ K c) = c := fun c => by
    obtain ⟨c, rfl⟩ := e.surjective c
    show P (algebraMap k K (e.symm (e c))) = _
    rw [RingEquiv.symm_apply_apply, P.commutes, he]
  have hZ := mapMemSharpClosureOfPBasis p e₁ Ω κ L' t₀ K hκL htr' hFκ D t ht (g.toRingHom.comp P.toRingHom) ρ hρ
    (fun c => by show ‖g (P _) - _‖ ≤ ρ; rw [halg]; exact hlk' c) hcl (fun i => NondegenerateZeros.mem_sharpClosure_of_mem (hgS _ (htS i)))
  have hall : ∀ x ∈ L', g x ∈ sharpClosure κ L' := by
    have : Subfield.closure (Set.range P ∪ A) ≤ (NondegenerateZeros.sharpClosureSubfield κ L').comap g.toRingHom := by
      rw [Subfield.closure_le]
      rintro x (⟨f, rfl⟩ | hx)
      · exact hZ f
      · show g x ∈ sharpClosure κ L'
        rw [hA x hx]; exact NondegenerateZeros.mem_sharpClosure_of_mem (by rw [hL]; exact Subfield.subset_closure (Or.inr hx))
    exact fun x hx => this (hL ▸ hx)
  refine NondegenerateZeros.image_sharpClosure_subset_of_isTwist htr' t₀ (fun b => g (t₀.s b) - t₀.s b) (fun b => ⟨?_, (hlk' _).trans_lt hρ⟩) g hg
    ⟨fun b => by simp, ρ, hρ, hlk'⟩ hall
  exact (NondegenerateZeros.sharpClosureSubfield κ L').sub_mem (hall _ (hκL (t₀.s b).2)) (NondegenerateZeros.mem_sharpClosure_of_mem (hκL (t₀.s b).2))
end Desingularization.LogResolution.ThickLocalUniformization.SharpClosureRepresentation
