import Desingularization.LogResolution.FFiniteResolution.PBasis.ResiduePBasis.PIndependentExtension
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFieldRange
import Desingularization.LogResolution.UniformizationStates.PolynomialActions
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.TaylorExpansion
import Desingularization.LocalUniformization.PerfectBaseField
universe u
namespace Desingularization.LogResolution.AnalyticFrames.FrobeniusPBasis
open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents

section
variable (p : ℕ) [hp : Fact p.Prime]

theorem finrank_frobeniusFieldRange_of_finiteDimensional {M K : Type u} [Field M] [Field K] [CharP M p] [CharP K p] [Algebra M K]
    [FiniteDimensional M K] (e : ℕ) [FiniteDimensional (frobeniusFieldRange p K) K] (h : Module.finrank (frobeniusFieldRange p K) K = p ^ e) :
    FiniteDimensional (frobeniusFieldRange p M) M ∧ Module.finrank (frobeniusFieldRange p M) M = p ^ e := by
  set φ := algebraMap M K with hφ
  set C : Subfield K := φ.fieldRange with hCdef
  set A : Subfield K := (frobeniusFieldRange p M).map φ with hAdef
  have hC : C = (⊤ : Subfield M).map φ := φ.fieldRange_eq_map
  have hAC : A ≤ C := by
    rintro _ ⟨c, _, rfl⟩; exact RingHom.mem_fieldRange.2 ⟨c, rfl⟩
  have hAB : A ≤ frobeniusFieldRange p K := by
    rintro _ ⟨c, hc, rfl⟩
    obtain ⟨a, rfl⟩ := exists_pow_eq_of_mem_frobeniusFieldRange p hc
    rw [map_pow]; exact pow_mem_frobeniusFieldRange p _
  have hcomp : (frobenius K p).comp φ = φ.comp (frobenius M p) := by
    ext x; simp [frobenius_def, map_pow]
  have hA' : A = C.map (frobenius K p) := by
    rw [hC, Subfield.map_map, hcomp, ← Subfield.map_map, hAdef, frobeniusFieldRange, RingHom.fieldRange_eq_map]
  have hB' : frobeniusFieldRange p K = (⊤ : Subfield K).map (frobenius K p) := RingHom.fieldRange_eq_map _
  have h2 : Subfield.relfinrank A (frobeniusFieldRange p K) = Subfield.relfinrank C ⊤ := by
    rw [hA', hB', Subfield.relfinrank_map_map]
  have h1 : Subfield.relfinrank A C = Subfield.relfinrank (frobeniusFieldRange p M) ⊤ := by
    rw [hC, hAdef, Subfield.relfinrank_map_map]
  have h3 := (Subfield.relfinrank_mul_relfinrank hAC (le_top : C ≤ ⊤)).trans
    (Subfield.relfinrank_mul_relfinrank hAB (le_top : frobeniusFieldRange p K ≤ ⊤)).symm
  rw [h1, h2] at h3
  have hfin : Module.Finite C K := by
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := M) (M := K)
    have key : ∀ x ∈ Submodule.span M (s : Set K), x ∈ Submodule.span C (s : Set K) := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem y hy => exact Submodule.subset_span hy
      | zero => exact Submodule.zero_mem _
      | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
      | smul c y _ hy =>
        have : c • y = (⟨φ c, c, rfl⟩ : C) • y := by
          rw [Algebra.smul_def]; rfl
        rw [this]; exact Submodule.smul_mem _ _ hy
    exact ⟨⟨s, top_unique fun x _ => key x (by rw [hs]; trivial)⟩⟩
  have hr : 0 < Subfield.relfinrank C ⊤ := by
    rw [Subfield.relfinrank_top_right]; exact Module.finrank_pos
  have hK : Subfield.relfinrank (frobeniusFieldRange p K) ⊤ = p ^ e := by rw [Subfield.relfinrank_top_right, h]
  rw [hK] at h3
  have hs : Subfield.relfinrank (frobeniusFieldRange p M) ⊤ = p ^ e := by
    rw [mul_comm (Subfield.relfinrank C ⊤)] at h3
    exact Nat.eq_of_mul_eq_mul_right hr h3
  rw [Subfield.relfinrank_top_right] at hs
  refine ⟨Module.finite_of_finrank_pos ?_, hs⟩
  rw [hs]; exact pow_pos hp.out.pos _

theorem linearIndependent_pMonomial_castLE {K : Type u} [Field K] [CharP K p] {n j : ℕ} (hj : j ≤ n) {t : Fin n → K}
    (ht : IsPBasis p t) : LinearIndependent (frobeniusFieldRange p K) (pMonomial p (t ∘ Fin.castLE hj)) := by
  classical
  let ext : (Fin j → Fin p) → (Fin n → Fin p) := fun I i =>
    if h : (i : ℕ) < j then I ⟨i, h⟩ else ⟨0, hp.out.pos⟩
  have hext : ∀ I (m : Fin j), ext I (Fin.castLE hj m) = I m := fun I m => by
    simp only [ext, Fin.val_castLE, dif_pos m.2]
  have hinj : Function.Injective ext := by
    intro I I' h; funext m; rw [← hext I m, ← hext I' m, h]
  have hmon : pMonomial p (t ∘ Fin.castLE hj) = pMonomial p t ∘ ext := by
    funext I
    simp only [pMonomial, Function.comp_apply]
    refine Fintype.prod_of_injective (Fin.castLE hj) (Fin.castLE_injective hj) _ _ ?_ ?_
    · intro i hi
      have hij : ¬ (i : ℕ) < j := fun h => hi ⟨⟨i, h⟩, Fin.ext rfl⟩
      simp [ext, dif_neg hij]
    · intro m; rw [hext]
  rw [hmon]
  exact (linearIndependent_pMonomial_of_isPIndependent p (isPIndependent_of_isPBasis p ht)).comp ext hinj

theorem exists_isPBasis_of_pow_mem_fieldRange {M K : Type u} [Field M] [Field K] [CharP M p] [CharP K p] [Algebra M K]
    {n j : ℕ} (hj : j ≤ n) {t : Fin n → K} (ht : IsPBasis p t) (a : ℕ)
    (hpow : ∀ g : K, g ^ p ^ a ∈ (algebraMap M K).fieldRange) (t0 : Fin j → M)
    (ht0 : ∀ m, algebraMap M K (t0 m) = t (Fin.castLE hj m)) :
    ∃ x : Fin n → M, IsPBasis p x ∧ ∀ m : Fin j, x (Fin.castLE hj m) = t0 m := by
  classical
  set φ := algebraMap M K with hφ
  have hint : ∀ i, IsIntegral M (t i) := by
    intro i
    obtain ⟨c, hc⟩ := hpow (t i)
    refine ⟨Polynomial.X ^ p ^ a - Polynomial.C c, Polynomial.monic_X_pow_sub_C _
      (pow_ne_zero _ hp.out.ne_zero), ?_⟩
    simp [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, ← hφ, hc]
  set L : IntermediateField M K := IntermediateField.adjoin M (Set.range t) with hL
  have hfd : FiniteDimensional M L := IntermediateField.finiteDimensional_adjoin (fun x hx => by
    obtain ⟨i, rfl⟩ := hx; exact hint i)
  have htL : ∀ i, t i ∈ L := fun i => IntermediateField.subset_adjoin M _ ⟨i, rfl⟩
  have hmonL : ∀ I : Fin n → Fin p, pMonomial p t I ∈ L := fun I =>
    L.toSubfield.prod_mem fun i _ => L.toSubfield.pow_mem (htL i) _
  have hall : ∀ c : ℕ, (∀ g : K, g ^ p ^ c ∈ L) → ∀ f : K, f ∈ L := by
    intro c
    induction c with
    | zero => intro h f; simpa using h f
    | succ c ih =>
      intro h
      apply ih
      intro g
      obtain ⟨b, hb, -⟩ := ht g
      rw [hb, sum_pow_char_pow]
      refine L.toSubfield.sum_mem fun I _ => ?_
      rw [mul_pow, ← pow_mul, ← pow_succ']
      exact L.toSubfield.mul_mem (L.toSubfield.pow_mem (hmonL I) _) (h (b I))
  have htop : L = ⊤ := by
    rw [eq_top_iff]
    intro f _
    refine hall a (fun g => ?_) f
    obtain ⟨c, hc⟩ := hpow g
    rw [← hc]; exact L.algebraMap_mem c
  have hfdM : FiniteDimensional M K := by
    have : FiniteDimensional M (⊤ : IntermediateField M K) := htop ▸ hfd
    exact (IntermediateField.topEquiv (F := M) (E := K)).toLinearEquiv.finiteDimensional
  have hfK : FiniteDimensional (frobeniusFieldRange p K) K := Module.Finite.of_basis (monomialBasis p ht)
  have hrK : Module.finrank (frobeniusFieldRange p K) K = p ^ n := by rw [finrank_frobeniusFieldRange_eq_pow_card_of_isPBasis p ht, Fintype.card_fin]
  obtain ⟨hfM, hrM⟩ := finrank_frobeniusFieldRange_of_finiteDimensional p (M := M) (K := K) n hrK
  have hind : IsPIndependent p t0 := by
    intro c hc I
    have hli := linearIndependent_pMonomial_castLE p hj ht
    let g : (Fin j → Fin p) → frobeniusFieldRange p K := fun J => ⟨(φ (c J)) ^ p, pow_mem_frobeniusFieldRange p _⟩
    have hg : ∑ J, g J • pMonomial p (t ∘ Fin.castLE hj) J = 0 := by
      have h0 := congrArg φ hc
      rw [map_zero, map_sum] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [Subfield.smul_def, smul_eq_mul, map_mul, map_pow, mul_comm]
      congr 1
      simp only [pMonomial, map_prod, map_pow, Function.comp_apply, ht0]
    have := Fintype.linearIndependent_iff.1 hli g hg I
    have h1 : (φ (c I)) ^ p = 0 := congrArg Subtype.val this
    exact φ.injective (by rw [map_zero]; exact pow_eq_zero_iff hp.out.ne_zero |>.1 h1)
  obtain ⟨M', t', hb⟩ := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CoefficientFieldExchange.CenterLocalizationPBasis.exists_isPBasis_sum_elim_of_isPIndependent p hfM t0 hind
  have hcnt : j + M' = n := by
    have h1 := finrank_frobeniusFieldRange_eq_pow_card_of_isPBasis p hb
    rw [hrM, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h1
    exact (Nat.pow_right_injective hp.out.two_le h1).symm
  let σ : Fin n ≃ Fin j ⊕ Fin M' := (finCongr hcnt.symm).trans finSumFinEquiv.symm
  refine ⟨Sum.elim t0 t' ∘ σ, ?_, fun m => ?_⟩
  · have := isPBasis_comp_equiv_symm p σ.symm hb
    simpa using this
  · have : σ (Fin.castLE hj m) = Sum.inl m := by
      have h1 : (finCongr hcnt.symm) (Fin.castLE hj m) = Fin.castAdd M' m := Fin.ext rfl
      simp only [σ, Equiv.trans_apply, h1, finSumFinEquiv_symm_apply_castAdd]
    simp [this]
end

theorem exists_isPBasis_intermediateField_of_pow_mem {k K : Type u} [Field k] [Field K] [Algebra k K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {n j : ℕ} (hj : j ≤ n) {t : Fin n → K} (ht : Desingularization.LogResolution.AlgClosedValuedFields.IsPBasis t) (M : IntermediateField k K) (a : ℕ)
    (hpow : ∀ g : K, g ^ p ^ a ∈ M) (hb : ∀ m : Fin j, t (Fin.castLE hj m) ∈ M) :
    ∃ x : Fin n → M, Desingularization.LogResolution.AlgClosedValuedFields.IsPBasis x ∧ ∀ m : Fin j, (x (Fin.castLE hj m) : K) = t (Fin.castLE hj m) := by
  have hM : CharP M p := (RingHom.charP_iff_charP (algebraMap M K) p).2 inferInstance
  have ht' : IsPBasis p t := by
    unfold Desingularization.LogResolution.AlgClosedValuedFields.IsPBasis at ht; rw [ringExpChar.eq K p] at ht; exact ht
  obtain ⟨x, hx, hxt⟩ := exists_isPBasis_of_pow_mem_fieldRange p (M := M) (K := K) hj ht' a
    (fun g => ⟨⟨_, hpow g⟩, rfl⟩) (fun m => ⟨t (Fin.castLE hj m), hb m⟩) (fun m => rfl)
  refine ⟨x, ?_, fun m => by rw [hxt m]⟩
  unfold Desingularization.LogResolution.AlgClosedValuedFields.IsPBasis; rw [ringExpChar.eq M p]; exact hx

end Desingularization.LogResolution.AnalyticFrames.FrobeniusPBasis
