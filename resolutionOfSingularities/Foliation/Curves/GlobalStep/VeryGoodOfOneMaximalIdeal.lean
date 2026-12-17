import Foliation.Curves.GlobalStep.VeryGoodAtOneMaximalIdealStatement
import Foliation.Curves.GlobalStep.KummerGaloisTransitive
import Foliation.Curves.GlobalStep.TransportAlongAutomorphism
import Foliation.Curves.GlobalStep.GaloisConjugateDerivations
import Foliation.Curves.GlobalStep.UnitMulDerivationGood
import Foliation.Curves.GlobalStep.ZariskiModelSpaces
import Foliation.Curves.GlobalStep.ModelIdealBasics
import Foliation.Compat.Algebra.ValuativeBlowupProperties

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Statement.CompleteModels GlobalStep

universe u

theorem veryGoodOfDataAtOneMaximalIdeal : VeryGoodOfDataAtOneMaximalIdeal.{u} := by
  intro k K _ _ _ _ D X W y R₀ l fπ hWv hyW hR₀ hdom hgen hfπ hpull r' m G hr' hm hGy L _ _ _ _ n ζ hn hζ hadj
    a c0 ha Ot hOt hex
  obtain ⟨M₀, hM₀, ⟨u₀, hu₀0, hu₀, hu₀i, hfu⟩, hreg₀, hv2a, hv2b, hv4⟩ := hex
  have := perfectBaseField_of_charZero' k
  have hB := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k
  obtain ⟨hyl, hyn, -⟩ := hB.pt (isPoint_of_mem_isVariety hWv hyW)
  haveI : IsLocalRing y := hB.loc_iff.1 hyl
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  obtain ⟨hGal, hFin⟩ := isGalois_finiteDimensional_adjoin_primitiveRoot_radicals hm G n ζ hn hζ hadj
  have hOt' : (Ot : Set L) = integralClosureSet (L := L) y := hOt
  have hmemOt : ∀ x : L, x ∈ Ot ↔ x ∈ integralClosureSet (L := L) y := fun x => mem_integralClosureSubalgebra_iff y Ot hOt'

  have ru_ne : ∀ ω : L, ω ^ m = 1 → ω ≠ 0 := fun ω h h0 => by
    rw [h0, zero_pow hm.ne'] at h; exact zero_ne_one h
  have ru_mem : ∀ M : Ideal Ot, ∀ ω : L, ω ^ m = 1 → ω ∈ localizationAt Ot M := fun M ω h =>
    Algebra.subset_adjoin (Or.inl ((hmemOt ω).2 (mem_integralClosureSet_of_pow_eq_one hm y h)))
  have ru_inv : ∀ ω : L, ω ^ m = 1 → ω⁻¹ ^ m = 1 := fun ω h => by rw [inv_pow, h, inv_one]

  have hn0 : ∀ i, n i ≠ 0 := by
    intro i h0
    have hsq : (∑ j, (fun j => if j = i then (1 : L) else 0) j * n j) ∈ maximalIdealSqSet (localizationAt Ot M₀) := by
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, h0]
      exact ⟨0, Ideal.zero_mem _, by simp⟩
    have := hv2b (fun j => if j = i then (1 : L) else 0)
      (fun j => by split_ifs; exacts [(localizationAt Ot M₀).one_mem, (localizationAt Ot M₀).zero_mem]) hsq i
    have h1 : IsNonunitIn ((localizationAt Ot M₀ : Subalgebra k L) : Set L) (1 : L) := by simpa using this
    rcases h1 with h | h
    · exact one_ne_zero h
    · exact h (by rw [inv_one]; exact (localizationAt Ot M₀).one_mem)

  set g : L := ∏ i, n i ^ c0 i with hg
  set N : L := ∏ i, n i ^ a i with hN
  have hg0 : g ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hn0 i)
  have hN0 : N ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hn0 i)
  have hgm := prod_zpow_pow_eq_algebraMap_prod G n hn c0
  have hNm := prod_pow_pow_eq_algebraMap_prod G n hn a

  have hconj : ∀ M : Ideal Ot, M.IsMaximal → ∃ σ : L ≃ₐ[K] L,
      ∀ z, z ∈ localizationAt Ot M ↔ (σ.restrictScalars k).symm z ∈ localizationAt Ot M₀ := by
    intro M hM
    have := hM
    have := hM₀
    obtain ⟨σ, hσ⟩ := exists_galois_conj_maximalIdeal_integralClosure y Ot hOt' hyn M₀ M
    refine ⟨σ, localizationAt_transport_mem_iff (σ.restrictScalars k) (fun x => ?_) hσ⟩
    constructor
    · intro hx
      exact (hmemOt _).2 (algEquiv_mem_integralClosureSet y σ.symm ((hmemOt x).1 hx))
    · intro hx
      have := (hmemOt _).2 (algEquiv_mem_integralClosureSet y σ ((hmemOt _).1 hx))
      rwa [show σ ((σ.restrictScalars k).symm x) = x from σ.apply_symm_apply x] at this
  refine ⟨hyW, R₀, hR₀, hdom, Or.inr ⟨l, hgen, fπ, hfπ, hpull, r', m, G, hr', hm, hGy, L, inferInstance,
    inferInstance, inferInstance, inferInstance, n, ζ, hn, hζ, hadj, a, c0, ha, ?_⟩⟩
  intro Ot₁ hOt₁
  have eO : Ot₁ = Ot := SetLike.coe_injective (hOt₁.trans hOt.symm)
  subst Ot₁
  constructor
  ·
    have hloc : ∀ M : Ideal Ot, M.IsMaximal → u₀ ∈ localizationAt Ot M ∧ u₀⁻¹ ∈ localizationAt Ot M := by
      intro M hM
      obtain ⟨σ, hS⟩ := hconj M hM
      obtain ⟨hNσ, hP⟩ := algEquiv_div_self_pow_eq_one σ.symm hN0 hNm
      set P := σ.symm N / N
      have hP0 := ru_ne P hP
      have e1 : u₀ * N = σ.symm u₀ * (P * N) := by
        rw [← hfu, ← hNσ, ← map_mul, ← hfu, AlgEquiv.commutes]
      have e2 : σ.symm u₀ = u₀ * P⁻¹ := by
        have : u₀ = σ.symm u₀ * P := by
          rw [← mul_assoc] at e1; exact mul_right_cancel₀ hN0 e1
        calc σ.symm u₀ = (σ.symm u₀ * P) * P⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hP0, mul_one]
          _ = u₀ * P⁻¹ := by rw [← this]
      have hinvP := ru_mem M₀ _ (ru_inv P hP)
      refine ⟨(hS u₀).2 ?_, (hS _).2 ?_⟩
      · show σ.symm u₀ ∈ localizationAt Ot M₀
        rw [e2]; exact (localizationAt Ot M₀).mul_mem hu₀ hinvP
      · show σ.symm u₀⁻¹ ∈ localizationAt Ot M₀
        rw [map_inv₀, e2, mul_inv, inv_inv]
        exact (localizationAt Ot M₀).mul_mem hu₀i (ru_mem M₀ P hP)
    exact ⟨u₀, hu₀0, mem_of_forall_mem_localizationAt_maximal fun M hM => (hloc M hM).1,
      mem_of_forall_mem_localizationAt_maximal fun M hM => (hloc M hM).2, hfu⟩
  intro M hM
  obtain ⟨σ, hS⟩ := hconj M hM
  set τ : L ≃ₐ[k] L := σ.restrictScalars k with hτ
  have hτs : ∀ x, τ.symm x = σ.symm x := fun x => rfl
  have hτa : ∀ x, τ x = σ x := fun x => rfl

  have hw : ∀ i, τ.symm (n i) = (σ.symm (n i) / n i) * n i ∧ (σ.symm (n i) / n i) ^ m = 1 :=
    fun i => algEquiv_div_self_pow_eq_one σ.symm (hn0 i) (hn i)
  refine ⟨isRegularLocalRing_transport τ hS hreg₀, fun i => ?_, fun c hc hsum i => ?_, ?_⟩
  ·
    obtain ⟨hwi, hwm⟩ := hw i
    have hmem : τ.symm (n i) ∈ localizationAt Ot M₀ := by
      rw [hwi]; exact (localizationAt Ot M₀).mul_mem (ru_mem M₀ _ hwm) (hv2a i).1
    refine ⟨(hS (n i)).2 hmem, ?_⟩
    rw [← τ.apply_symm_apply (n i), transport_isNonunitIn_iff τ hS, hwi,
      isNonunitIn_unit_mul_iff (ru_ne _ hwm) (ru_mem M₀ _ hwm) (ru_mem M₀ _ (ru_inv _ hwm))]
    exact (hv2a i).2
  ·
    set w : Fin r' → L := fun j => σ.symm (n j) / n j
    have hc' : ∀ j, w j * τ.symm (c j) ∈ localizationAt Ot M₀ := fun j =>
      (localizationAt Ot M₀).mul_mem (ru_mem M₀ _ (hw j).2) ((hS (c j)).1 (hc j))
    have hsum' : (∑ j, (w j * τ.symm (c j)) * n j) ∈ maximalIdealSqSet (localizationAt Ot M₀) := by
      have e : (∑ j, (w j * τ.symm (c j)) * n j) = τ.symm (∑ j, c j * n j) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, (hw j).1]; ring
      rw [e, ← transport_maximalIdealSqSet_iff τ hS, τ.apply_symm_apply]
      exact hsum
    have h1 := hv2b _ hc' hsum' i
    rw [isNonunitIn_unit_mul_iff (ru_ne _ (hw i).2) (ru_mem M₀ _ (hw i).2) (ru_mem M₀ _ (ru_inv _ (hw i).2)),
      ← transport_isNonunitIn_iff τ hS, τ.apply_symm_apply] at h1
    exact h1
  ·
    intro δ hδ θ
    let δ' : Derivation k L L := conjSymmDerivation τ δ
    have hδ' : ∀ a' : K, δ' (algebraMap K L a') = algebraMap K L (l * D a') := by
      intro a'
      show τ.symm (δ (τ (algebraMap K L a'))) = _
      rw [hτa, σ.commutes, hδ, hτs, σ.symm.commutes]
    obtain ⟨h1, h2, h3⟩ := hv4 δ' hδ'
    obtain ⟨hεσ, hε⟩ := algEquiv_div_self_pow_eq_one σ hg0 hgm
    set ε : L := σ g / g with hεdef
    have hε0 := ru_ne ε hε
    let Θd : Derivation k L L := conjDerivation τ (g⁻¹ • δ')
    have hΘd : ∀ z, Θd z = τ (g⁻¹ * δ' (τ.symm z)) := fun z => rfl
    have hθeq : ∀ z, θ z = ε * Θd z := by
      intro z
      rw [hΘd]
      show g⁻¹ * δ z = ε * τ (g⁻¹ * τ.symm (δ (τ (τ.symm z))))
      rw [τ.apply_symm_apply, map_mul, τ.apply_symm_apply, map_inv₀, hτa, hεdef]
      have : σ g ≠ 0 := (map_ne_zero σ).2 hg0
      field_simp
    have hΘmem : ∀ s ∈ localizationAt Ot M, Θd s ∈ localizationAt Ot M := fun s hs => by
      rw [hΘd]; exact (transport_apply_mem_iff τ hS _).2 (h1 _ ((hS s).1 hs))
    refine ⟨fun s hs => ?_, fun i => ?_, ?_⟩
    · rw [hθeq]; exact (localizationAt Ot M).mul_mem (ru_mem M ε hε) (hΘmem s hs)
    · obtain ⟨c, hc, hcn⟩ := h2 i
      have hcn' : g⁻¹ * δ' (n i) = n i * c := hcn
      obtain ⟨hwi, hwm⟩ := hw i
      refine ⟨ε * τ c, (localizationAt Ot M).mul_mem (ru_mem M ε hε) ((transport_apply_mem_iff τ hS c).2 hc), ?_⟩
      rw [hθeq, hΘd, hwi]
      have hd : δ' ((σ.symm (n i) / n i) * n i) = (σ.symm (n i) / n i) * δ' (n i) := by
        rw [Derivation.leibniz, derivation_eq_zero_of_pow_eq_one δ' hm hwm, smul_zero, add_zero, smul_eq_mul]
      rw [hd, show g⁻¹ * ((σ.symm (n i) / n i) * δ' (n i)) = (σ.symm (n i) / n i) * (g⁻¹ * δ' (n i)) by ring,
        hcn', ← mul_assoc, ← hwi, map_mul, τ.apply_symm_apply]
      ring
    · have hgood : IsLogCanonicalAt k (localizationAt Ot M) (fun z => τ ((fun x => g⁻¹ * δ' x) (τ.symm z))) :=
        isLogCanonicalAt_transport_conj τ hS h3
      have hloc : IsLocalRing (localizationAt Ot M) := (isRegularLocalRing_transport τ hS hreg₀).toIsLocalRing
      have hU := unitMulDerivationLogCanonicalIff k L (localizationAt Ot M) hloc Θd hΘmem ε hε0 (ru_mem M ε hε) (ru_mem M _ (ru_inv ε hε))
      have e : θ = fun z => ε * Θd z := funext hθeq
      rw [e]
      exact hU.2 hgood

end Foliation.Curves.GlobalStep
