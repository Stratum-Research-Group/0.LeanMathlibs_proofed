import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.MonomialGeneratorUniqueness
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.FacetFunctionals
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable {π : IdealSheaf k K} {A : Subalgebra k K} {r c d : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)}
  {y : Fin c → K} {W : Fin d → K} {a₀ : Fin r → ℤ}

theorem isUnitIn_div_pow_of_isFacetFunctional {P : Subalgebra k K} {φ : (Fin r → ℤ) →+ ℤ} (hφ : IsFacetFunctional (Q : Set (Fin r → ℤ)) φ)
    {a₁ : Fin r → ℤ} (ha₁ : φ a₁ = 1) (hP : ∀ a ∈ Q, φ a = 0 → IsUnitIn P (laurentMonomial e a)) (a : Fin r → ℤ) :
    IsUnitIn P (laurentMonomial e a / laurentMonomial e a₁ ^ (φ a)) := by
  obtain ⟨f₁, hf₁, f₂, hf₂, h₁, h₂, hb⟩ := hφ.2.2 (a - φ a • a₁)
    (by rw [map_sub, map_zsmul, ha₁, smul_eq_mul, mul_one, sub_self])
  have : laurentMonomial e a / laurentMonomial e a₁ ^ (φ a) = laurentMonomial e f₁ / laurentMonomial e f₂ := by
    rw [← laurentMonomial_zsmul, ← laurentMonomial_sub, ← laurentMonomial_sub, hb]
  rw [this]; exact BoundaryComponents.isUnitIn_div (hP f₁ hf₁ h₁) (hP f₂ hf₂ h₂)

theorem laurentMonomial_mem_monomials_of_mem (h : IsLogChart π A e Q y W a₀) {P : Subalgebra k K} (hP : P ∈ spec A) (hπ : π P ⊆ P)
    {b : Fin r → ℤ} (hb : laurentMonomial e b ∈ P) : laurentMonomial e b ∈ monomials π P := by
  have hAP := MonomialIdeals.le_of_mem_spec hP
  have hc := h
  obtain ⟨-, -, -, hcl, -, -, -, hn, hrad⟩ := hc
  refine ⟨hb, MonomialNonUnits.laurentMonomial_ne_zero e b, fun f hf => ?_⟩
  have hf' : f ∈ radicalIn P (π P) := ⟨hπ hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩
  rw [hrad P hP] at hf'
  obtain ⟨hfP, n, hfn⟩ := hf'
  obtain ⟨g, hg⟩ := Submodule.mem_span_singleton.mp hfn
  obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := exists_sub_eq_of_closure_eq_top hcl b
  obtain ⟨m, hm⟩ := hn c₁ hc₁
  have ht : laurentMonomial e (m • a₀ - c₁) * laurentMonomial e c₂ ∈ P :=
    mul_mem (hAP (MonomialIdeals.laurentMonomial_mem_of_isLogChart h hm)) (hAP (MonomialIdeals.laurentMonomial_mem_of_isLogChart h hc₂))
  have hsplit : laurentMonomial e (m • a₀) = laurentMonomial e (c₁ - c₂) * (laurentMonomial e (m • a₀ - c₁) * laurentMonomial e c₂) := by
    rw [← MonomialNonUnits.laurentMonomial_add, ← MonomialNonUnits.laurentMonomial_add]; congr 1; abel
  refine ⟨hfP, n * m, ?_⟩
  refine Submodule.mem_span_singleton.mpr ⟨g ^ m * ⟨_, ht⟩, ?_⟩
  have hg' : (g : K) * laurentMonomial e a₀ = f ^ n := by rw [← hg]; rfl
  rw [pow_mul, ← hg']
  change ((g : K) ^ m * (laurentMonomial e (m • a₀ - c₁) * laurentMonomial e c₂)) * laurentMonomial e (c₁ - c₂) = _
  rw [mul_pow, ← MonomialNonUnits.laurentMonomial_nsmul, hsplit]
  ring

variable {X V : BirationalSpace k K} {π₀ : IdealSheaf k K}

theorem exists_mem_components_ord_eq_of_isFacetFunctional (hB : SubalgebraSpecProperties k) (hK : KrullProperty k) (hCF : LogChartFaceIsUnitFace k) (hCG : LogChartPointHasLogCoord k) (hMonomialDivisorEqUnitMulMonomial : MonomialDivisorEqUnitMulMonomial k)
    (hGS : IsGoodOver X π₀ V) (h : IsLogChart (pullback X π₀) A e Q y W a₀) (hAV : spec A ⊆ V)
    {R : Subalgebra k K} (hR : R ∈ spec A) (φ : (Fin r → ℤ) →+ ℤ) (hφ : IsFacetFunctional (Q : Set (Fin r → ℤ)) φ)
    (hφR : ∀ a ∈ Q, IsUnitIn R (laurentMonomial e a) → φ a = 0) :
    ∃ ξ ∈ components V (pullback X π₀) R, ∀ a, ord (pullback X π₀) ξ (laurentMonomial e a) = φ a := by
  have hπ : ∀ P, pullback X π₀ P ⊆ P := MonomialIdeals.pullback_subset_of_isGoodOver hGS
  have hnn := hφ.1
  obtain ⟨a₁, ha₁Q, ha₁⟩ := hφ.2.1
  let Fm : AddSubmonoid (Fin r → ℤ) :=
    { carrier := {a | a ∈ Q ∧ φ a = 0}
      add_mem' := fun {a b} ha hb => ⟨Q.add_mem ha.1 hb.1, by rw [map_add, ha.2, hb.2, add_zero]⟩
      zero_mem' := ⟨Q.zero_mem, map_zero φ⟩ }
  have hface : ∀ a ∈ Q, ∀ b ∈ Q, a + b ∈ Fm → a ∈ Fm := by
    intro a ha b hb hab
    have h1 := hnn a ha
    have h2 := hnn b hb
    have h3 : φ a + φ b = 0 := by rw [← map_add]; exact hab.2
    exact ⟨ha, by omega⟩
  obtain ⟨R', hR'A, hRR', hR'u⟩ := hCF K (pullback X π₀) A r c d e Q Fm y W a₀ h (fun a ha => ha.1) hface R hR
    (fun a ha hu => ⟨ha, hφR a ha hu⟩)
  have hnot' : ¬ IsUnitIn R' (laurentMonomial e a₁) := fun hu => by
    have := ((hR'u a₁ ha₁Q).1 hu).2; rw [ha₁] at this; exact one_ne_zero this
  obtain ⟨ξ, hξR', hdvr, hnot⟩ := hK.ex ⟨A, h.1, hR'A⟩ ⟨laurentMonomial_mem h hR'A ha₁Q, hnot'⟩
    (MonomialNonUnits.laurentMonomial_ne_zero e a₁)
  have hξA : ξ ∈ spec A := hB.trans hR'A hξR'
  have hR'ξ : R' ≤ ξ := MonomialIdeals.le_of_mem_spec hξR'
  have hξV := hAV hξA
  have hUξ : ∀ a ∈ Q, φ a = 0 → IsUnitIn ξ (laurentMonomial e a) := fun a ha h0 =>
    BoundaryComponents.isUnitIn_of_le hR'ξ ((hR'u a ha).2 ⟨ha, h0⟩)
  have hrat := isUnitIn_div_pow_of_isFacetFunctional hφ ha₁ hUξ
  have hgM : laurentMonomial e a₁ ∈ monomials (pullback X π₀) ξ := MonomialIdeals.laurentMonomial_mem_monomials_of_isLogChart h hξA (hπ ξ) ha₁Q
  have hg : BoundaryComponents.IsMonomialGenerator (pullback X π₀) ξ (laurentMonomial e a₁) := by
    refine ⟨hgM, hnot, fun m hm => ?_⟩
    obtain ⟨a, ha, hu⟩ := MonomialIdeals.exists_mem_isUnitIn_div_laurentMonomial hCG hMonomialDivisorEqUnitMulMonomial h hξA hm
    have hφn : φ a = ((φ a).toNat : ℤ) := (Int.toNat_of_nonneg (hnn a ha)).symm
    refine ⟨(φ a).toNat, ?_⟩
    have h2 := hrat a
    rw [hφn, zpow_natCast] at h2
    have : m / laurentMonomial e a₁ ^ (φ a).toNat = (m / laurentMonomial e a) * (laurentMonomial e a / laurentMonomial e a₁ ^ (φ a).toNat) := by
      have := MonomialNonUnits.laurentMonomial_ne_zero e a
      have := MonomialNonUnits.laurentMonomial_ne_zero e a₁
      field_simp
    rw [this]; exact BoundaryComponents.isUnitIn_mul hu h2
  have hcomp : IsBoundaryComponent (pullback X π₀) ξ := by
    refine ⟨⟨hGS.2.2.2.2 ξ hξV, ?_⟩, laurentMonomial e a₁, hg.1, hg.2.1, hg.2.2⟩
    have := hdvr
    have h1 := BoundaryValuations.nonUnitsIn_subset_radicalIn_of_isDiscreteValuationRing hB (ξ := ξ) (f := laurentMonomial e a₁) ⟨hgM.1, hnot⟩ (MonomialNonUnits.laurentMonomial_ne_zero e a₁)
    exact h1.trans (BoundaryValuations.radicalIn_mono (Set.singleton_subset_iff.mpr ⟨⟨hgM.1, hnot⟩, hgM⟩))
  exact ⟨ξ, ⟨hξV, hRR'.trans hR'ξ, hcomp⟩, fun a => BoundaryComponents.ord_eq_of_isUnitIn_div_zpow hg (hrat a)⟩

theorem exists_sub_eq_of_ord_nonneg (hVar : VarietyProperties k) (hB : SubalgebraSpecProperties k) (hL : LocalDivisibilityGeneralization k) (hUnitExponentMemUnitFace : LogChartUnitExponentMemUnitFace k) (hCG : LogChartPointHasLogCoord k)
    (hMonomialDivisorEqUnitMulMonomial : MonomialDivisorEqUnitMulMonomial k) (hGS : IsGoodOver X π₀ V) (h : IsLogChart (pullback X π₀) A e Q y W a₀) (hAV : spec A ⊆ V)
    {R : Subalgebra k K} (hR : R ∈ spec A) (a : Fin r → ℤ)
    (hpos : ∀ ξ ∈ components V (pullback X π₀) R, 0 ≤ ord (pullback X π₀) ξ (laurentMonomial e a)) :
    ∃ a₁ ∈ Q, ∃ a₂ ∈ Q, IsUnitIn R (laurentMonomial e a₂) ∧ a = a₁ - a₂ := by
  have hV := hGS.2.2.1
  have hRV := hAV hR
  have hπ : ∀ P, pullback X π₀ P ⊆ P := MonomialIdeals.pullback_subset_of_isGoodOver hGS
  obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := exists_sub_eq_of_closure_eq_top h.2.2.2.1 a
  have hm₁ := MonomialIdeals.laurentMonomial_mem_monomials_of_isLogChart h hR (hπ R) hc₁
  have hm₂ := MonomialIdeals.laurentMonomial_mem_monomials_of_isLogChart h hR (hπ R) hc₂
  have hdiv := (hL.div K X π₀ V hGS R hRV (laurentMonomial e c₂) hm₂ (laurentMonomial e c₁) hm₁).2 (fun ξ hξ => by
    have hξA : ξ ∈ spec A := MonomialIdeals.mem_spec_of_le_of_mem hB hVar hV hR hRV hξ.1 hξ.2.1
    obtain ⟨g, hg⟩ := BoundaryComponents.exists_isMonomialGenerator_of_isBoundaryComponent hξ.2.2
    have hadd := ord_laurentMonomial_add h hπ hξA hg (c₁ - c₂) c₂
    rw [sub_add_cancel] at hadd
    have := hpos ξ hξ
    linarith)
  have hmem : laurentMonomial e (c₁ - c₂) ∈ R := by rw [laurentMonomial_sub]; exact hdiv
  obtain ⟨a', ha', hu⟩ := MonomialIdeals.exists_mem_isUnitIn_div_laurentMonomial hCG hMonomialDivisorEqUnitMulMonomial h hR (laurentMonomial_mem_monomials_of_mem h hR (hπ R) hmem)
  rw [← laurentMonomial_sub] at hu
  obtain ⟨f₁, hf₁, f₂, hf₂, -, hu₂, hdiff⟩ := exists_sub_eq_of_isUnitIn_laurentMonomial hUnitExponentMemUnitFace h hR hu
  refine ⟨a' + f₁, Q.add_mem ha' hf₁, f₂, hf₂, hu₂, ?_⟩
  rw [add_sub_assoc, ← hdiff]; abel

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.FacetFunctionals
